// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Code scheduling
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
//
// V3Sched::schedule is the top level entry-point to the scheduling algorithm
// at a high level, the process is:
//
//  - Gather and classify all logic in the design based on what triggers its execution
//  - Schedule static, initial and final logic classes in source order
//  - Break combinational cycles by introducing hybrid logic
//  - Create 'settle' region that restores the combinational invariant
//  - Create 'rtmdcomb' region, computing the combinational logic only read by the RTMD
//  - Partition the clocked and combinational (including hybrid) logic into pre/act/nba.
//    All clocks (signals referenced in an AstSenTree) generated via a blocking assignment
//    (including combinationally generated signals) are computed within the act region.
//  - Replicate combinational logic
//  - Create input combinational logic region
//  - Create the pre/act/nba triggers
//  - Create the 'act' region evaluation function
//  - Create the 'nba' region evaluation function
//
// The loops iterating these regions are not generated. They live in the
// run-time (VerilatedEvalLoop), which invokes the region evaluation
// functions created here on the generated model.
//
// Details of the algorithm are described in the internals documentation docs/internals.rst
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Sched.h"

#include "V3Const.h"
#include "V3EmitCBase.h"
#include "V3EmitV.h"
#include "V3Order.h"
#include "V3SenExprBuilder.h"
#include "V3Stats.h"

VL_DEFINE_DEBUG_FUNCTIONS;

namespace V3Sched {

namespace {

//============================================================================
// Utility functions

std::vector<const AstSenTree*>
getSenTreesUsedBy(const std::vector<const ProcessList*>& procListps) {
    const VNUser1InUse user1InUse;
    std::vector<const AstSenTree*> result;
    for (const ProcessList* const procListp : procListps) {
        for (const Process& process : *procListp) {
            AstSenTree* const senTreep = process.m_senTreep;
            if (senTreep->user1SetOnce()) continue;
            if (senTreep->hasClocked() || senTreep->hasHybrid()) result.push_back(senTreep);
        }
    }
    return result;
}

void addTriggerIndices(ProcessList& procList, const TriggerKit& trigKit, bool pre) {
    for (const Process& process : procList) {
        AstSenTree* const senTreep = process.m_senTreep;
        if (senTreep->hasCombo()) continue;
        procList.triggers(senTreep, trigKit.triggerIndices(senTreep, pre));
    }
}

// Add the VIF triggers that a given VarScope should be sensitive to.
// Case 2 (non-virtual interface read): sensitive to that specific VarScope's trigger only
// Case 3 (virtual interface read): sensitive to all member triggers of the same interface type
void addTriggeredIface(const AstVarScope* vscp, const VirtIfaceTriggers::VscpTrigMap& vscpToTrig,
                       const VirtIfaceTriggers& virtIfaceTriggers, std::set<uint32_t>& triggers) {
    if (vscp->varp()->isVirtIface()) {
        // Virtual interface variable -- sensitive to all member triggers of this interface type
        const AstIface* const ifacep = VN_AS(vscp->varp()->dtypep(), IfaceRefDType)->ifacep();
        for (const auto& entry : virtIfaceTriggers.m_triggers) {
            if (entry.m_ifacep == ifacep) {
                const auto it = vscpToTrig.find(entry.m_vscp);
                if (it != vscpToTrig.end()) triggers.insert(it->second);
            }
        }
    } else {
        // Non-virtual interface member -- sensitive to this VarScope's trigger only
        const auto it = vscpToTrig.find(vscp);
        if (it != vscpToTrig.end()) triggers.insert(it->second);
    }
    // May add none if sensIfacep() is set but no VIF write targets this member
}

//============================================================================
// Eval region builder

// Create the evaluation function of a scheduling region. The loops iterating
// the regions live in the run-time library (see VerilatedEvalLoop), which
// invokes this function once per iteration of the region's loop via a virtual
// method on the model (see V3EmitCModel). The function returns true if the
// region did any work, in which case the loop iterates again.
void createEvalRegion(
    AstNetlist* netlistp,  //
    VEval eval,  // The entry point of the current region
    // Index of the region's 'first iteration' extra trigger, if it has one, otherwise ignored
    uint32_t firstIterTrigger,
    const TriggerKit& trigKit,  // The trigger kit
    AstVarScope* trigp,  // The trigger vector - may be nullptr if no triggers
    AstNodeExpr* condp,  // Explicit condition to also run 'phaseWorkp' - may be nullptr
    AstNodeStmt* phasePrepp,  // Prep statements run before checking triggers
    AstNodeStmt* phaseWorkp  // The work to do if anything triggered
) {
    UASSERT(!eval.firstIteration() || trigp,
            "Region without triggers cannot need a first iteration flag");

    // All work is under a trigger or condition, so with neither the region has
    // nothing to evaluate, and what we create below reduces to a no-op function.

    const std::string tag = eval.tag();
    AstTopScope* const topScopep = netlistp->topScopep();
    FileLine* const flp = netlistp->fileline();

    // Populate the trigger dump entry point function
    if (trigp) {
        netlistp->dumpTriggersFuncp(eval)->addStmtsp(trigKit.newDumpCall(trigp, tag, false));
    }

    AstCFunc* const funcp = netlistp->evalFuncp(eval);

    // A flag is passed from the run-time eval loop if this is the first iteration of the
    // current loop
    if (eval.firstIteration()) {
        AstVarScope* const firstIterArgp = util::newArgument(funcp, netlistp->findBitDType(),
                                                             "firstIteration", VDirection::INPUT);

        // Set the region's 'first iteration' trigger straight from the argument
        funcp->addStmtsp(trigKit.newExtraTriggerAssignment(firstIterArgp, firstIterTrigger));

        // Only 'stl' also needs a module level flag, for design logic that reads
        // it directly (see V3Timing). Those reads can be anywhere in the design,
        // hence module level. Always created, even if nothing reads it.
        // TODO: get rid of this special case
        if (eval == VEval::STL) {
            AstVarScope* const firstIterp = netlistp->stlFirstIterationp();
            firstIterp->varp()->noReset(true);
            firstIterp->varp()->isInternal(true);
            funcp->addStmtsp(new AstAssign{flp, new AstVarRef{flp, firstIterp, VAccess::WRITE},
                                           new AstVarRef{flp, firstIterArgp, VAccess::READ}});
        }
    }

    {
        // Add the preparatory statements
        funcp->addStmtsp(phasePrepp);

        // The execute flag
        AstVarScope* const executeFlagp = topScopep->createTemp("__V" + tag + "Execute", 1);
        executeFlagp->varp()->noReset(true);

        // If there is work in this region, execute it if any triggers fired
        if (phaseWorkp) {
            AstNodeExpr* const lhsp = new AstVarRef{flp, executeFlagp, VAccess::WRITE};
            // Execute if any triggers are fired, or the explicit condition holds
            AstNodeExpr* rhsp = condp;
            if (trigp) {
                AstNodeExpr* const anySetp = trigKit.newAnySetCall(trigp);
                rhsp = condp ? new AstLogOr{flp, anySetp, condp} : anySetp;
            }
            UASSERT_OBJ(rhsp, funcp, "Region with work needs triggers or a condition");
            funcp->addStmtsp(new AstAssign{flp, lhsp, rhsp});

            // Add the work
            AstIf* const ifp = new AstIf{flp, new AstVarRef{flp, executeFlagp, VAccess::READ}};
            ifp->addThensp(phaseWorkp);
            funcp->addStmtsp(ifp);
        }

        // The function returns true iff it did run work
        AstNodeExpr* const retp
            = phaseWorkp
                  ? static_cast<AstNodeExpr*>(new AstVarRef{flp, executeFlagp, VAccess::READ})
                  : static_cast<AstNodeExpr*>(new AstConst{flp, AstConst::BitFalse{}});
        funcp->addStmtsp(new AstCReturn{flp, retp});
    }
}

//============================================================================
// Collect and classify all logic in the design

LogicClasses gatherLogicClasses(AstNetlist* netlistp) {
    LogicClasses result;
    VNDeleter deleter;  // Deletes the AstActives once their processes are moved

    netlistp->foreach([&](AstScope* scopep) {
        scopep->foreach([&](AstActive* activep) {
            AstSenTree* const senTreep = activep->sentreep();
            ProcessList* logicClassp = nullptr;
            if (senTreep->hasStatic()) {
                UASSERT_OBJ(!senTreep->sensesp()->nextp(), activep,
                            "static initializer with additional sensitivities");
                logicClassp = &result.m_static;
            } else if (senTreep->hasInitial()) {
                UASSERT_OBJ(!senTreep->sensesp()->nextp(), activep,
                            "'initial' logic with additional sensitivities");
                logicClassp = &result.m_initial;
            } else if (senTreep->hasFinal()) {
                UASSERT_OBJ(!senTreep->sensesp()->nextp(), activep,
                            "'final' logic with additional sensitivities");
                logicClassp = &result.m_final;
            } else if (senTreep->hasCombo()) {
                UASSERT_OBJ(!senTreep->sensesp()->nextp(), activep,
                            "combinational logic with additional sensitivities");
                if (activep->isPostponed()) {
                    UASSERT_OBJ(!activep->procsp()->nextp(), activep,
                                "AlwaysPostponed must be alone under its active");
                    logicClassp = &result.m_postponed;
                } else {
                    logicClassp = &result.m_comb;
                }
            } else {
                UASSERT_OBJ(senTreep->hasClocked(), activep, "What else could it be?");
                if (VN_IS(activep->procsp(), AlwaysObserved)) {
                    logicClassp = &result.m_observed;
                } else if (VN_IS(activep->procsp(), AlwaysReactive)) {
                    logicClassp = &result.m_reactive;
                } else {
                    logicClassp = &result.m_clocked;
                }
            }
            // Move the processes to their class, the AstActive is no longer needed
            while (AstNodeProcedure* const procp = activep->procsp()) {
                procp->unlinkFrBack();
                // Only combinational logic has implicit sensitivities
                std::unordered_set<const AstVarScope*> implicitSensitivities;
                if (senTreep->hasCombo()) {
                    implicitSensitivities = util::computeImplicitSensitivities(procp);
                }
                ProcessList* procListp = logicClassp;
                if (logicClassp == &result.m_comb) {
                    // Combinational logic without implicit sensitivities is really an
                    // initial block in disguise, V3Order would prune it otherwise.
                    if (implicitSensitivities.empty()) {
                        procListp = &result.m_initial;
                    } else if (procp->rtmdOnlyComb()) {
                        procListp = &result.m_rtmdComb;
                    }
                }
                procListp->add({scopep, senTreep, procp, std::move(implicitSensitivities)});
            }
            VL_DO_DANGLING(deleter.pushDeletep(activep->unlinkFrBack()), activep);
        });
    });

    return result;
}

//============================================================================
// Simple ordering in source order

void orderSequentially(AstCFunc* funcp, ProcessList& procList) {
    // Create new subfunc for scope
    const auto createNewSubFuncp = [&](AstScope* const scopep) {
        const string subName{funcp->name() + "__" + scopep->nameDotless()};
        AstCFunc* const subFuncp = new AstCFunc{scopep->fileline(), subName, scopep};
        subFuncp->isLoose(true);
        subFuncp->isConst(false);
        subFuncp->declPrivate(true);
        subFuncp->slow(funcp->slow());
        scopep->addBlocksp(subFuncp);
        // Call it from the top function
        funcp->addStmtsp(util::callVoidFunc(subFuncp));
        return subFuncp;
    };
    const VNUser1InUse user1InUse;  // AstScope -> AstCFunc: the sub-function for the scope
    const VNUser2InUse user2InUse;  // AstScope -> int: sub-function counter used for names
    for (const Process& process : procList) {
        AstScope* const scopep = process.m_scopep;
        AstNodeProcedure* const procp = process.m_procp;
        // Create a sub-function per scope so we can V3Combine them later
        if (!scopep->user1p()) scopep->user1p(createNewSubFuncp(scopep));
        // Add statements to sub-function
        auto* subFuncp = VN_AS(scopep->user1p(), CFunc);
        if (AstNodeStmt* const bodyp = procp->stmtsp()) {
            bodyp->unlinkFrBackWithNext();
            // If the process is suspendable, we need a separate function (a coroutine)
            if (procp->isSuspendable()) {
                funcp->slow(false);
                subFuncp = createNewSubFuncp(scopep);
                subFuncp->name(subFuncp->name() + "__Vtiming__" + cvtToStr(scopep->user2Inc()));
                subFuncp->rtnType("VlCoroutine");
                const AstInitial* const initialp = VN_CAST(procp, Initial);
                if (initialp && initialp->inReactive()) subFuncp->isProgramInitial(true);
            }
            subFuncp->addStmtsp(bodyp);
            if (procp->needsVlProcess()) subFuncp->setNeedsVlProcess();
            // A coroutine holds a single process, so it is complete here
            if (procp->isSuspendable()) util::splitCheck(subFuncp);
        }
    }
    // Split sub-functions once complete
    for (const Process& process : procList) {
        AstScope* const scopep = process.m_scopep;
        if (AstCFunc* const subFuncp = VN_AS(scopep->user1p(), CFunc)) {
            util::splitCheck(subFuncp);
            scopep->user1p(nullptr);
        }
    }
    procList.deleteProcesses();
}

//============================================================================
// Create simply ordered functions

AstCFunc* createStatic(AstNetlist* netlistp, LogicClasses& logicClasses) {
    AstCFunc* const funcp = netlistp->evalFuncp(VEval::STATIC);

    // Level-based module sorting can reorder packages so that an importing
    // package runs before the imported one.  Re-sort package entries by source
    // file position to restore compilation order (IEEE 1800-2023 26.3).
    ProcessList& procList = logicClasses.m_static;
    std::stable_sort(procList.begin(), procList.end(), [](const Process& a, const Process& b) {
        const AstNodeModule* const modAp = a.m_scopep->modp();
        const AstNodeModule* const modBp = b.m_scopep->modp();
        const bool isPkgA = VN_IS(modAp, Package);
        const bool isPkgB = VN_IS(modBp, Package);
        if (isPkgA != isPkgB) return isPkgA;  // Packages before non-packages
        if (isPkgA && isPkgB) {
            // Sort packages by source file position (compilation order)
            return modAp->fileline()->operatorCompare(*modBp->fileline()) < 0;
        }
        return false;  // Both non-package: preserve original order
    });

    orderSequentially(funcp, procList);
    return funcp;  // Not splitting yet as it is not final
}

void createInitial(AstNetlist* netlistp, LogicClasses& logicClasses) {
    AstCFunc* const funcp = netlistp->evalFuncp(VEval::INITIAL);
    orderSequentially(funcp, logicClasses.m_initial);
    util::splitCheck(funcp);
}

// A kept input port has its own storage. Sample its driver before recording edge history,
// as its continuous assignment first runs in the settle region.
void initializeClockPorts(AstNetlist* netlistp, AstCFunc* staticp, const ProcessList& comb) {
    const VNUser1InUse user1InUse;  // AstVarScope -> pending port copy (AstAssignW)
    bool hasCopies = false;
    for (const Process& process : comb) {
        AstAssignW* const assignp = VN_CAST(process.m_procp->stmtsp(), AssignW);
        if (!assignp || assignp->nextp()) continue;
        const AstVarRef* const lhsp = VN_CAST(assignp->lhsp(), VarRef);
        if (lhsp && lhsp->varp()->keepPort() && !assignp->isTimingControl()
            && (VN_IS(assignp->rhsp(), VarRef) || VN_IS(assignp->rhsp(), Const))) {
            lhsp->varScopep()->user1p(assignp);
            hasCopies = true;
        }
    }
    if (!hasCopies) return;
    // Consume each copy once and prepend its initializer so drivers run first.
    const auto initialize = [staticp](const AstVarRef* refp) {
        AstAssign* initsp = nullptr;
        while (refp) {
            AstVarScope* const vscp = refp->varScopep();
            const AstAssignW* const copyp = VN_AS(vscp->user1p(), AssignW);
            if (!copyp) break;
            vscp->user1p(nullptr);
            AstAssign* const initp
                = new AstAssign{copyp->fileline(), copyp->lhsp()->cloneTree(false),
                                copyp->rhsp()->cloneTree(false)};
            initsp = AstNode::addNext(initp, initsp);
            refp = VN_CAST(copyp->rhsp(), VarRef);
        }
        if (initsp) staticp->addStmtsp(initsp);
    };
    // The global list owns each sensitivity tree once. Visit only the sampled
    // expression of each item. An iff condition does not contribute to edge history.
    for (const AstSenTree* treep = netlistp->topScopep()->senTreesp(); treep;
         treep = VN_AS(treep->nextp(), SenTree)) {
        for (const AstSenItem* itemp = treep->sensesp(); itemp;
             itemp = VN_AS(itemp->nextp(), SenItem)) {
            if (itemp->sensp()) itemp->sensp()->foreach(initialize);
        }
    }
}

void createPostponed(AstNetlist* netlistp, LogicClasses& logicClasses) {
    AstCFunc* const funcp = netlistp->evalFuncp(VEval::POSTPONED);
    orderSequentially(funcp, logicClasses.m_postponed);
    util::splitCheck(funcp);
}

void createFinal(AstNetlist* netlistp, LogicClasses& logicClasses) {
    AstCFunc* const funcp = netlistp->evalFuncp(VEval::FINAL);
    orderSequentially(funcp, logicClasses.m_final);
    util::splitCheck(funcp);
}

//============================================================================
// Helper that creates virtual interface value-change triggers

void addVirtIfaceTriggerAssignments(AstNetlist* netlistp, AstCFunc* initFuncp,
                                    const VirtIfaceTriggers& virtIfaceTriggers,
                                    uint32_t firstIndex, const TriggerKit& trigKit) {
    uint32_t index = firstIndex;
    for (const auto& entry : virtIfaceTriggers.m_triggers) {
        trigKit.addValueChangeTriggerAssignment(netlistp, initFuncp, entry.m_vscp, index);
        ++index;
    }
}

// Order the combinational logic to create the 'stl' region
void createSettle(AstNetlist* netlistp, AstCFunc* const initFuncp, SenExprBuilder& senExprBulider,
                  LogicClasses& logicClasses, const CovergroupRefBindings& cgRefBindings) {
    // Clone, because ordering is destructive, but we still need them for the other regions
    ProcessList comb = logicClasses.m_comb.clone();
    ProcessList hybrid = logicClasses.m_hybrid.clone();

    // We have an extra trigger denoting this is the first iteration of the settle loop
    TriggerKit::ExtraTriggers extraTriggers;
    const uint32_t firstIterationTrigger = extraTriggers.allocate("first iteration");

    // Gather the relevant sensitivity expressions and create the trigger kit
    const auto& senTreeps = getSenTreesUsedBy({&comb, &hybrid});
    const TriggerKit trigKit = TriggerKit::create(netlistp, initFuncp, senExprBulider, {},
                                                  senTreeps, "stl", extraTriggers, true, false);

    // Add trigger indices (comb has none, so only do the hybrid)
    addTriggerIndices(hybrid, trigKit, false);

    // First trigger is for pure combinational triggers (first iteration)
    const uint32_t inputChanged = trigKit.extraTriggerIndex(firstIterationTrigger);

    // Create and the body function
    AstCFunc* const stlFuncp = V3Order::order(
        {&comb, &hybrid}, trigKit, trigKit.vscp(), cgRefBindings, "stl", false, true,
        [=](const AstVarScope*, std::set<uint32_t>& triggers) { triggers.insert(inputChanged); });
    util::splitCheck(stlFuncp);

    // Create the region evaluation function
    createEvalRegion(  //
        netlistp, VEval::STL, firstIterationTrigger, trigKit,
        // Use trigger
        trigKit.vscp(), nullptr,
        // Explicit condition
        // Prep statements: Compute the current 'stl' triggers
        [&trigKit] {
            AstNodeStmt* const stmtp = trigKit.newCompBaseCall();
            if (stmtp) stmtp->addNext(trigKit.newDumpCall(trigKit.vscp(), trigKit.name(), true));
            return stmtp;
        }(),
        // Work statements: Invoke the 'stl' function
        util::callVoidFunc(stlFuncp));
}

// Order the combinational logic computing values observable only via the RTMD.
void createRtmdcombRegion(AstNetlist* netlistp, LogicClasses& logicClasses,
                          const CovergroupRefBindings& cgRefBindings) {
    AstCFunc* const bodyp
        = V3Order::orderUntriggered({&logicClasses.m_rtmdComb}, cgRefBindings, "rtmdcomb");
    util::splitCheck(bodyp);
    netlistp->evalFuncp(VEval::RTMDCOMB)->addStmtsp(util::callVoidFunc(bodyp));
}

//============================================================================
// Order the replicated combinational logic to create the 'ico' region

void createIcoRegion(AstNetlist* netlistp, AstCFunc* const initFuncp,
                     SenExprBuilder& senExprBuilder, ProcessList& logic,
                     const VirtIfaceTriggers& virtIfaceTriggers,
                     const CovergroupRefBindings& cgRefBindings) {
    // SystemC only: Any top level inputs feeding a combinational logic must be marked,
    // so we can make them sc_sensitive
    if (v3Global.opt.systemC()) {
        for (const Process& process : logic) {
            process.m_procp->foreach([](AstVarRef* refp) {
                if (refp->access().isWriteOnly()) return;
                AstVarScope* const vscp = refp->varScopep();
                if (vscp->scopep()->isTop() && vscp->varp()->isNonOutput()) {
                    vscp->varp()->scSensitive(true);
                }
            });
        }
    }

    // We have some extra trigger denoting external conditions
    AstVarScope* const dpiExportTriggerVscp = netlistp->dpiExportTriggerp();

    TriggerKit::ExtraTriggers extraTriggers;
    const uint32_t firstIterationTrigger = extraTriggers.allocate("first iteration");
    const uint32_t dpiExportTriggerIndex = dpiExportTriggerVscp
                                               ? extraTriggers.allocate("DPI export trigger")
                                               : std::numeric_limits<uint32_t>::max();
    const uint32_t firstVifTriggerIndex = extraTriggers.size();
    for (const auto& entry : virtIfaceTriggers.m_triggers) {
        extraTriggers.allocate("virtual interface member: " + entry.m_ifacep->name() + "."
                               + entry.m_memberp->name());
    }

    // Create the input change detect SenTrees.
    // If there is a lot of combinationallogic hanging of the top level inputs, we can save
    // a lot of work by only evaluating it if an input has actually changed. This in
    // paticular helps hierarchical models partitioned across combinaitonal boundaries.
    // The change detect itself should be fairly cheap otherwise so alway do it.
    // For correctness, don't create a change detect for top level inputs also written
    // by the design, as the change detect 'previous value' would get out of sync.
    // Also omit a SenTree for types that don't have the required '!=' operator.
    // Any signal that does not have an explicit change detect trigger will fall back to
    // using the 'first iteration' trigger, same as if this optimization was disabled.
    std::unordered_map<const AstVarScope*, AstSenTree*> inp2changedp;
    std::vector<AstSenTree*> icoChangeSenTreeps;
    if (v3Global.opt.fIcoChangeDetect().isTrue()) {
        FileLine* const flp = netlistp->fileline();
        AstScope* const scopep = netlistp->topScopep()->scopep();
        for (AstVarScope* const vscp : scopep->varspList()) {
            // Only for top level ports, assume outputs don't change externally
            if (!vscp->varp()->isPrimaryInish()) continue;
            // Don't do if written by the design - wouldn't update the change detect 'prev' value
            if (vscp->varp()->icoMaybeWritten()) continue;
            // Don't do if forceable, as we can't see the actual value - this is belt and braces
            if (vscp->varp()->isForced()) continue;
            // Can't handle unpacked arrays (they have special types when primary input)
            if (VN_IS(vscp->dtypep()->skipRefp(), UnpackArrayDType)) continue;
            // Similarly to arrays, can't handle SystemC types
            if (vscp->varp()->isSc()) continue;
            // Create a sen tree triggered when this input changes
            AstSenTree*& senTreepr = inp2changedp[vscp];
            UASSERT_OBJ(!senTreepr, vscp, "Duplicate input change detect trigger");
            AstVarRef* const refp = new AstVarRef{flp, vscp, VAccess::READ};
            AstSenItem* const senItemp = new AstSenItem{flp, VEdgeType::ET_CHANGED, refp};
            senTreepr = new AstSenTree{flp, senItemp};
            icoChangeSenTreeps.push_back(senTreepr);
        }
    }
    V3Stats::addStat("Scheduling, 'ico' change detect triggers", icoChangeSenTreeps.size());

    // Gather the relevant sensitivity expressions and create the trigger kit
    std::vector<const AstSenTree*> senTreeps = getSenTreesUsedBy({&logic});
    senTreeps.insert(senTreeps.end(), icoChangeSenTreeps.begin(), icoChangeSenTreeps.end());
    const TriggerKit trigKit = TriggerKit::create(netlistp, initFuncp, senExprBuilder, {},
                                                  senTreeps, "ico", extraTriggers, false, false);
    std::ignore = senExprBuilder.getAndClearResults();

    if (dpiExportTriggerVscp) {
        trigKit.addExtraTriggerAssignment(dpiExportTriggerVscp, dpiExportTriggerIndex);
    }
    addVirtIfaceTriggerAssignments(netlistp, initFuncp, virtIfaceTriggers, firstVifTriggerIndex,
                                   trigKit);

    // Add trigger indices
    addTriggerIndices(logic, trigKit, false);

    // The 'first iteration' trigger for top level inputs
    const uint32_t firstIterTrigger = trigKit.extraTriggerIndex(firstIterationTrigger);

    const auto& vifVscpToTrigIco
        = virtIfaceTriggers.makeVscpToTrigMap(trigKit, firstVifTriggerIndex);

    // Create and Order the body function
    AstCFunc* const icoFuncp = V3Order::order(
        {&logic}, trigKit, trigKit.vscp(), cgRefBindings, "ico", false, false,
        [&](const AstVarScope* vscp, std::set<uint32_t>& triggers) {
            AstVar* const varp = vscp->varp();
            // If it has an explicit change detect trigger, use that,
            // otherwise fall back to using the 'first iteration' trigger
            auto it = inp2changedp.find(vscp);
            if (it != inp2changedp.end()) {
                triggers.insert(trigKit.senItem2TrigIdx(it->second->sensesp()));
            } else if (varp->isPrimaryInish() || varp->isSigUserRWPublic() || varp->sampled()) {
                triggers.insert(firstIterTrigger);
            }
            // Add other triggers
            if (varp->isWrittenByDpi())
                triggers.insert(trigKit.extraTriggerIndex(dpiExportTriggerIndex));
            if (vscp->varp()->sensIfacep() || vscp->varp()->isVirtIface()) {
                addTriggeredIface(vscp, vifVscpToTrigIco, virtIfaceTriggers, triggers);
            }
        });
    util::splitCheck(icoFuncp);

    // Create the region evaluation function
    createEvalRegion(  //
        netlistp, VEval::ICO, firstIterationTrigger, trigKit,
        // Use trigger
        trigKit.vscp(), nullptr,
        // Prep statements: Compute the current 'ico' triggers
        [&trigKit] {
            AstNodeStmt* const stmtp = trigKit.newCompBaseCall();
            if (stmtp) stmtp->addNext(trigKit.newDumpCall(trigKit.vscp(), trigKit.name(), true));
            return stmtp;
        }(),
        // Work statements: Invoke the 'ico' function
        util::callVoidFunc(icoFuncp));

    // Release temporary input change detect SenTrees
    for (AstSenTree* const senTreep : icoChangeSenTreeps)
        VL_DO_DANGLING(senTreep->deleteTree(), senTreep);
    icoChangeSenTreeps.clear();
}

//============================================================================
// EvalKit groups items that have to be passed to createEval() for a given eval region

struct EvalKit final {
    // The AstVarScope representing the region's trigger vector
    AstVarScope* const m_vscp = nullptr;
    // The AstCFunc that evaluates the region's logic
    AstCFunc* const m_funcp = nullptr;
    // Is this kit used/required?
    bool empty() const { return !m_funcp; }
};

//============================================================================
// Create the evaluation function of each region of a time step

void createEval(AstNetlist* netlistp,  //
                const TriggerKit& trigKit,  //
                const EvalKit& actKit,  //
                const EvalKit& nbaKit,  //
                const EvalKit& obsKit,  //
                const EvalKit& reactKit,  //
                TimingKit& timingKit,  //
                AstVarScope* reactResumedVscp  // Set when program threads resumed, if any
) {
    FileLine* const flp = netlistp->fileline();

    // Grab the delay scheduler variable, if any
    AstVarScope* const delaySchedVscp = TimingKit::getDelayScheduler(netlistp);

    // 'createResume' consumes the contents that 'createReady' needs, so do the right order
    AstCCall* const timingReadyp = timingKit.createReady(trigKit.vscp());
    AstCCall* const timingResumep = timingKit.createResume(trigKit.vscp());

    // Create the 'act' region
    createEvalRegion(  //
        netlistp, VEval::ACT, 0, trigKit,
        // Use trigger
        actKit.m_vscp, nullptr,
        // Prep statements
        [&]() {
            // Compute the current 'act' triggers - the NBA triggers are the latched value
            AstNodeStmt* stmtsp = trigKit.newCompBaseCall();
            AstNodeStmt* const dumpp
                = stmtsp ? trigKit.newDumpCall(trigKit.vscp(), trigKit.name(), true) : nullptr;
            // Mark as ready for triggered awaits
            if (timingReadyp) stmtsp = AstNode::addNext(stmtsp, timingReadyp->makeStmt());
            if (AstVarScope* const vscAccp = trigKit.vscAccp()) {
                stmtsp = AstNode::addNext(stmtsp, trigKit.newOrIntoCall(actKit.m_vscp, vscAccp));
            }
            stmtsp = AstNode::addNext(stmtsp, trigKit.newCompExtCall(nbaKit.m_vscp));
            stmtsp = AstNode::addNext(stmtsp, dumpp);
            // Latch the 'act' triggers under the 'nba' triggers
            stmtsp = AstNode::addNext(stmtsp, trigKit.newOrIntoCall(nbaKit.m_vscp, actKit.m_vscp));
            //
            return stmtsp;
        }(),
        // Work statements
        [&]() {
            AstNodeStmt* workp = nullptr;
            if (AstVarScope* const actAccp = trigKit.vscAccp()) {
                AstCMethodHard* const cCallp = new AstCMethodHard{
                    flp, new AstVarRef{flp, actAccp, VAccess::WRITE}, VCMethod::UNPACKED_FILL,
                    new AstConst{flp, AstConst::Unsized64{}, 0}};
                cCallp->dtypeSetVoid();
                workp = AstNode::addNext(workp, cCallp->makeStmt());
            }
            // Resume triggered timing schedulers
            if (timingResumep) workp = AstNode::addNext(workp, timingResumep->makeStmt());
            // Invoke the 'act' function
            workp = AstNode::addNext(workp, util::callVoidFunc(actKit.m_funcp));
            //
            return workp;
        }());

    // Create the 'inact' region
    createEvalRegion(  //
        netlistp, VEval::INACT, 0, trigKit,
        // Use explicit condition
        nullptr,
        [&]() -> AstNodeExpr* {
            if (!delaySchedVscp) return nullptr;
            // Run if any zero delays are pending
            AstNodeExpr* const callp
                = new AstCMethodHard{flp, new AstVarRef{flp, delaySchedVscp, VAccess::READ},
                                     VCMethod::SCHED_AWAITING_ZERO_DELAY};
            callp->dtypeSetBit();
            return callp;
        }(),
        // Prep statements
        nullptr,
        // Work statements
        [&]() -> AstNodeStmt* {
            if (!delaySchedVscp) {
                // Nothing to do if there are no delays at all in the design
                return nullptr;
            } else if (v3Global.usesZeroDelay()) {
                // Resume processes watiting for #0 delay
                AstCMethodHard* const callp = new AstCMethodHard{
                    flp, new AstVarRef{flp, delaySchedVscp, VAccess::READWRITE},
                    VCMethod::SCHED_RESUME_ZERO_DELAY};
                callp->dtypeSetVoid();
                return callp->makeStmt();
            } else {
                // Assumption was that the design doesn't use #0 delays.
                // Die at run-time if it does.
                AstCStmt* const stmtp = new AstCStmt{flp};
                const FileLine* const locp = netlistp->topModulep()->fileline();
                const std::string& file = VIdProtect::protect(locp->filename());
                const std::string& line = std::to_string(locp->lineno());
                stmtp->add("VL_FATAL_MT(\"" + V3OutFormatter::quoteNameControls(file) + "\", "
                           + line
                           + ", \"\", \"ZERODLY: Design Verilated with '--no-sched-zero-delay', "
                           + "but #0 delay executed at runtime\");");
                return stmtp;
            }
        }());

    // Create the 'nba' region
    createEvalRegion(  //
        netlistp, VEval::NBA, 0, trigKit,
        // Use trigger
        nbaKit.m_vscp, nullptr,
        // Prep statements
        nullptr,
        // Work statements
        [&]() {
            AstNodeStmt* workp = nullptr;
            // Latch the 'nba' trigger flags under the following region's trigger flags
            if (!obsKit.empty()) {
                workp = trigKit.newOrIntoCall(obsKit.m_vscp, nbaKit.m_vscp);
            } else if (!reactKit.empty()) {
                workp = trigKit.newOrIntoCall(reactKit.m_vscp, nbaKit.m_vscp);
            }
            // Invoke the 'nba' function
            workp = AstNode::addNext(workp, util::callVoidFunc(nbaKit.m_funcp));
            // Clear the 'nba' triggers
            workp = AstNode::addNext(workp, trigKit.newClearCall(nbaKit.m_vscp));
            //
            return workp;
        }());

    // Create the 'obs' region
    createEvalRegion(  //
        netlistp, VEval::OBS, 0, trigKit,
        // Use trigger
        obsKit.m_vscp, nullptr,
        // Prep statements
        nullptr,
        // Work statements
        [&]() -> AstNodeStmt* {
            if (obsKit.empty()) return nullptr;
            AstNodeStmt* workp = nullptr;
            // Latch the Observed trigger flags under the Reactive trigger flags
            if (!reactKit.empty()) {
                workp = trigKit.newOrIntoCall(reactKit.m_vscp, obsKit.m_vscp);
            }
            // Invoke the 'obs' function
            workp = AstNode::addNext(workp, util::callVoidFunc(obsKit.m_funcp));
            // Clear the 'obs' triggers
            workp = AstNode::addNext(workp, trigKit.newClearCall(obsKit.m_vscp));
            //
            return workp;
        }());

    // Create the 'react' region, which also runs if program threads are pending
    AstNodeExpr* awaitingReactivep = nullptr;
    if (reactResumedVscp) {
        AstCMethodHard* const callp
            = new AstCMethodHard{flp, new AstVarRef{flp, delaySchedVscp, VAccess::READ},
                                 VCMethod::SCHED_AWAITING_REACTIVE};
        callp->dtypeSetBit();
        awaitingReactivep = callp;
    }
    createEvalRegion(  //
        netlistp, VEval::REACT, 0, trigKit,
        // Use trigger
        reactKit.m_vscp,
        // Also run if program threads are pending in the delay scheduler
        awaitingReactivep,
        // Prep statements
        nullptr,
        // Work statements
        [&]() -> AstNodeStmt* {
            AstNodeStmt* workp = nullptr;
            if (!reactKit.empty()) {
                // Invoke the 'react' function
                workp = util::callVoidFunc(reactKit.m_funcp);
                // Clear the 'react' triggers
                workp = AstNode::addNext(workp, trigKit.newClearCall(reactKit.m_vscp));
            }
            if (reactResumedVscp) {
                // Resume pending program threads, noting if any
                AstCMethodHard* const callp = new AstCMethodHard{
                    flp, new AstVarRef{flp, delaySchedVscp, VAccess::READWRITE},
                    VCMethod::SCHED_RESUME_REACTIVE};
                callp->dtypeSetBit();
                workp = AstNode::addNext(
                    workp, new AstAssign{flp, new AstVarRef{flp, reactResumedVscp, VAccess::WRITE},
                                         callp});
            }
            return workp;
        }());
}

}  // namespace

//============================================================================
// Helper that builds virtual interface trigger sentrees

VirtIfaceTriggers::VscpTrigMap VirtIfaceTriggers::makeVscpToTrigMap(const TriggerKit& trigKit,
                                                                    uint32_t firstIndex) const {
    VscpTrigMap map;
    uint32_t index = firstIndex;
    for (const auto& entry : m_triggers) {
        map.emplace(entry.m_vscp, trigKit.extraTriggerIndex(index));
        ++index;
    }
    return map;
}

//============================================================================
// Top level entry-point to scheduling

void schedule(AstNetlist* netlistp) {
    const auto addSizeStat = [](const string& name, const ProcessList& procList) {
        uint64_t size = 0;
        for (const Process& process : procList) size += process.m_procp->nodeCount();
        V3Stats::addStat("Scheduling, " + name, size);
    };

    // Step 2: Prepare external domains for timing and virtual interfaces
    // Create extra triggers for virtual interfaces
    const auto& virtIfaceTriggers = makeVirtIfaceTriggers(netlistp);
    // Resolve what covergroup reference formal arguments are bound to, which is visible here
    // but not from V3Order, where the reads through them must be modeled
    const CovergroupRefBindings& cgRefBindings = makeCovergroupRefBindings(netlistp);
    // Prepare timing-related logic and external domains
    TimingKit timingKit = prepareTiming(netlistp);

    // Step 3: Gather and classify all logic in the design
    LogicClasses logicClasses = gatherLogicClasses(netlistp);

    if (v3Global.opt.stats()) {
        V3Stats::statsStage("sched-gather");
        addSizeStat("size of class: static", logicClasses.m_static);
        addSizeStat("size of class: initial", logicClasses.m_initial);
        addSizeStat("size of class: final", logicClasses.m_final);
    }

    // Step 4: Schedule static, initial and final logic classes in source order
    AstCFunc* const staticp = createStatic(netlistp, logicClasses);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-static");

    createInitial(netlistp, logicClasses);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-initial");

    createFinal(netlistp, logicClasses);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-final");

    // Step 5: Break combinational cycles by introducing hybrid logic
    breakCycles(netlistp, logicClasses);
    initializeClockPorts(netlistp, staticp, logicClasses.m_comb);
    if (v3Global.opt.stats()) {
        addSizeStat("size of class: clocked", logicClasses.m_clocked);
        addSizeStat("size of class: combinational", logicClasses.m_comb);
        addSizeStat("size of class: hybrid", logicClasses.m_hybrid);
        addSizeStat("size of class: rtmd combinational", logicClasses.m_rtmdComb);
        V3Stats::statsStage("sched-break-cycles");
    }

    // We pass around a single SenExprBuilder instance, as we only need one set of 'prev' variables
    // for edge/change detection in sensitivity expressions, which this keeps track of.
    AstTopScope* const topScopep = netlistp->topScopep();
    AstScope* const scopeTopp = topScopep->scopep();
    SenExprBuilder senExprBuilder{scopeTopp, "__Vtrigprevexpr"};

    // Step 6: Create 'settle' region that restores the combinational invariant
    createSettle(netlistp, staticp, senExprBuilder, logicClasses, cgRefBindings);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-settle");

    // Step 6b: Create 'rtmdcomb' region computing the combinational logic only read by the RTMD
    createRtmdcombRegion(netlistp, logicClasses, cgRefBindings);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-rtmdcomb");

    // Step 7: Partition the clocked and combinational (including hybrid) logic into pre/act/nba.
    // All clocks (signals referenced in an AstSenTree) generated via a blocking assignment
    // (including combinationally generated signals) are computed within the act region.
    LogicRegions logicRegions = partition(logicClasses);
    if (v3Global.opt.stats()) {
        addSizeStat("size of region: Active Pre", logicRegions.m_pre);
        addSizeStat("size of region: Active", logicRegions.m_act);
        addSizeStat("size of region: NBA", logicRegions.m_nba);
        addSizeStat("size of region: Observed", logicRegions.m_obs);
        addSizeStat("size of region: Reactive", logicRegions.m_react);
        V3Stats::statsStage("sched-partition");
    }

    // Step 8: Replicate combinational logic
    LogicReplicas logicReplicas = replicateLogic(logicRegions);
    if (v3Global.opt.stats()) {
        addSizeStat("size of replicated logic: Input", logicReplicas.m_ico);
        addSizeStat("size of replicated logic: Active", logicReplicas.m_act);
        addSizeStat("size of replicated logic: NBA", logicReplicas.m_nba);
        addSizeStat("size of replicated logic: Observed", logicReplicas.m_obs);
        addSizeStat("size of replicated logic: Reactive", logicReplicas.m_react);
        V3Stats::statsStage("sched-replicate");
    }

    // Step 9: Create the input combinational logic
    createIcoRegion(netlistp, staticp, senExprBuilder, logicReplicas.m_ico, virtIfaceTriggers,
                    cgRefBindings);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-create-ico");

    // Step 10: Create the triggers
    AstVarScope* const dpiExportTriggerVscp = netlistp->dpiExportTriggerp();
    netlistp->dpiExportTriggerp(nullptr);  // Finished with this here

    // We may have an extra trigger for variable updated in DPI exports
    TriggerKit::ExtraTriggers extraTriggers;
    const uint32_t dpiExportTriggerIndex = dpiExportTriggerVscp
                                               ? extraTriggers.allocate("DPI export trigger")
                                               : std::numeric_limits<uint32_t>::max();
    // Program threads resumed in the 'react' region write variables after the triggers they
    // awaited fired in 'act', so their writes need an extra trigger
    AstVarScope* const reactResumedVscp
        = v3Global.usesReactiveTiming() ? topScopep->createTemp("__VreactResumed", 1) : nullptr;
    const uint32_t reactResumedTriggerIndex
        = reactResumedVscp ? extraTriggers.allocate("program threads resumed")
                           : std::numeric_limits<uint32_t>::max();
    const uint32_t firstVifTriggerIndex = extraTriggers.size();
    for (const auto& entry : virtIfaceTriggers.m_triggers) {
        extraTriggers.allocate("virtual interface member: " + entry.m_ifacep->name() + "."
                               + entry.m_memberp->name());
    }

    const auto& preTreeps = getSenTreesUsedBy({&logicRegions.m_pre});
    const auto& senTreeps = getSenTreesUsedBy({&logicRegions.m_act,  //
                                               &logicRegions.m_nba,  //
                                               &logicRegions.m_obs,  //
                                               &logicRegions.m_react,  //
                                               &timingKit.m_procList});
    const TriggerKit trigKit
        = TriggerKit::create(netlistp, staticp, senExprBuilder, preTreeps, senTreeps, "act",
                             extraTriggers, false, v3Global.usesTiming());

    if (dpiExportTriggerVscp) {
        trigKit.addExtraTriggerAssignment(dpiExportTriggerVscp, dpiExportTriggerIndex);
    }
    if (reactResumedVscp) {
        trigKit.addExtraTriggerAssignment(reactResumedVscp, reactResumedTriggerIndex);
    }
    addVirtIfaceTriggerAssignments(netlistp, staticp, virtIfaceTriggers, firstVifTriggerIndex,
                                   trigKit);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-create-triggers");

    // Note: Experiments so far show that running the Act (or Ico) regions on
    // multiple threads is always a net loss, so only use multi-threading for
    // NBA for now. This can be revised if evidence is available that it would
    // be beneficial

    // Step 11: Create the 'act' region evaluation function

    // Add the trigger indices of the input logic
    addTriggerIndices(logicRegions.m_pre, trigKit, true);
    addTriggerIndices(logicRegions.m_act, trigKit, false);
    addTriggerIndices(logicReplicas.m_act, trigKit, false);
    addTriggerIndices(timingKit.m_procList, trigKit, false);

    // External triggers of variables. Trigger indices are the same in all regions, so share.
    const std::map<const AstVarScope*, std::vector<uint32_t>> timingTriggers
        = timingKit.externalTriggerIndices(trigKit);
    const auto& vifVscpToTrig = virtIfaceTriggers.makeVscpToTrigMap(trigKit, firstVifTriggerIndex);
    const V3Order::ExternalTriggersProvider externalTriggers
        = [&](const AstVarScope* vscp, std::set<uint32_t>& triggers) {
              auto it = timingTriggers.find(vscp);
              if (it != timingTriggers.end())
                  triggers.insert(it->second.begin(), it->second.end());
              if (vscp->varp()->isWrittenByDpi()) {
                  triggers.insert(trigKit.extraTriggerIndex(dpiExportTriggerIndex));
              }
              if (reactResumedVscp && vscp->varp()->isWrittenBySuspendable()) {
                  triggers.insert(trigKit.extraTriggerIndex(reactResumedTriggerIndex));
              }
              if (vscp->varp()->sensIfacep() || vscp->varp()->isVirtIface()) {
                  addTriggeredIface(vscp, vifVscpToTrig, virtIfaceTriggers, triggers);
              }
          };

    AstCFunc* const actFuncp
        = V3Order::order({&logicRegions.m_pre, &logicRegions.m_act, &logicReplicas.m_act}, trigKit,
                         trigKit.vscp(), cgRefBindings, "act", false, false, externalTriggers);
    util::splitCheck(actFuncp);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-create-act");

    const EvalKit actKit{trigKit.vscp(), actFuncp};

    // Orders a region's logic and creates the region eval function
    const auto order = [&](const std::string& name,
                           const std::vector<V3Sched::ProcessList*>& logic) -> EvalKit {
        UINFO(2, "Scheduling " << name << " #logic = " << logic.size());
        AstVarScope* const trigVscp = trigKit.newTrigVec(name);
        // Add the trigger indices of the input logic
        for (ProcessList* procListp : logic) addTriggerIndices(*procListp, trigKit, false);

        AstCFunc* const funcp
            = V3Order::order(logic, trigKit, trigVscp, cgRefBindings, name,
                             name == "nba" && v3Global.opt.mtasks(), false, externalTriggers);

        return {trigVscp, funcp};
    };

    // Step 12: Create the 'nba' region evaluation function
    const EvalKit nbaKit = order("nba", {&logicRegions.m_nba, &logicReplicas.m_nba});
    util::splitCheck(nbaKit.m_funcp);
    if (v3Global.opt.stats()) V3Stats::statsStage("sched-create-nba");

    // Orders a region's logic and creates the region eval function (only if there is any logic in
    // the region)
    const auto orderIfNonEmpty
        = [&](const std::string& name, const std::vector<ProcessList*>& logic) -> EvalKit {
        if (logic[0]->empty())
            return {};  // if region is empty, replica is supposed to be empty as well
        const auto& kit = order(name, logic);
        if (v3Global.opt.stats()) V3Stats::statsStage("sched-create-" + name);
        return kit;
    };

    // Step 13: Create the 'obs' region evaluation function
    const EvalKit obsKit = orderIfNonEmpty("obs", {&logicRegions.m_obs, &logicReplicas.m_obs});

    // Step 14: Create the 'react' region evaluation function
    const EvalKit reactKit
        = orderIfNonEmpty("react", {&logicRegions.m_react, &logicReplicas.m_react});

    // Step 15: Create the 'postponed' region evaluation function
    createPostponed(netlistp, logicClasses);

    // Step 16: Populate the eval entry point function of each region of a time step
    createEval(netlistp, trigKit, actKit, nbaKit, obsKit, reactKit, timingKit, reactResumedVscp);

    // Step 17: Add neccessary evaluation before awaits
    beforeTrigVisitor(netlistp, senExprBuilder, trigKit);

    // Step 18: Clean up
    netlistp->clearStlFirstIterationp();
    netlistp->nbaQueuep(nullptr);  // Finished with this here
    if (AstSenTree* const senTreesp = topScopep->senTreesp()) {
        VL_DO_DANGLING(senTreesp->unlinkFrBackWithNext()->deleteTree(), senTreesp);
    }

    if (v3Global.opt.stats()) {
        // A sample() call resolved to the union over its covergroup's constructions reads more
        // than it can, which orders it against more logic than necessary
        V3Stats::addStat("Scheduling, covergroup ref sample calls, per instance",
                         cgRefBindings.numExactCalls());
        V3Stats::addStat("Scheduling, covergroup ref sample calls, per type",
                         cgRefBindings.numUnionCalls());
    }

    // Haven't split static initializer yet
    util::splitCheck(staticp);

    // Record eval stats
    netlistp->addEvalStats("sched");

    // Dump
    V3Global::dumpCheckGlobalTree("sched", 0, dumpTreeEitherLevel() >= 3);
}

}  // namespace V3Sched
