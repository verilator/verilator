// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Utility functions used by code scheduling
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2027 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
//
//
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Cfg.h"
#include "V3EmitCBase.h"
#include "V3EmitV.h"
#include "V3Order.h"
#include "V3Sched.h"
#include "V3StaticPrefix.h"
#include "V3Stats.h"

VL_DEFINE_DEBUG_FUNCTIONS;

namespace V3Sched {
namespace util {

AstCFunc* makeSubFunction(AstNetlist* netlistp, const string& name, bool slow) {
    AstScope* const scopeTopp = netlistp->topScopep()->scopep();
    AstCFunc* const funcp = new AstCFunc{netlistp->fileline(), name, scopeTopp, ""};
    funcp->dontCombine(true);
    funcp->isStatic(false);
    funcp->isLoose(true);
    funcp->slow(slow);
    funcp->isConst(false);
    funcp->declPrivate(true);
    scopeTopp->addBlocksp(funcp);
    return funcp;
}

AstVarScope* newArgument(AstCFunc* funcp, AstNodeDType* dtypep, const string& name,
                         VDirection direction) {
    FileLine* const flp = funcp->fileline();
    AstScope* const scopep = funcp->scopep();
    AstVar* const varp = new AstVar{flp, VVarType::BLOCKTEMP, name, dtypep};
    varp->funcLocal(true);
    varp->direction(direction);
    funcp->addArgsp(varp);
    AstVarScope* const vscp = new AstVarScope{flp, scopep, varp};
    scopep->addVarsp(vscp);
    return vscp;
}

AstNodeStmt* setVar(AstVarScope* vscp, uint32_t val) {
    FileLine* const flp = vscp->fileline();
    AstVarRef* const refp = new AstVarRef{flp, vscp, VAccess::WRITE};
    AstConst* const valp = new AstConst{flp, AstConst::DTyped{}, vscp->dtypep()};
    valp->num().setLong(val);
    return new AstAssign{flp, refp, valp};
}

AstNodeStmt* incrementVar(AstVarScope* vscp) {
    FileLine* const flp = vscp->fileline();
    AstVarRef* const wrefp = new AstVarRef{flp, vscp, VAccess::WRITE};
    AstVarRef* const rrefp = new AstVarRef{flp, vscp, VAccess::READ};
    AstConst* const onep = new AstConst{flp, AstConst::DTyped{}, vscp->dtypep()};
    onep->num().setLong(1);
    return new AstAssign{flp, wrefp, new AstAdd{flp, rrefp, onep}};
}

AstNodeStmt* callVoidFunc(AstCFunc* funcp) {
    if (!funcp) return nullptr;
    AstCCall* const callp = new AstCCall{funcp->fileline(), funcp};
    callp->dtypeSetVoid();
    return callp->makeStmt();
}

static AstCFunc* splitCheckCreateNewSubFunc(AstCFunc* ofuncp) {
    static std::map<AstCFunc*, uint32_t> s_funcNums;  // What split number to attach to a function
    const uint32_t funcNum = s_funcNums[ofuncp]++;
    const std::string name = ofuncp->name() + "__" + cvtToStr(funcNum);
    AstScope* const scopep = ofuncp->scopep();
    AstCFunc* const subFuncp = new AstCFunc{ofuncp->fileline(), name, scopep};
    scopep->addBlocksp(subFuncp);
    subFuncp->dontCombine(true);
    subFuncp->isStatic(ofuncp->isStatic());
    subFuncp->isLoose(true);
    subFuncp->slow(ofuncp->slow());
    subFuncp->ifdef(ofuncp->ifdef());
    subFuncp->declPrivate(ofuncp->declPrivate());
    if (ofuncp->needsVlProcess()) subFuncp->setNeedsVlProcess();
    for (AstVar* const argp : ofuncp->argspList()) {
        AstVar* const clonep = argp->cloneTree(false);
        subFuncp->addArgsp(clonep);
        AstVarScope* const vscp = new AstVarScope{clonep->fileline(), scopep, clonep};
        scopep->addVarsp(vscp);
        argp->user3p(vscp);
    }
    return subFuncp;
};

void splitCheckFinishSubFunc(AstCFunc* ofuncp, AstCFunc* subFuncp,
                             const std::unordered_map<const AstVar*, AstVarScope*>& argVscps) {
    FileLine* const flp = subFuncp->fileline();
    AstCCall* const callp = new AstCCall{subFuncp->fileline(), subFuncp};
    callp->dtypeSetVoid();
    // Pass arguments through to subfunction
    for (AstVar* const argp : ofuncp->argspList()) {
        UASSERT_OBJ(argp->direction() == VDirection::CONSTREF, argp, "Unexpected direction");
        callp->addArgsp(new AstVarRef{flp, argVscps.at(argp), VAccess::READ});
    }

    bool containsAwait = false;
    subFuncp->foreach([&](AstNode* nodep) {
        // Record if it has a CAwait
        if (VN_IS(nodep, CAwait)) containsAwait = true;
        // Redirect references to arguments to the clone in the sub-function
        if (AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
            if (AstVarScope* const vscp = VN_AS(refp->varp()->user3p(), VarScope)) {
                refp->varp(vscp->varp());
                refp->varScopep(vscp);
            }
        }
    });

    if (ofuncp->isCoroutine() && containsAwait) {  // Wrap call with co_await
        subFuncp->rtnType("VlCoroutine");
        ofuncp->addStmtsp(new AstCAwait{flp, callp});
    } else {
        ofuncp->addStmtsp(callp->makeStmt());
    }
}

// Compute, for each top level statement of 'ofuncp', whether a new sub-function may begin there.
// Sub-functions are emitted as separate C++ functions, so they cannot see each other's automatic
// storage. A function-local AstVar declared among the top level statements must therefore end up
// in the same sub-function as every reference to it, otherwise the emitted C++ refers to an
// undeclared identifier (and the AstVar can be deleted from under the still-live references).
static std::vector<bool> splitCheckBreakable(const AstCFunc* ofuncp) {
    // Gather the top level statements, and where each locally declared variable is declared
    std::vector<const AstNode*> stmtps;
    std::unordered_map<const AstVar*, size_t> declIdx;  // Local var -> index it is declared at
    for (const AstNode* const nodep : ofuncp->stmtspList()) {
        if (const AstVar* const varp = VN_CAST(nodep, Var)) declIdx.emplace(varp, stmtps.size());
        stmtps.push_back(nodep);
    }

    // Find the last statement referencing each locally declared variable
    std::vector<size_t> lastUse(stmtps.size());
    for (size_t i = 0; i < stmtps.size(); ++i) {
        lastUse[i] = i;  // A declaration is live at least where it is declared
        stmtps[i]->foreach([&](const AstNodeVarRef* refp) {
            const auto it = declIdx.find(refp->varp());  // 'end()' if not one of our locals
            if (it != declIdx.end()) lastUse[it->second] = std::max(lastUse[it->second], i);
        });
    }

    // A break before statement 'i' is allowed only if no local declared before 'i' is still live
    std::vector<bool> breakable(stmtps.size(), true);
    size_t liveEnd = 0;  // Last index any so far declared local is referenced at
    for (size_t i = 0; i < stmtps.size(); ++i) {
        breakable[i] = liveEnd < i;
        if (VN_IS(stmtps[i], Var)) liveEnd = std::max(liveEnd, lastUse[i]);
    }
    return breakable;
}

// Split large function according to --output-split-cfuncs
void splitCheck(AstCFunc* const ofuncp) {
    if (!ofuncp) return;
    UASSERT_OBJ(!ofuncp->varsp(), ofuncp, "Can't split function with local variables");
    if (!v3Global.opt.outputSplitCFuncs() || !ofuncp->stmtsp()) return;
    if (ofuncp->nodeCount() < v3Global.opt.outputSplitCFuncs()) return;

    // Statement boundaries that would separate a local declaration from a reference to it
    const std::vector<bool> breakable = splitCheckBreakable(ofuncp);

    // Need to find the AstVarScopes for the function arguments. They should be in the same Scope.
    std::unordered_map<const AstVar*, AstVarScope*> argVscps;
    for (AstVar* const argp : ofuncp->argspList()) {
        UASSERT_OBJ(argVscps.size() < 2, argp, "There should be at most 2 arguments, or O(n^2)");
        bool found = false;
        for (AstVarScope* const vscp : ofuncp->scopep()->varspList()) {
            if (vscp->varp() != argp) continue;
            argVscps[argp] = vscp;
            found = true;
            break;
        }
        UASSERT_OBJ(found, argp, "Can't find VarScope for function argument");
    }

    // AstVar::user3p(): AstVarScope for function argument in clone
    const VNUser3InUse user3InUse;

    size_t size = 0;
    AstCFunc* subFuncp = nullptr;

    // Move statements one by one to the new sub-functions
    AstNodeStmt* stmtsp = ofuncp->stmtsp()->unlinkFrBackWithNext();
    for (size_t index = 0; AstNodeStmt* const itemp = stmtsp; ++index) {
        stmtsp = VN_AS(stmtsp->nextp(), NodeStmt);
        if (stmtsp) stmtsp->unlinkFrBackWithNext();
        const size_t itemSize = static_cast<size_t>(itemp->nodeCount());
        size += itemSize;

        if (size > static_cast<size_t>(v3Global.opt.outputSplitCFuncs()) && breakable[index]) {
            if (subFuncp) splitCheckFinishSubFunc(ofuncp, subFuncp, argVscps);
            subFuncp = nullptr;
            size = itemSize;
        }

        if (!subFuncp) subFuncp = splitCheckCreateNewSubFunc(ofuncp);
        subFuncp->addStmtsp(itemp);
    }
    if (subFuncp) splitCheckFinishSubFunc(ofuncp, subFuncp, argVscps);
}

std::unordered_set<const AstVarScope*> computeImplicitSensitivities(AstNodeProcedure* procp) {
    std::unordered_set<const AstVarScope*> implicitSensitivities;
    const AstAlways* const alwaysp = VN_CAST(procp, Always);
    if (alwaysp
        && (alwaysp->keyword() == VAlwaysKwd::ALWAYS_COMB
            || alwaysp->keyword() == VAlwaysKwd::ALWAYS_LATCH)) {
        // The longest static prefixes read, except those written earlier in the block. IEEE
        // 1800-2023 9.2.2.2.1 also excludes those written later, but that read might be a
        // substitute an optimization made for the read of another variable, a sensitivity.
        const V3StaticPrefix prefixes{procp};
        for (const auto& pair : prefixes.varRefs()) {
            AstVarScope* const vscp = pair.first;
            const V3StaticPrefix::Refs& refs = pair.second;
            if (vscp->varp()->ignoreSchedWrite()) {
                // Writes of these do not count, so any read is a sensitivity
                if (refs.m_mayRd.empty() && refs.m_mayRw.empty()) continue;
            } else {
                // The read of a read-write reference is covered by its own write
                if (refs.m_mayRdFirst.empty()) continue;
            }
            implicitSensitivities.emplace(vscp);
        }
    } else {
        // The variables live on entry, as the process might read them before assigning them
        const std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(procp->stmtsp());
        for (const auto& pair : V3Cfg::liveVarScopes(*cfgp)) {
            implicitSensitivities.emplace(pair.first);
        }
    }
    // Reads through forced values the process computes itself do not trigger it either
    VarScopeSet forceReadEdgeIgnores;
    collectForceReadEdgeIgnores(procp, forceReadEdgeIgnores);
    for (const AstVarScope* const vscp : forceReadEdgeIgnores) implicitSensitivities.erase(vscp);
    return implicitSensitivities;
}

namespace {
using VarGrains = std::unordered_map<AstVarScope*, VIntervalSet<uint64_t>>;
using FuncGrainsMap = std::unordered_map<const AstCFunc*, VarGrains>;

bool addGrains(VarGrains& dst, const VarGrains& src) {
    bool changed = false;
    for (const auto& pair : src) {
        if (pair.second.empty()) continue;
        VIntervalSet<uint64_t>& cur = dst[pair.first];
        const VIntervalSet<uint64_t> prev = cur;
        cur.add(pair.second);
        if (!(cur == prev)) changed = true;
    }
    return changed;
}

void subtractGrains(VarGrains& dst, const VarGrains& src) {
    for (const auto& pair : src) {
        const auto it = dst.find(pair.first);
        if (it == dst.end()) continue;
        it->second = it->second.minus(pair.second);
        if (it->second.empty()) dst.erase(it);
    }
}

void intersectGrains(VarGrains& dst, const VarGrains& src) {
    for (auto it = dst.begin(); it != dst.end();) {
        const auto sit = src.find(it->first);
        if (sit == src.end()) {
            it = dst.erase(it);
            continue;
        }
        const VIntervalSet<uint64_t> missing = it->second.minus(sit->second);
        if (!missing.empty()) it->second = it->second.minus(missing);
        if (it->second.empty()) {
            it = dst.erase(it);
        } else {
            ++it;
        }
    }
}

void addDefWrFromNode(VarGrains& dst, AstNode* nodep) {
    const V3StaticPrefix prefixes{nodep};
    for (const auto& pair : prefixes.varRefs()) {
        if (pair.second.m_defWr.empty()) continue;
        if (pair.first->varp()->isFuncLocal()) continue;
        if (pair.first->varp()->ignoreSchedWrite()) continue;
        dst[pair.first].add(pair.second.m_defWr);
    }
}

void addStmtDefWr(VarGrains& dst, AstNodeStmt* stmtp, const FuncGrainsMap& mustKill) {
    if (const AstAssign* const ap = VN_CAST(stmtp, Assign)) {
        addDefWrFromNode(dst, ap->lhsp());
    } else if (const AstAssignW* const awp = VN_CAST(stmtp, AssignW)) {
        addDefWrFromNode(dst, awp->lhsp());
    } else if (const AstSFormat* const sp = VN_CAST(stmtp, SFormat)) {
        addDefWrFromNode(dst, sp->lhsp());
    } else if (VN_IS(stmtp, StmtExpr) || VN_IS(stmtp, CAwait)) {
        AstNodeExpr* const exprp = VN_IS(stmtp, StmtExpr) ? VN_AS(stmtp, StmtExpr)->exprp()
                                                          : VN_AS(stmtp, CAwait)->exprp();
        if (const AstNodeCCall* const callp = VN_CAST(exprp, NodeCCall)) {
            const auto kit = mustKill.find(callp->funcp());
            if (kit != mustKill.end()) addGrains(dst, kit->second);
            for (AstNodeExpr* const argp : callp->argspList()) {
                if (VN_IS(argp, VarRef)) addDefWrFromNode(dst, argp);
            }
        }
    }
}

void collectReadGrains(AstNode* nodep, VarGrains& dst, const FuncGrainsMap& liveIn) {
    if (!nodep) return;
    const V3StaticPrefix prefixes{nodep};
    for (const auto& pair : prefixes.varRefs()) {
        AstVarScope* const vscp = pair.first;
        if (vscp->varp()->isFuncLocal()) continue;
        if (!pair.second.m_mayRd.empty()) dst[vscp].add(pair.second.m_mayRd);
        if (!pair.second.m_mayRw.empty()) dst[vscp].add(pair.second.m_mayRw);
    }
    nodep->foreach([&](const AstNodeCCall* callp) {
        const auto lit = liveIn.find(callp->funcp());
        if (lit != liveIn.end()) addGrains(dst, lit->second);
    });
}

void collectStmtReads(AstNodeStmt* stmtp, VarGrains& dst, const FuncGrainsMap& liveIn) {
    if (const AstIf* const ifp = VN_CAST(stmtp, If)) {
        collectReadGrains(ifp->condp(), dst, liveIn);
    } else if (const AstLoopTest* const ltp = VN_CAST(stmtp, LoopTest)) {
        collectReadGrains(ltp->condp(), dst, liveIn);
    } else if (const AstDelay* const dp = VN_CAST(stmtp, Delay)) {
        collectReadGrains(dp->lhsp(), dst, liveIn);
        collectReadGrains(dp->rhsp(), dst, liveIn);
        collectReadGrains(dp->throughoutp(), dst, liveIn);
    } else if (const AstEventControl* const ecp = VN_CAST(stmtp, EventControl)) {
        collectReadGrains(ecp->sentreep(), dst, liveIn);
        collectReadGrains(ecp->countp(), dst, liveIn);
    } else if (const AstWait* const wp = VN_CAST(stmtp, Wait)) {
        collectReadGrains(wp->condp(), dst, liveIn);
    } else {
        collectReadGrains(stmtp, dst, liveIn);
    }
}

VarGrains computeCfgLiveIn(const CfgGraph& cfg, const FuncGrainsMap& mustKill,
                           const FuncGrainsMap& liveIn) {
    CfgBlockMap<VarGrains> liveInBB = cfg.makeBlockMap<VarGrains>();
    bool cfgChanged = true;
    while (cfgChanged) {
        cfgChanged = false;
        for (const V3GraphVertex& vtx : vlstd::reverse_view(cfg.vertices())) {
            const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
            VarGrains live;
            bb.forEachSuccessor(
                [&](const CfgBlock& succ) { addGrains(live, liveInBB[succ]); });
            const auto& stmtps = bb.stmtps();
            for (auto it = stmtps.rbegin(); it != stmtps.rend(); ++it) {
                AstNodeStmt* const stmtp = *it;
                VarGrains killed;
                addStmtDefWr(killed, stmtp, mustKill);
                subtractGrains(live, killed);
                collectStmtReads(stmtp, live, liveIn);
            }
            if (addGrains(liveInBB[bb], live)) cfgChanged = true;
        }
    }
    return liveInBB[cfg.enter()];
}

struct FuncSummary final {
    RecursiveCallInfo m_info;  // Non-local references, callees, and DPI context flag
    VarGrains m_mustKill;  // Non-local bit grains written on every terminating path
    VarGrains m_liveIn;  // Non-local bit grains that may be read before being written
    bool m_hasLiveness = false;  // True if m_mustKill and m_liveIn were computed
};

void computeRecursiveSummary(AstCFunc* rootp, bool needLiveness, FuncSummary& summary) {
    // Collect reachable non-DPI callees starting from rootp.
    std::vector<const AstCFunc*> funcs;
    std::unordered_set<const AstCFunc*> funcSet;
    std::vector<AstCFunc*> worklist{rootp};
    funcSet.emplace(rootp);
    while (!worklist.empty()) {
        AstCFunc* const funcp = worklist.back();
        worklist.pop_back();
        funcs.push_back(funcp);
        funcp->foreach([&](AstVarRef* refp) {
            if (!refp->varp()->isFuncLocal()) summary.m_info.m_refs.push_back(refp);
        });
        funcp->foreach([&](const AstNodeCCall* callp) {
            AstCFunc* const calleep = callp->funcp();
            if (calleep->dpiImportWrapper()) {
                if (calleep->dpiContext()) summary.m_info.m_callsDpiContext = true;
                return;
            }
            if (funcSet.emplace(calleep).second) worklist.push_back(calleep);
        });
    }
    summary.m_info.m_funcs = funcs;
    if (!needLiveness) return;
    summary.m_hasLiveness = true;

    // Build CFG once per reachable function and gather all definitely written non-local grains.
    std::unordered_map<const AstCFunc*, std::unique_ptr<CfgGraph>> cfgMap;
    VarGrains allWritten;
    for (const AstCFunc* const funcp : funcs) {
        if (!funcp->stmtsp()) continue;
        std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(funcp->stmtsp());
        for (const V3GraphVertex& vtx : cfgp->vertices()) {
            const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
            for (AstNodeStmt* const stmtp : bb.stmtps()) {
                addStmtDefWr(allWritten, stmtp, {});
            }
        }
        cfgMap.emplace(funcp, std::move(cfgp));
    }

    // Greatest fixed point for must-write (mustKill): variables definitely assigned on every
    // terminating path through a function, including across recursive calls.
    FuncGrainsMap mustKill;
    for (const AstCFunc* const funcp : funcs) mustKill.emplace(funcp, allWritten);
    bool killChanged = true;
    while (killChanged) {
        killChanged = false;
        for (const AstCFunc* const funcp : funcs) {
            const auto cit = cfgMap.find(funcp);
            if (cit == cfgMap.end()) {
                if (!mustKill[funcp].empty()) {
                    mustKill[funcp].clear();
                    killChanged = true;
                }
                continue;
            }
            const CfgGraph& cfg = *cit->second;
            CfgBlockMap<VarGrains> outKill = cfg.makeBlockMap<VarGrains>();
            std::unordered_set<const CfgBlock*> visited;
            bool cfgChanged = true;
            while (cfgChanged) {
                cfgChanged = false;
                for (const V3GraphVertex& vtx : cfg.vertices()) {
                    const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
                    VarGrains cur;
                    bool hasPred = false;
                    if (&bb == &cfg.enter()) {
                        hasPred = true;
                    } else {
                        bb.forEachPredecessor([&](const CfgBlock& pred) {
                            if (!visited.count(&pred)) return;
                            if (!hasPred) {
                                cur = outKill[pred];
                                hasPred = true;
                            } else {
                                intersectGrains(cur, outKill[pred]);
                            }
                        });
                    }
                    if (!hasPred) continue;
                    for (AstNodeStmt* const stmtp : bb.stmtps()) {
                        addStmtDefWr(cur, stmtp, mustKill);
                    }
                    if (!visited.count(&bb) || !(cur == outKill[bb])) {
                        visited.emplace(&bb);
                        outKill[bb] = std::move(cur);
                        cfgChanged = true;
                    }
                }
            }
            const VarGrains newKill
                = visited.count(&cfg.exit()) ? outKill[cfg.exit()] : VarGrains{};
            if (!(newKill == mustKill[funcp])) {
                mustKill[funcp] = newKill;
                killChanged = true;
            }
        }
    }

    // Least fixed point for live-in: variables that might be read before a definite write.
    FuncGrainsMap liveIn;
    for (const AstCFunc* const funcp : funcs) liveIn.emplace(funcp, VarGrains{});
    bool liveChanged = true;
    while (liveChanged) {
        liveChanged = false;
        for (const AstCFunc* const funcp : funcs) {
            const auto cit = cfgMap.find(funcp);
            if (cit == cfgMap.end()) continue;
            if (addGrains(liveIn[funcp], computeCfgLiveIn(*cit->second, mustKill, liveIn))) {
                liveChanged = true;
            }
        }
    }

    summary.m_mustKill = std::move(mustKill[rootp]);
    summary.m_liveIn = std::move(liveIn[rootp]);
}
}  // namespace

struct RecursiveCallCache::Impl final {
    std::unordered_map<const AstCFunc*, FuncSummary> m_summaries;
};

RecursiveCallCache::RecursiveCallCache()
    : m_implp{std::make_unique<Impl>()} {}
RecursiveCallCache::~RecursiveCallCache() = default;

bool RecursiveCallCache::collect(const AstNodeProcedure* procp, bool computeSen,
                                 RecursiveCallInfo& out,
                                 std::unordered_set<const AstVarScope*>& senOut) {
    std::unordered_set<AstVarRef*> seenRefs;
    std::unordered_set<const AstCFunc*> seenFuncs;
    std::unordered_set<const AstCFunc*> seenRoots;
    FuncGrainsMap rootMustKill;
    FuncGrainsMap rootLiveIn;
    procp->foreach([&](const AstNodeCCall* callp) {
        AstCFunc* const funcp = callp->funcp();
        if (!funcp->recursive() || funcp->dpiImportWrapper()) return;
        if (!seenRoots.emplace(funcp).second) return;
        auto it = m_implp->m_summaries.find(funcp);
        if (it == m_implp->m_summaries.end()) {
            FuncSummary summary;
            computeRecursiveSummary(funcp, computeSen, summary);
            it = m_implp->m_summaries.emplace(funcp, std::move(summary)).first;
        } else if (computeSen && !it->second.m_hasLiveness) {
            FuncSummary summary;
            computeRecursiveSummary(funcp, true, summary);
            it->second = std::move(summary);
        }
        const FuncSummary& summary = it->second;
        for (AstVarRef* const refp : summary.m_info.m_refs) {
            if (seenRefs.emplace(refp).second) out.m_refs.push_back(refp);
        }
        for (const AstCFunc* const f : summary.m_info.m_funcs) {
            if (seenFuncs.emplace(f).second) out.m_funcs.push_back(f);
        }
        if (summary.m_info.m_callsDpiContext) out.m_callsDpiContext = true;
        if (computeSen) {
            rootMustKill.emplace(funcp, summary.m_mustKill);
            rootLiveIn.emplace(funcp, summary.m_liveIn);
        }
    });
    if (!computeSen || seenRoots.empty()) return false;

    const std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(procp->stmtsp());
    for (const auto& pair : computeCfgLiveIn(*cfgp, rootMustKill, rootLiveIn)) {
        senOut.emplace(pair.first);
    }
    VarScopeSet forceReadEdgeIgnores;
    collectForceReadEdgeIgnores(procp, forceReadEdgeIgnores, &out.m_refs, &out.m_funcs);
    for (const AstVarScope* const vscp : forceReadEdgeIgnores) senOut.erase(vscp);
    return true;
}

}  // namespace util

}  // namespace V3Sched
