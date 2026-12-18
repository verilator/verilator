// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Prepare AST for timing features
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
// TimingSuspendableVisitor does not perform any AST transformations.
// Instead it propagates two types of flags:
// - flag "suspendable": (for detecting what will need to become a coroutine)
//     The visitor locates all C++ functions and processes that contain timing controls,
//     and marks them as suspendable. If a process calls a suspendable function,
//     then it is also marked as suspendable. If a function calls or overrides
//     a suspendable function, it is also marked as suspendable.
//     TimingSuspendableVisitor creates a dependency graph to propagate this property.
// - flag "needs process": (for detecting what needs a VlProcess argument in signature)
//   The visitor distinguishes 4 types of nodes:
//     - T_ALLOCS_PROC: nodes that can allocate VlProcess (forks, always, initial etc.),
//     - T_FORCES_PROC: nodes that make it necessary for the previous type to allocate VlProcess
//       (like process::self which then wraps it, allowing use inside Verilog).
//     - T_NEEDS_PROC: nodes that should obtain VlProcess if it will be allocated
//       (all of the previous type + timing controls, so they could update process state),
//     - T_HAS_PROC: nodes that are going to be emitted with a VlProcess argument.
//   T_FORCES_PROC and T_NEEDS_PROC are propagated upwards up to the nodes of type T_ALLOCS_PROC,
//   this is to detect which processes have to allocate VlProcess. Then nodes of these processes
//   get marked as T_HAS_PROC and the flag is propagated downwards through nodes
//   type T_NEEDS_PROC. Using only nodes type T_NEEDS_PROC assures the flags are only propagated
//   through paths leading to nodes that actually use VlProcess.
//
// TimingControlVisitor is the one that actually performs transformations:
// - keep combinational coroutines scheduler-activated and guard them against reentry
// - for each intra-assignment timing control:
//     - if it's a continuous assignment, transform it into an always
//     - introduce an intermediate variable
//     - write the original RHS to the intermediate variable before the timing control
//     - write the intermediate variable to the original LHS after the timing control
// - for each '->>' event trigger with a timing control:
//     - put the control and the trigger in a fork..join_none, as for an NBA
// - for each delay:
//     - scale it according to the module's timescale
//     - replace it with a CAwait statement waiting on the global delay scheduler (with the
//       specified delay value)
//       - if there is no global delay scheduler (see verilated_timing.{h,cpp}), create it
// - for each event control:
//     - if there is no corresponding trigger scheduler (see verilated_timing.{h,cpp}), create it
//     - replace with a CAwait statement waiting on the corresponding trigger scheduler
// - for each initial in a program (always suspendable):
//     - start it with a CAwait moving it to the Reactive region of the delay scheduler
// - for each wait(cond) statement:
//     - replace it with a loop like: while (!cond) @(<vars from cond>)
// - for each fork:
//     - if it's not a fork..join_none:
//         - create a join sync variable
//         - create statements that sync the main process with its children
//
// See the internals documentation docs/internals.rst for more details.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Timing.h"

#include "V3Const.h"
#include "V3EmitV.h"
#include "V3File.h"
#include "V3Global.h"
#include "V3Graph.h"
#include "V3LinkLValue.h"
#include "V3MemberMap.h"
#include "V3SenExprBuilder.h"
#include "V3SenTree.h"
#include "V3SharedTmps.h"
#include "V3Stats.h"
#include "V3UniqueNames.h"

#include <limits>
#include <queue>

VL_DEFINE_DEBUG_FUNCTIONS;

// ######################################################################

enum NodeFlag : uint16_t {
    T_SUSPENDEE = 1 << 0,  // Suspendable (due to dependence on another suspendable)
    T_SUSPENDER = 1 << 1,  // Suspendable due to a timing control (own or in a callee)
    T_ALLOCS_PROC = 1 << 2,  // Can allocate VlProcess
    T_FORCES_PROC = 1 << 3,  // Forces VlProcess allocation
    T_NEEDS_PROC = 1 << 4,  // Needs access to VlProcess if it's allocated
    T_HAS_PROC = 1 << 5,  // Has VlProcess argument in the signature
    T_NBA_UPDATE = 1 << 6,  // Fork branch of a pending NBA update, which is not a subprocess
    T_DPI_CALL = 1 << 7,  // Calls a context DPI imported task, directly or indirectly
    T_FLUSHES_ASSERTS = 1 << 8,  // Can reach a deferred assertion flush point (own or callee)
    T_OBS_FLUSH_CALLER = 1 << 9,  // Registers a deferred assert flush, or reachable callee
};

enum ForkType : uint8_t {
    F_NONE = 0,  // Not under a fork
    F_MIGHT_SUSPEND = 1 << 0,  // Fork might suspend the execution of current process
    F_MIGHT_NEED_PROC = 1 << 1,  // Fork might need a process (any fork really)
};

enum PropagationType : uint8_t {
    P_CALL = 1,  // Propagation through call to a function/task/method
    P_FORK = 2,  // Propagation due to fork's behavior
    P_SIGNATURE = 3,  // Propagation required to maintain C++ function's signature requirements
};

// Add timing flag to a node
static void addFlags(AstNode* const nodep, uint16_t flags) { nodep->user2Or(flags); }
// Check if a node has ALL of the expected flags set
static bool hasFlags(AstNode* const nodep, uint16_t flags) { return !(~nodep->user2() & flags); }
// Check if module/class belongs to SystemVerilog std:: package (V3Class lifts std classes
// out of stdPackagep() under the reserved "std__03A__03A" prefix before V3Timing)
static bool isInStdPackage(const AstNodeModule* const nodep) {
    const AstPackage* const stdPkgp = v3Global.rootp()->stdPackagep();
    return stdPkgp
           && (nodep == stdPkgp || VString::startsWith(nodep->name(), "std__03A__03A"));
}

// ######################################################################
//  Detect nodes affected by timing and/or requiring a process

class TimingSuspendableVisitor final : public VNVisitor {
    // TYPES
    // Vertex of a dependency graph of suspendable nodes, e.g. if a node (process or task) is
    // suspendable, all its dependents should also be suspendable
    class DepVtx VL_NOT_FINAL : public V3GraphVertex {
        VL_RTTI_IMPL(DepVtx, V3GraphVertex)
        AstClass* const m_classp;  // Class associated with a method
        AstNode* const m_nodep;  // AST node represented by this graph vertex

        // ACCESSORS
        string name() const override {
            if (m_classp) {
                if (VN_IS(nodep(), CFunc)) {
                    return cvtToHex(nodep()) + ' ' + classp()->name() + "::" + nodep()->name();
                }
            }
            return cvtToHex(nodep()) + ' ' + nodep()->prettyTypeNameQ();
        }
        FileLine* fileline() const override { return nodep()->fileline(); }

    public:
        // CONSTRUCTORS
        DepVtx(V3Graph* graphp, AstNode* nodep, AstClass* classp)
            : V3GraphVertex{graphp}
            , m_classp{classp}
            , m_nodep{nodep} {}
        ~DepVtx() override = default;

        // ACCESSORS
        virtual AstNode* nodep() const VL_MT_STABLE { return m_nodep; }
        virtual AstNode* classp() const VL_MT_STABLE { return m_classp; }
    };

    class SuspendDepVtx final : public DepVtx {
        VL_RTTI_IMPL(SuspendDepVtx, DepVtx)
        string dotColor() const override {
            if (hasFlags(nodep(), T_SUSPENDER)) return "red";
            if (hasFlags(nodep(), T_SUSPENDEE)) return "blue";
            return "black";
        }

    public:
        SuspendDepVtx(V3Graph* graphp, AstNode* nodep, AstClass* classp)
            : DepVtx{graphp, nodep, classp} {}
        ~SuspendDepVtx() override = default;
    };

    class NeedsProcDepVtx final : public DepVtx {
        VL_RTTI_IMPL(NeedsProcDepVtx, DepVtx)
        string dotColor() const override {
            if (hasFlags(nodep(), T_HAS_PROC)) return "blue";
            if (hasFlags(nodep(), T_NEEDS_PROC)) return "green";
            if (hasFlags(nodep(), T_FORCES_PROC)) return "red";
            return "black";
        }

    public:
        NeedsProcDepVtx(V3Graph* graphp, AstNode* nodep, AstClass* classp)
            : DepVtx{graphp, nodep, classp} {}
        ~NeedsProcDepVtx() override = default;
    };

    // NODE STATE
    //  AstClass::user1() -> bool.  Class member cache has been refreshed.
    //  Ast{NodeProcedure,CFunc,ForkItem}::user2()  -> uint64_t.  Set to >= T_SUSP if
    //                                                            process/task suspendable
    //                                                            and to T_PROC if it
    //                                                            needs process metadata.
    //  Ast{NodeProcedure,CFunc,ForkItem}::user3()  -> DependencyVertex*.  Vertex in m_suspGraph
    //  Ast{NodeProcedure,CFunc,ForkItem}::user4()  -> DependencyVertex*.  Vertex in m_procGraph
    const VNUser3InUse m_user3InUse;
    const VNUser4InUse m_user4InUse;

    // STATE
    VMemberMap m_memberMap;  // Member names cached for fast lookup
    AstClass* m_classp = nullptr;  // Current class
    AstNode* m_procp = nullptr;  // NodeProcedure/CFunc/ForkItem we're under
    uint8_t m_underFork = F_NONE;  // F_NONE or flags of a fork we are under
    V3Graph m_suspGraph;  // Dependency graph where a node is a dependency of another if it being
                          // suspendable makes the other node suspendable
    V3Graph m_procGraph;  // Dependency graph where a node is a dependency of another if it being
                          // suspendable makes the other node suspendable
    std::vector<AstCFunc*> m_dpiImportTaskCallers;  // Process/functions containing DPI task calls
    std::vector<AstCFunc*> m_dpiExports;  // Contains DPI exports
    std::vector<AstNode*> m_obsFlushProcs;  // Processes with on-resume deferred flushes
    bool m_inStdPackage = false;  // Inside SystemVerilog std package or its classes
    bool m_inNonBlockingTiming = false;  // Inside intra-assign timing of NBA or '->>'
    unsigned m_suspendableExports = 0;  // Suspendable DPI exports counted for statistics

    // METHODS
    // Get or create the dependency vertex for the given node
    DepVtx* getSuspendDepVtx(AstNode* const nodep) {
        AstClass* classp = nullptr;
        if (AstCFunc* funcp = VN_CAST(nodep, CFunc)) {
            if (funcp->scopep() && funcp->scopep()->modp()) {
                classp = VN_CAST(funcp->scopep()->modp(), Class);
            }
        }
        if (!nodep->user3p()) nodep->user3p(new SuspendDepVtx{&m_suspGraph, nodep, classp});
        return nodep->user3u().to<SuspendDepVtx*>();
    }
    DepVtx* getNeedsProcDepVtx(AstNode* const nodep) {
        AstClass* classp = nullptr;
        if (AstCFunc* funcp = VN_CAST(nodep, CFunc)) {
            if (funcp->scopep() && funcp->scopep()->modp()) {
                classp = VN_CAST(funcp->scopep()->modp(), Class);
            }
        }
        if (!nodep->user4p()) nodep->user4p(new NeedsProcDepVtx{&m_procGraph, nodep, classp});
        return nodep->user4u().to<NeedsProcDepVtx*>();
    }
    // Pass timing flag between nodes
    bool passFlag(const AstNode* fromp, AstNode* top, NodeFlag flag) {
        if ((fromp->user2() & flag) && !(top->user2() & flag)) {
            addFlags(top, flag);
            return true;
        }
        return false;
    }
    // Propagate flag to all nodes that depend on the given one
    void propagateFlags(DepVtx* const vxp, NodeFlag flag) {
        auto* const parentp = vxp->nodep();
        for (V3GraphEdge& edge : vxp->outEdges()) {
            auto* const depVxp = static_cast<DepVtx*>(edge.top());
            AstNode* const depp = depVxp->nodep();
            if (passFlag(parentp, depp, flag)) propagateFlags(depVxp, flag);
        }
    }
    template <typename T_Predicate>
    void propagateFlagsIf(DepVtx* const vxp, NodeFlag flag, T_Predicate p) {
        auto* const parentp = vxp->nodep();
        for (V3GraphEdge& edge : vxp->outEdges()) {
            auto* const depVxp = static_cast<DepVtx*>(edge.top());
            AstNode* const depp = depVxp->nodep();
            if (p(&edge) && passFlag(parentp, depp, flag)) propagateFlagsIf(depVxp, flag, p);
        }
    }
    template <typename T_Predicate>
    void propagateFlagsReversedIf(DepVtx* const vxp, NodeFlag flag, T_Predicate p) {
        auto* const parentp = vxp->nodep();
        for (V3GraphEdge& edge : vxp->inEdges()) {
            auto* const depVxp = static_cast<DepVtx*>(edge.fromp());
            AstNode* const depp = depVxp->nodep();
            if (p(&edge) && passFlag(parentp, depp, flag))
                propagateFlagsReversedIf(depVxp, flag, p);
        }
    }

    // VISITORS
    void visit(AstNodeModule* nodep) override {
        UASSERT_OBJ(!m_classp, nodep, "Module or class under class");
        VL_RESTORER(m_classp);
        VL_RESTORER(m_inStdPackage);
        m_classp = VN_CAST(nodep, Class);
        if (isInStdPackage(nodep)) m_inStdPackage = true;
        iterateChildren(nodep);
    }
    void visit(AstNodeProcedure* nodep) override {
        VL_RESTORER(m_procp);
        m_procp = nodep;
        getNeedsProcDepVtx(nodep);
        addFlags(nodep, T_ALLOCS_PROC);
        if (VN_IS(nodep, Always)) {
            UINFO(9, "Always does " << (nodep->needsVlProcess() ? "" : "NOT ") << "need process");
        }
        iterateChildren(nodep);
    }
    void visit(AstInitial* nodep) override {
        visit(static_cast<AstNodeProcedure*>(nodep));
        // Suspends to start in the Reactive region, see TimingControlVisitor
        if (nodep->inReactive()) {
            v3Global.setUsesTiming();
            addFlags(nodep, T_SUSPENDEE | T_SUSPENDER);
        }
    }
    void visit(AstDisableFork* nodep) override {
        visit(static_cast<AstNode*>(nodep));
        addFlags(m_procp, T_FORCES_PROC | T_NEEDS_PROC);
    }
    void visit(AstWaitFork* nodep) override {
        visit(static_cast<AstNode*>(nodep));
        addFlags(m_procp, T_FORCES_PROC | T_NEEDS_PROC);
        if (!m_inStdPackage) addFlags(m_procp, T_FLUSHES_ASSERTS);
    }
    void visit(AstWait* nodep) override {
        UINFO(9, "suspendable-visit " << nodep);
        AstNodeExpr* const condp = V3Const::constifyEdit(nodep->condp());
        if (AstConst* const constp = VN_CAST(condp, Const)) {
            if (!nodep->fileline()->warnIsOff(V3ErrorCode::WAITCONST)) {
                condp->v3warn(WAITCONST, "Wait statement condition is constant");
            }
            if (!constp->isZero()) {
                // Remove AstWait before we track process as T_SUSPENDER
                if (AstNode* const stmtsp = nodep->stmtsp()) {
                    stmtsp->unlinkFrBackWithNext();
                    nodep->replaceWith(stmtsp);
                } else {
                    nodep->unlinkFrBack();
                }
                VL_DO_DANGLING(pushDeletep(nodep), nodep);
                return;
            }
        } else if (m_procp && !m_inStdPackage && !m_inNonBlockingTiming) {
            addFlags(m_procp, T_FLUSHES_ASSERTS);
        }
        v3Global.setUsesTiming();
        if (m_procp) addFlags(m_procp, T_SUSPENDEE | T_SUSPENDER | T_NEEDS_PROC);
        iterateChildren(nodep);
    }
    void visit(AstEventControl* nodep) override {
        if (m_procp && !nodep->isCycleDelay() && !m_inStdPackage && !m_inNonBlockingTiming) {
            addFlags(m_procp, T_FLUSHES_ASSERTS);
        }
        visit(static_cast<AstNode*>(nodep));
    }
    void visit(AstAssign* nodep) override {
        if (m_procp && !m_inStdPackage && VN_IS(nodep->timingControlp(), SenTree)) {
            addFlags(m_procp, T_FLUSHES_ASSERTS);
        }
        visit(static_cast<AstNode*>(nodep));
    }
    void visit(AstAssignDly* nodep) override {
        if (nodep->isTimingControl()) {
            v3Global.setUsesTiming();
            if (m_procp) addFlags(m_procp, T_SUSPENDEE | T_SUSPENDER | T_NEEDS_PROC);
        }
        iterateAndNextNull(nodep->lhsp());
        iterateAndNextNull(nodep->rhsp());
        VL_RESTORER(m_inNonBlockingTiming);
        m_inNonBlockingTiming = true;
        iterateAndNextNull(nodep->timingControlp());
    }
    void visit(AstFireEvent* nodep) override {
        if (nodep->isTimingControl()) {
            v3Global.setUsesTiming();
            if (m_procp) addFlags(m_procp, T_SUSPENDEE | T_SUSPENDER | T_NEEDS_PROC);
        }
        iterateAndNextNull(nodep->operandp());
        VL_RESTORER(m_inNonBlockingTiming);
        m_inNonBlockingTiming = true;
        iterateAndNextNull(nodep->timingControlp());
    }
    void visit(AstCFunc* nodep) override {
        VL_RESTORER(m_procp);
        m_procp = nodep;
        iterateChildren(nodep);
        if (nodep->dpiExportImpl()) m_dpiExports.push_back(nodep);
        if (nodep->needsVlProcess()) addFlags(nodep, T_FORCES_PROC | T_NEEDS_PROC);
        if (nodep->isProcessKill())
            addFlags(nodep, T_SUSPENDEE);  // kill() either returns at once or never resumes
        DepVtx* const sVxp = getSuspendDepVtx(nodep);
        DepVtx* const pVxp = getNeedsProcDepVtx(nodep);
        if ((nodep->dpiImportWrapper() && nodep->dpiContext()) || nodep->dpiExportImpl()) {
            // C/C++ code of a context import may call any export; non-context
            // imports cannot call exports (IEEE 1800-2023 35.5.3).
            AstNetlist* const netlistp = v3Global.rootp();
            addFlags(nodep, T_NEEDS_PROC);
            DepVtx* const dpiVxp = getNeedsProcDepVtx(netlistp);
            if (nodep->dpiExportImpl()) {
                new V3GraphEdge{&m_procGraph, pVxp, dpiVxp, P_CALL};
            } else {
                new V3GraphEdge{&m_procGraph, dpiVxp, pVxp, P_CALL};
            }
        }
        if (!m_classp) return;

        // Go over overridden functions

        std::queue<AstClassExtends*> extends;
        if (m_classp->extendsp()) extends.push(m_classp->extendsp());

        while (!extends.empty()) {
            AstClassExtends* ext_listp = extends.front();
            extends.pop();

            for (AstClassExtends* cextp = ext_listp; cextp;
                 cextp = VN_AS(cextp->nextp(), ClassExtends)) {
                // TODO: It is possible that a methods the same name in the base class is not
                // actually overridden by our method. If this causes a problem, traverse to
                // the root of the inheritance hierarchy and check if the original method is
                // virtual or not.
                if (auto* const overriddenp
                    = VN_CAST(m_memberMap.findMember(cextp->classp(), nodep->name()), CFunc)) {
                    // Suspendability and process affects typing, so they propagate both ways
                    DepVtx* const overriddenSVxp = getSuspendDepVtx(overriddenp);
                    DepVtx* const overriddenPVxp = getNeedsProcDepVtx(overriddenp);
                    // A base call can run this method only if the base is virtual
                    if (overriddenp->isVirtual()) {
                        new V3GraphEdge{&m_suspGraph, sVxp, overriddenSVxp, P_SIGNATURE};
                    }
                    new V3GraphEdge{&m_suspGraph, overriddenSVxp, sVxp, P_SIGNATURE};
                    new V3GraphEdge{&m_procGraph, pVxp, overriddenPVxp, P_SIGNATURE};
                    new V3GraphEdge{&m_procGraph, overriddenPVxp, pVxp, P_SIGNATURE};
                } else {
                    AstClassExtends* more_extendsp = cextp->classp()->extendsp();
                    if (more_extendsp) extends.push(more_extendsp);
                }
            }
        }
    }
    void visit(AstNodeCCall* nodep) override {
        AstCFunc* const funcp = nodep->funcp();
        UASSERT_OBJ(funcp, nodep, "AstNodeCCall must have non-null funcp post-link");
        UASSERT_OBJ(m_procp, nodep, "AstNodeCCall must be inside a procedure/CFunc/ForkItem");

        UINFO(9, "V3Timing: Processing CCall to " << funcp->name() << " in dependency graph\n");
        new V3GraphEdge{&m_suspGraph, getSuspendDepVtx(funcp), getSuspendDepVtx(m_procp), P_CALL};

        new V3GraphEdge{&m_procGraph, getNeedsProcDepVtx(funcp), getNeedsProcDepVtx(m_procp),
                        P_CALL};

        iterateChildren(nodep);
    }
    void visit(AstForkItem* nodep) override {
        VL_RESTORER(m_procp);
        VL_RESTORER(m_underFork);

        if (m_underFork & F_MIGHT_SUSPEND) {
            new V3GraphEdge{&m_suspGraph, getSuspendDepVtx(nodep), getSuspendDepVtx(m_procp),
                            P_FORK};
        }

        new V3GraphEdge{&m_procGraph, getNeedsProcDepVtx(nodep), getNeedsProcDepVtx(m_procp),
                        P_CALL};

        addFlags(nodep, T_NEEDS_PROC | T_ALLOCS_PROC);

        m_procp = nodep;
        m_underFork = 0;
        iterateChildren(nodep);
    }
    void visit(AstFork* nodep) override {
        UINFO(9, "suspendable-visit " << nodep);
        VL_RESTORER(m_underFork);

        v3Global.setUsesTiming();  // Even if there are no event controls, we have to set this flag
                                   // so that transformForks() in V3SchedTiming gets called and
                                   // removes all forks
        if (nodep->isTimingControl() && m_procp) {
            addFlags(m_procp, T_SUSPENDEE | T_SUSPENDER);
            m_underFork |= F_MIGHT_SUSPEND;
        }
        m_underFork |= F_MIGHT_NEED_PROC;
        iterateChildren(nodep);
    }
    void visit(AstAssignW* nodep) override {
        if (nodep->timingControlp()) v3Global.setUsesTiming();
        // Containing process will not suspend, don't mark it
    }
    void visit(AstCFuncHard* nodep) override {
        if (!VN_IS(m_procp, CFunc)) return;
        AstCFunc* const cfuncp = VN_AS(m_procp, CFunc);
        if (nodep->function() == VCFunction::CALL_IMPORT_TASK && cfuncp->dpiContext()) {
            m_dpiImportTaskCallers.push_back(cfuncp);
        }
    }
    void visit(AstDeferredAssertFlush* nodep) override {
        if (nodep->registerResumeFlush()) {
            UASSERT_OBJ(m_procp, nodep, "AstDeferredAssertFlush outside procedure");
            m_obsFlushProcs.push_back(m_procp);
        }
        iterateChildren(nodep);
    }
    void visit(AstNode* nodep) override {
        if (nodep->isTimingControl()) {
            v3Global.setUsesTiming();
            if (m_procp) addFlags(m_procp, T_SUSPENDEE | T_SUSPENDER | T_NEEDS_PROC);
        }
        iterateChildren(nodep);
    }

    //--------------------
    void visit(AstVar*) override {}  // Accelerate

public:
    // CONSTRUCTORS
    explicit TimingSuspendableVisitor(AstNetlist* nodep) {
        iterate(nodep);
        // Opaque DPI calls may introduce cycles; flag propagation visits each vertex once.
        for (AstCFunc* const dpiExportp : m_dpiExports) {
            new V3GraphEdge{&m_suspGraph, getSuspendDepVtx(dpiExportp), getSuspendDepVtx(nodep),
                            P_CALL};
        }
        for (AstCFunc* const cfuncp : m_dpiImportTaskCallers) {
            addFlags(cfuncp, T_DPI_CALL);
            new V3GraphEdge{&m_suspGraph, getSuspendDepVtx(nodep), getSuspendDepVtx(cfuncp),
                            P_CALL};
        }

        // Propagate suspendability
        for (V3GraphVertex& vtx : m_suspGraph.vertices()) {
            DepVtx& depVtx = static_cast<DepVtx&>(vtx);
            if (hasFlags(depVtx.nodep(), T_SUSPENDEE)) propagateFlags(&depVtx, T_SUSPENDEE);
            if (hasFlags(depVtx.nodep(), T_DPI_CALL)) propagateFlags(&depVtx, T_DPI_CALL);
            if (hasFlags(depVtx.nodep(), T_SUSPENDER)) propagateFlags(&depVtx, T_SUSPENDER);
            if (hasFlags(depVtx.nodep(), T_FLUSHES_ASSERTS)) {
                propagateFlagsIf(&depVtx, T_FLUSHES_ASSERTS, [](const V3GraphEdge* ep) -> bool {
                    if (ep->weight() == P_FORK) {
                        const AstForkItem* const itemp
                            = VN_CAST(static_cast<const DepVtx*>(ep->fromp())->nodep(), ForkItem);
                        return itemp && itemp->disableWrapper();
                    }
                    return true;
                });
            }
        }

        for (AstCFunc* const dpiExportp : m_dpiExports) {
            if (hasFlags(dpiExportp, T_SUSPENDEE) || hasFlags(dpiExportp, T_SUSPENDER)) {
                ++m_suspendableExports;
                v3Global.setUsesSuspendableExports();
            }
        }

        if (dumpGraphLevel() >= 6) m_suspGraph.dumpDotFilePrefixed("timing_deps");

        for (AstNode* const procp : m_obsFlushProcs) {
            if (hasFlags(procp, T_FLUSHES_ASSERTS)) {
                addFlags(procp, T_FORCES_PROC | T_NEEDS_PROC | T_OBS_FLUSH_CALLER);
            }
        }
        for (V3GraphVertex& vtx : m_suspGraph.vertices()) {
            DepVtx& depVtx = static_cast<DepVtx&>(vtx);
            if (hasFlags(depVtx.nodep(), T_OBS_FLUSH_CALLER)) {
                propagateFlagsReversedIf(
                    &depVtx, T_OBS_FLUSH_CALLER, [](const V3GraphEdge* ep) -> bool {
                        AstNode* const fromp = static_cast<DepVtx*>(ep->fromp())->nodep();
                        return hasFlags(fromp, T_FLUSHES_ASSERTS)
                               && (ep->weight() != P_FORK
                                   || (VN_IS(fromp, ForkItem)
                                       && VN_AS(fromp, ForkItem)->disableWrapper()));
                    });
            }
        }

        // Propagate T_HAS_PROCESS
        for (V3GraphVertex& vtx : m_procGraph.vertices()) {
            DepVtx& depVtx = static_cast<DepVtx&>(vtx);
            // Find processes that'll allocate VlProcess
            if (hasFlags(depVtx.nodep(), T_FORCES_PROC)) {
                propagateFlagsIf(&depVtx, T_FORCES_PROC, [&](const V3GraphEdge* ep) -> bool {
                    return !hasFlags(static_cast<DepVtx*>(ep->fromp())->nodep(), T_ALLOCS_PROC);
                });
            }
            // Mark nodes on paths between processes and statements that use VlProcess
            if (hasFlags(depVtx.nodep(), T_NEEDS_PROC)) {
                propagateFlagsIf(&depVtx, T_NEEDS_PROC, [&](const V3GraphEdge* ep) -> bool {
                    return !hasFlags(static_cast<DepVtx*>(ep->top())->nodep(), T_ALLOCS_PROC);
                });
            }
        }
        for (V3GraphVertex& vtx : m_procGraph.vertices()) {
            DepVtx& depVtx = static_cast<DepVtx&>(vtx);
            // Mark nodes that will be emitted with a VlProcess argument
            const AstCFunc* const cfuncp = VN_CAST(depVtx.nodep(), CFunc);
            // An export entered directly from C receives its process from the dispatcher.
            if (hasFlags(depVtx.nodep(), T_FORCES_PROC)
                && (hasFlags(depVtx.nodep(), T_ALLOCS_PROC)
                    || (cfuncp && cfuncp->dpiExportImpl()))) {
                addFlags(depVtx.nodep(), T_HAS_PROC);
                propagateFlagsReversedIf(&depVtx, T_HAS_PROC, [&](const V3GraphEdge* ep) -> bool {
                    return hasFlags(static_cast<DepVtx*>(ep->fromp())->nodep(), T_NEEDS_PROC);
                });
            }
        }
        if (dumpGraphLevel() >= 6) m_procGraph.dumpDotFilePrefixed("proc_deps");
    }
    ~TimingSuspendableVisitor() override {
        V3Stats::addStat("Timing, suspendable DPI exports", m_suspendableExports);
    }
};

// ######################################################################
//  Transform nodes affected by timing

class TimingControlVisitor final : public VNVisitor {
    // NODE STATE
    //  Ast{Initial,NodeCCall,Fork,NodeAssign}::user1() -> bool.         Set true if the node has
    //                                                                   been processed.
    //  AstAssignW::user1()                             -> bool.         Set true if the assignment
    //                                                                   represents the net delay
    //  AstSenTree::user1()                             -> AstVarScope*. Trigger scheduler assigned
    //                                                                   to this sentree
    //  Ast{NodeProcedure,CFunc,ForkItem}::user2()      -> bool.         Set true if process/task
    //                                                                   is suspendable
    //  Ast{EventControl}::user2()                      -> bool.         Set true if event control
    //                                                                   should immediately be
    //                                                                   committed
    //  AstSenTree::user2()                             -> AstCExpr*.    Debug info passed to the
    //                                                                   timing schedulers
    // const VNUser1InUse m_user1InUse;      (Allocated for use in SuspendableVisitor)
    // const VNUser2InUse m_user2InUse;      (Allocated for use in SuspendableVisitor)

    // STATE
    // Current context
    AstNetlist* const m_netlistp;  // Root node
    AstTopScope* const m_topScopep = m_netlistp->topScopep();  // The AstTopScope
    AstScope* const m_scopeTopp = m_topScopep->scopep();  // Scope at the top
    AstClass* m_classp = nullptr;  // Current class
    AstScope* m_scopep = nullptr;  // Current scope
    bool m_inStdPackage = false;  // Inside SystemVerilog std package or its classes
    AstActive* m_activep = nullptr;  // Current active
    AstNode* m_procp = nullptr;  // NodeProcedure/CFunc/ForkItem we're under
    bool m_hasProcess = false;  // True if current scope has a VlProcess handle available
    int m_forkCnt = 0;  // Number of forks inside a module
    bool m_underProcedure = false;  // True if we are under an always or initial
    bool m_hasStaticZeroDelay = false;  // True if we have a static #0 delay
    std::vector<FileLine*> m_unknownDelayFlps;  // Locations of AstDelay with non-constant value

    // Unique names
    V3UniqueNames m_dlyforkNames{"__Vdlyfork"};  // Names for temp AssignW vars
    V3UniqueNames m_intraHandleNames{"__Vintrahnd"};  // Intra assign delay handle var names
    V3UniqueNames m_intraValueNames{"__Vintraval"};  // Intra assign delay value var names
    V3UniqueNames m_intraIndexNames{"__Vintraidx"};  // Intra assign delay index var names
    V3UniqueNames m_intraLsbNames{"__Vintralsb"};  // Intra assign delay LSB var names
    V3UniqueNames m_trigSchedNames{"__VtrigSched"};  // Trigger scheduler name generator
    V3UniqueNames m_dynTrigNames{"__VdynTrigger"};  // Dynamic trigger name generator
    V3UniqueNames m_eventCountNames{"__VeventCount"};  // Event control count var names
    V3UniqueNames m_obsFlushNames{"__VobsFlush"};  // Deferred assert flush helper names
    // Module level temporary variables, shared by instances
    V3SharedTmps m_assignWTmps{"__VassignWtmp", VVarType::MODULETEMP};  // Delayed AssignW values
    V3SharedTmps m_assignWGens{"__VassignWgen", VVarType::MODULETEMP};  // AssignW generations
    // Combinational active flags
    V3SharedTmps m_combActive{"__VcombActive", VVarType::MODULETEMP};

    // DTypes
    AstBasicDType* m_forkDtp = nullptr;  // Fork variable type
    AstBasicDType* m_trigSchedDtp = nullptr;  // Trigger scheduler type

    // Timing-related globals
    AstVarScope* m_delaySchedp = nullptr;  // Global delay scheduler
    AstVarScope* m_dynamicSchedp = nullptr;  // Global dynamic trigger scheduler
    AstSenTree* m_delaySensesp = nullptr;  // Domain to trigger if a delayed coroutine is resumed
    AstSenTree* m_dynamicSensesp = nullptr;  // Domain to trigger if a dynamic trigger is set

    // Other
    SenTreeFinder m_finder{m_netlistp};  // Sentree finder and uniquifier
    SenExprBuilder* m_senExprBuilderp = nullptr;  // Sens expression builder for current m_scope

    // Stats
    size_t m_statZeroDelays = 0;  // Number of statically known #0 delays
    size_t m_statConstDelays = 0;  // Number of statically known #const (non-zero) delays
    size_t m_statVariableDelays = 0;  // Number of delays with value unknown at compile time
    size_t m_statSuspendableProcs = 0;  // Number of suspendable processes

    // METHODS
    // Replace valuep of a statement with a temporary assigned just before beforep. A pending
    // update (NBA or '->>' with a timing control) keeps its own value.
    void replaceWithIntermediate(AstNodeStmt* nodep, AstNode* beforep, AstNodeExpr* valuep,
                                 const std::string& name, bool pending) {
        FileLine* const flp = nodep->fileline();
        AstVarScope* const newvscp = createTemp(flp, name, valuep->dtypep());
        if (!m_underProcedure || (!pending && VN_IS(m_procp, ForkItem))) {
            // The new vars are locals if we're in a function, or in a forked process that holds
            // the value over the delay, as more than one call or process can be running them.
            // These intra-assignment vars will later be passed to forked processes by value.
            localizeVars(m_procp, {newvscp->varp()});
        } else if (pending) {
            newvscp->forkByValue(true);
        }
        valuep->replaceWith(new AstVarRef{flp, newvscp, VAccess::READ});
        beforep->addHereThisAsNext(
            new AstAssign{flp, new AstVarRef{flp, newvscp, VAccess::WRITE}, valuep});
    }
    // Pending updates evaluate the indices selecting the target now (IEEE 1800-2023 10.4.2), in
    // order, each as a whole, also the selects and function calls in it. So follow the selects of
    // the target up from the variable, not into their indices. As an example, this transforms
    // 'x[a[i]][f(j)] <= #1 y' into 't0 = a[i]; t1 = f(j); x[t0][t1] <= #1 y'.
    // The class or virtual interface handles the target is a member of are evaluated now too.
    // V3Const has split NBAs to concatenations, also streamed, into NBAs to each part.
    void evaluateTargetIndicesNow(AstNodeStmt* nodep, AstNode* beforep, AstNodeExpr* targetp) {
        for (AstNode* exprp = targetp->baseFromp(true); exprp != nodep;
             exprp = exprp->firstAbovep()) {
            if (AstSel* const selp = VN_CAST(exprp, Sel)) {
                // widthp should be const
                if (!VN_IS(selp->lsbp(), Const)) {
                    replaceWithIntermediate(nodep, beforep, selp->lsbp(),
                                            m_intraLsbNames.get(nodep), true);
                }
            } else if (AstNodeSel* const selp = VN_CAST(exprp, NodeSel)) {
                if (!VN_IS(selp->bitp(), Const)) {
                    replaceWithIntermediate(nodep, beforep, selp->bitp(),
                                            m_intraIndexNames.get(nodep), true);
                }
            } else if (const AstMemberRef* const memberp = VN_CAST(exprp, MemberRef)) {
                AstNodeExpr* const handlep = memberp->fromp();
                const AstNodeDType* const dtypep = handlep->dtypep()->skipRefp();
                if (VN_IS(dtypep, ClassRefDType) || VN_IS(dtypep, IfaceRefDType)) {
                    V3LinkLValue::linkLValueSet(handlep, VAccess::READ);
                    replaceWithIntermediate(nodep, beforep, handlep, m_intraHandleNames.get(nodep),
                                            true);
                }
            }
        }
    }
    // The process executing a pending update evaluates its delay (IEEE 1800-2023 4.9.4), not the
    // forked process, if it has side effects, e.g. calling a function that checks its process. A
    // pure one is evaluated as the forked process starts, at once.
    void evaluateImpureDelayNow(AstNodeStmt* nodep, AstNode* beforep, AstNode* timingp) {
        if (AstDelay* const delayp = VN_CAST(timingp, Delay)) {
            if (!delayp->lhsp()->isPure()) {
                replaceWithIntermediate(nodep, beforep, delayp->lhsp(),
                                        m_intraValueNames.get(nodep), true);
            }
        }
    }
    // Transform a statement with an intra timing control into a timing control with the
    // statement under it
    AstNodeStmt* factorOutTimingControl(AstNodeStmt* nodep, AstNode* controlp) const {
        AstNodeStmt* stmtp = nodep;
        if (AstDelay* const delayp = VN_CAST(controlp, Delay)) {
            stmtp->replaceWith(delayp->unlinkFrBack());
            delayp->addStmtsp(stmtp);
            stmtp = delayp;
        } else if (AstSenTree* const sentreep = VN_CAST(controlp, SenTree)) {
            AstEventControl* const eventControlp
                = new AstEventControl{sentreep->fileline(), sentreep->unlinkFrBack(), nullptr};
            stmtp->replaceWith(eventControlp);
            eventControlp->addStmtsp(stmtp);
            stmtp = eventControlp;
        } else if (AstEventControl* const eventControlp = VN_CAST(controlp, EventControl)) {
            // Cycle delay from V3AssertPre
            stmtp->replaceWith(eventControlp->unlinkFrBack());
            eventControlp->addStmtsp(stmtp);
            stmtp = eventControlp;
        }
        return stmtp == nodep ? nullptr : stmtp;
    }
    static bool staticallyNonZeroDelay(const AstNodeExpr* valuep) {
        if (const AstConst* const constp = VN_CAST(valuep, Const)) return !constp->isZero();
        if (const AstCond* const condp = VN_CAST(valuep, Cond)) {
            return staticallyNonZeroDelay(condp->thenp())
                   && staticallyNonZeroDelay(condp->elsep());
        }
        if (const AstMul* const mulp = VN_CAST(valuep, Mul)) {
            const AstConst* const lhsConstp = VN_CAST(mulp->lhsp(), Const);
            const AstConst* const rhsConstp = VN_CAST(mulp->rhsp(), Const);
            if (lhsConstp && !lhsConstp->isZero()) return staticallyNonZeroDelay(mulp->rhsp());
            if (rhsConstp && !rhsConstp->isZero()) return staticallyNonZeroDelay(mulp->lhsp());
        }
        return false;
    }
    // Creates the global delay scheduler variable
    AstVarScope* getCreateDelayScheduler() {
        if (m_delaySchedp) return m_delaySchedp;
        auto* const dlySchedDtp = new AstBasicDType{
            m_scopeTopp->fileline(), VBasicDTypeKwd::DELAY_SCHEDULER, VSigning::UNSIGNED};
        m_netlistp->typeTablep()->addTypesp(dlySchedDtp);
        m_delaySchedp = m_topScopep->createTemp("__VdlySched", dlySchedDtp);
        // Delay scheduler has to be accessible from top
        m_delaySchedp->varp()->sigPublic(true);
        m_netlistp->delaySchedulerp(m_delaySchedp->varp());
        return m_delaySchedp;
    }
    // Creates the delay sentree
    AstSenTree* getCreateDelaySenTree() {
        if (m_delaySensesp) return m_delaySensesp;
        FileLine* const flp = m_scopeTopp->fileline();
        auto* const awaitingCurrentTimep
            = new AstCMethodHard{flp, new AstVarRef{flp, getCreateDelayScheduler(), VAccess::READ},
                                 VCMethod::SCHED_AWAITING_CURRENT_TIME};
        awaitingCurrentTimep->dtypeSetBit();
        m_delaySensesp
            = new AstSenTree{flp, new AstSenItem{flp, VEdgeType::ET_TRUE, awaitingCurrentTimep}};
        m_netlistp->topScopep()->addSenTreesp(m_delaySensesp);
        return m_delaySensesp;
    }
    // Creates the global dynamic trigger scheduler variable
    AstVarScope* getCreateDynamicTriggerScheduler() {
        if (m_dynamicSchedp) return m_dynamicSchedp;
        auto* const dynSchedDtp
            = new AstBasicDType{m_scopeTopp->fileline(), VBasicDTypeKwd::DYNAMIC_TRIGGER_SCHEDULER,
                                VSigning::UNSIGNED};
        m_netlistp->typeTablep()->addTypesp(dynSchedDtp);
        m_dynamicSchedp = m_topScopep->createTemp("__VdynSched", dynSchedDtp);
        return m_dynamicSchedp;
    }
    // Creates the dynamic trigger sentree
    AstSenTree* getCreateDynamicTriggerSenTree() {
        if (m_dynamicSensesp) return m_dynamicSensesp;
        FileLine* const flp = m_scopeTopp->fileline();
        auto* const awaitingCurrentTimep = new AstCMethodHard{
            flp, new AstVarRef{flp, getCreateDynamicTriggerScheduler(), VAccess::READ},
            VCMethod::SCHED_EVALUATE};
        awaitingCurrentTimep->dtypeSetBit();
        m_dynamicSensesp
            = new AstSenTree{flp, new AstSenItem{flp, VEdgeType::ET_TRUE, awaitingCurrentTimep}};
        m_netlistp->topScopep()->addSenTreesp(m_dynamicSensesp);
        return m_dynamicSensesp;
    }
    // Returns true if we are under a class or the given tree has any references to locals. These
    // are cases where static, globally-evaluated triggers are not suitable.
    bool needDynamicTrigger(AstNode* const nodep) const {
        return m_classp || nodep->exists([](AstNode* const nodep) {
            if (AstNodeVarRef* varp = VN_CAST(nodep, NodeVarRef)) {
                return varp->varp()->isFuncLocal();
            }
            return !nodep->isPure();
        });
    }
    // Creates a trigger scheduler variable
    AstVarScope* getCreateTriggerSchedulerp(AstSenTree* const sentreep) {
        if (!sentreep->user1p()) {
            if (!m_trigSchedDtp) {
                m_trigSchedDtp
                    = new AstBasicDType{m_scopeTopp->fileline(), VBasicDTypeKwd::TRIGGER_SCHEDULER,
                                        VSigning::UNSIGNED};
                m_netlistp->typeTablep()->addTypesp(m_trigSchedDtp);
            }
            AstVarScope* const trigSchedp
                = m_topScopep->createTemp(m_trigSchedNames.get(sentreep), m_trigSchedDtp);
            sentreep->user1p(trigSchedp);
        }
        return VN_AS(sentreep->user1p(), VarScope);
    }
    // Creates a string describing the sentree
    AstCExpr* createEventDescription(AstSenTree* const sentreep) const {
        if (!sentreep->user2p()) {
            std::stringstream ss;
            V3EmitV::verilogForTree(sentreep, ss);
            // possibly a multiline string
            // Names were hashed by V3Name, show the user the original text
            std::string comment = VName::dehash(ss.str());
            std::replace(comment.begin(), comment.end(), '\n', ' ');
            // Escape quotes, e.g. from string-indexed event array selects
            comment = '"' + V3OutFormatter::quoteNameControls(comment) + '"';
            AstCExpr* const commentp = new AstCExpr{sentreep->fileline(), comment};
            commentp->dtypeSetString();
            sentreep->user2p(commentp);
            return commentp;
        }
        return VN_AS(sentreep->user2p(), CExpr)->cloneTree(false);
    }
    // Adds debug info to a hardcoded method call
    void addDebugInfo(AstCMethodHard* const methodp) const {
        FileLine* const flp = methodp->fileline();
        const bool protectIds = v3Global.opt.protectIds();
        AstCExpr* const ap = new AstCExpr{flp, protectIds ? "VL_UNKNOWN_FILENAME"
                                                          : '"' + flp->filenameEsc() + '"'};
        ap->dtypeSetString();
        methodp->addPinsp(ap);
        AstCExpr* const bp = new AstCExpr{flp, protectIds ? "0" : cvtToStr(flp->lineno())};
        bp->dtypeSetString();
        methodp->addPinsp(bp);
    }
    // Adds debug info to a trigSched.trigger() call
    void addEventDebugInfo(AstCMethodHard* const methodp, AstSenTree* const sentreep) const {
        if (v3Global.opt.protectIds()) {
            FileLine* const flp = sentreep->fileline();
            AstCExpr* const descp = new AstCExpr{flp, "VL_UNKNOWN_FILENAME"};
            descp->dtypeSetString();
            methodp->addPinsp(descp);
            addDebugInfo(methodp);
            return;
        }
        methodp->addPinsp(createEventDescription(sentreep));
        addDebugInfo(methodp);
    }
    // Adds process pointer to a hardcoded method call
    void addProcessInfo(AstCMethodHard* const methodp) const {
        FileLine* const flp = methodp->fileline();
        AstCExpr* const ap
            = new AstCExpr{flp, (m_procp && m_hasProcess) ? "vlProcess" : "nullptr"};
        methodp->addPinsp(ap);
    }
    // Creates the fork handle type and returns it
    AstBasicDType* getCreateForkSyncDTypep() {
        if (m_forkDtp) return m_forkDtp;
        m_forkDtp = new AstBasicDType{m_scopeTopp->fileline(), VBasicDTypeKwd::FORK_SYNC,
                                      VSigning::UNSIGNED};
        m_netlistp->typeTablep()->addTypesp(m_forkDtp);
        return m_forkDtp;
    }
    // Move `nodep` into `AstCLocalScope`.
    AstCLocalScope* addCLocalScope(FileLine* const flp, AstNodeStmt* const nodep) const {
        if (!nodep) return nullptr;
        VNRelinker handle;
        nodep->unlinkFrBack(&handle);
        AstCLocalScope* const cscopep = new AstCLocalScope{flp, nodep};
        handle.relink(cscopep);
        return cscopep;
    }
    // Create a temp variable and optionally put it in the specified local scope (mark local if so)
    AstVarScope* createTemp(FileLine* const flp, const std::string& name,
                            AstNodeDType* const dtypep, AstCLocalScope* const cscopep = nullptr) {
        AstVar* varp;
        if (cscopep) {
            varp = new AstVar{flp, VVarType::BLOCKTEMP, name, dtypep};
            varp->funcLocal(true);
            cscopep->addVarsp(varp);
        } else {
            varp = new AstVar{flp, VVarType::MODULETEMP, name, dtypep};
            m_scopep->modp()->addStmtsp(varp);
        }
        AstVarScope* const vscp = new AstVarScope{flp, m_scopep, varp};
        m_scopep->addVarsp(vscp);
        return vscp;
    }
    // Add a done() call on the fork sync
    void addForkDone(AstForkItem* const itemp, AstVarScope* const forkVscp) const {
        FileLine* const flp = itemp->fileline();
        auto* const donep = new AstCMethodHard{
            itemp->fileline(), new AstVarRef{flp, forkVscp, VAccess::WRITE}, VCMethod::FORK_DONE};
        donep->dtypeSetVoid();
        addDebugInfo(donep);
        itemp->addStmtsp(donep->makeStmt());
    }
    static bool hasDisableQueuePushSelfPrefix(AstForkItem* const itemp) {
        // LinkJump prepends disable-by-name registration as:
        //   __VprocessQueue_*.push_back(std::process::self())
        // V3LiftExpr lifts std::process::self() into an assignment to a temporary, then V3Task
        // lowers that assignment's function call into a leading comment and AstStmtExpr. Thus the
        // push_back is no longer necessarily the first statement. Scan across this generated
        // prefix for it, stopping at the fork-start sentinel or the branch body. Registrations for
        // nested forks live in sub-blocks and so are not in this statement list.
        for (AstNode* const stmtp : itemp->stmtspList()) {
            if (VN_IS(stmtp, Comment)) continue;
            AstStmtExpr* const stmtExprp = VN_CAST(stmtp, StmtExpr);
            if (!stmtExprp) break;
            if (stmtExprp->isDisableQueuePushSelfStmt()) return true;
        }
        return false;
    }
    // Register a callback so killing a process-backed fork branch decrements the join counter
    void addForkOnKill(AstForkItem* const itemp, AstVarScope* const forkVscp) const {
        if (!itemp->needsVlProcess() && !hasDisableQueuePushSelfPrefix(itemp)) return;
        FileLine* const flp = itemp->fileline();
        AstCMethodHard* const onKillp = new AstCMethodHard{
            flp, new AstVarRef{flp, forkVscp, VAccess::WRITE}, VCMethod::FORK_ON_KILL};
        onKillp->dtypeSetVoid();
        AstCExpr* const processp = new AstCExpr{flp, "vlProcess"};
        processp
            ->dtypeSetVoid();  // Opaque process reference; type is irrelevant for hardcoded emit
        onKillp->addPinsp(processp);
        AstNodeStmt* const stmtp = onKillp->makeStmt();
        itemp->prependStmtsp(stmtp);
    }
    // Handle the 'join' part of a fork..join
    void makeForkJoin(AstFork* const forkp) {
        // Create a fork sync var
        FileLine* const flp = forkp->fileline();
        // Declare the sync var in a scope around the fork. Make sure all references to the fork
        // var are contained within a single scope to prevent moving statements accessing it in
        // case of large functions splitting.
        AstCLocalScope* const cscopep = addCLocalScope(flp, forkp);
        AstVarScope* forkVscp
            = createTemp(flp, forkp->name() + "__sync", getCreateForkSyncDTypep(), cscopep);
        unsigned joinCount = 0;  // Needed for join counter
        // Add a <fork sync>.done() to each fork item
        for (AstForkItem* const itemp : forkp->forkspList()) {
            addForkOnKill(itemp, forkVscp);
            addForkDone(itemp, forkVscp);
            joinCount++;
        }
        if (forkp->joinType().joinAny()) joinCount = 1;
        // Set the join counter
        auto* const initp = new AstCMethodHard{flp, new AstVarRef{flp, forkVscp, VAccess::WRITE},
                                               VCMethod::FORK_INIT, new AstConst{flp, joinCount}};
        initp->dtypeSetVoid();
        addProcessInfo(initp);
        forkp->addHereThisAsNext(initp->makeStmt());
        // Await the join at the end
        auto* const joinp = new AstCMethodHard{flp, new AstVarRef{flp, forkVscp, VAccess::WRITE},
                                               VCMethod::FORK_JOIN};
        joinp->dtypeSetVoid();
        addProcessInfo(joinp);
        addDebugInfo(joinp);
        forkp->addNextHere(new AstCAwait{flp, joinp});
    }

    // `procp` shall be a NodeProcedure/CFunc/ForkItem, in which the vars from `varsp` are placed.
    // `varsp` vector of vars which shall be localized.
    static void localizeVars(AstNode* const procp, const std::vector<AstVar*>& varsp) {
        UASSERT(procp, "procp is nullptr");
        // A process is not re-entered, so its vars can stay in the module
        if (VN_IS(procp, NodeProcedure)) return;
        AstVar* newVarsp = nullptr;
        for (AstVar* const varp : varsp) {
            varp->funcLocal(true);
            newVarsp = AstNode::addNextNull(newVarsp, varp->unlinkFrBack());
        }
        if (AstCFunc* const cfuncp = VN_CAST(procp, CFunc)) {
            cfuncp->prependVarsp(newVarsp);
        } else if (AstForkItem* const itemp = VN_CAST(procp, ForkItem)) {
            itemp->addDeclsp(newVarsp);
        } else {
            procp->v3fatalSrc(
                procp->prettyNameQ()
                << " is not of an expected type NodeProcedure/CFunc/ForkItem instead it is: "
                << procp->prettyTypeNameQ());
        }
    }

    AstNodeExpr* delayToIntegral(AstDelay* nodep, AstNodeExpr* valuep) {
        const AstConst* const constp = VN_CAST(valuep, Const);
        // The fork start sentinel is already in ticks
        if (constp && constp->toUQuad() == std::numeric_limits<uint64_t>::max()) return valuep;
        return V3Timing::delayToTicks(valuep, nodep->timeunit());
    }

    // VISITORS
    void visit(AstNodeModule* nodep) override {
        UASSERT_OBJ(!m_classp, nodep, "Module or class under class");
        VL_RESTORER(m_classp);
        VL_RESTORER(m_inStdPackage);
        m_classp = VN_CAST(nodep, Class);
        if (isInStdPackage(nodep)) m_inStdPackage = true;
        VL_RESTORER(m_forkCnt);
        m_forkCnt = 0;
        iterateChildren(nodep);
    }
    void visit(AstScope* nodep) override {
        VL_RESTORER(m_scopep);
        m_scopep = nodep;
        SenExprBuilder senExprBuilder{m_scopep, "__VdynTrigprevexpr"};
        {  // Restore m_senExprBuilderp before destroying senExprBuilder
            VL_RESTORER(m_senExprBuilderp);
            m_senExprBuilderp = &senExprBuilder;
            iterateChildren(nodep);
        }
    }
    void visit(AstActive* nodep) override {
        VL_RESTORER(m_activep);
        m_activep = nodep;
        iterateChildren(nodep);
    }
    void visit(AstNodeProcedure* nodep) override {
        VL_RESTORER(m_procp);
        VL_RESTORER(m_hasProcess);
        m_procp = nodep;
        m_hasProcess = hasFlags(nodep, T_HAS_PROC);
        VL_RESTORER(m_underProcedure);
        m_underProcedure = true;
        iterateChildren(nodep);
        const AstInitial* const initialp = VN_CAST(nodep, Initial);
        if (initialp && initialp->inReactive()) {
            // Start in the Reactive region, where the thread then keeps resuming
            FileLine* const flp = nodep->fileline();
            AstCMethodHard* const reactivep = new AstCMethodHard{
                flp, new AstVarRef{flp, getCreateDelayScheduler(), VAccess::WRITE},
                VCMethod::SCHED_REACTIVE};
            reactivep->dtypeSetVoid();
            addProcessInfo(reactivep);
            addDebugInfo(reactivep);
            // The delay trigger also resumes design processes deferred by program threads
            nodep->prependStmtsp(new AstCAwait{flp, reactivep, getCreateDelaySenTree()});
            v3Global.setUsesReactiveTiming();
        }
        if (hasFlags(nodep, T_SUSPENDEE)) {
            nodep->setSuspendable();
            ++m_statSuspendableProcs;
        }
        if (hasFlags(nodep, T_HAS_PROC)) nodep->setNeedsVlProcess();
    }
    void visit(AstInitial* nodep) override {
        if (nodep->user1SetOnce()) return;
        visit(static_cast<AstNodeProcedure*>(nodep));
        if (nodep->needsVlProcess()) {
            nodep->addStmtsp(
                new AstCStmt{nodep->fileline(), "vlProcess->state(VlProcess::FINISHED);"});
        }
    }
    void visit(AstAlways* nodep) override {
        if (v3Global.usesSuspendableExports() && hasFlags(nodep, T_DPI_CALL)) {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported: Potentially suspending DPI import in always process.");
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
            return;
        }
        VL_RESTORER(m_procp);
        VL_RESTORER(m_hasProcess);
        m_procp = nodep;
        m_hasProcess = hasFlags(nodep, T_HAS_PROC);
        VL_RESTORER(m_underProcedure);
        m_underProcedure = true;
        // Workaround for killing `always` processes (doing that is pretty much UB)
        // TODO: Disallow killing `always` at runtime (throw an error)
        if (hasFlags(nodep, T_HAS_PROC)
            && !(m_activep && m_activep->sentreep() && m_activep->sentreep()->hasCombo()))
            addFlags(nodep, T_SUSPENDEE);

        iterateChildren(nodep);
        if (hasFlags(nodep, T_HAS_PROC)) nodep->setNeedsVlProcess();
        if (!hasFlags(nodep, T_SUSPENDEE)) return;
        FileLine* const flp = nodep->fileline();
        AstSenTree* const sentreep = m_activep->sentreep();
        if (sentreep->hasCombo() && !hasFlags(nodep, T_SUSPENDER)) {
            // Suspendable only due to kill(). Stays scheduler-activated (not lowered to
            // 'initial forever'), so mark it suspendable here: V3Order emits it as a coroutine.
            // Leave active set permanently when killed.
            nodep->setSuspendable();
            ++m_statSuspendableProcs;
            AstVarScope* const activeVscp = m_combActive.make(flp, m_scopep, 1);
            activeVscp->varp()->setIgnoreSchedWrite();  // Do not retrigger on guard changes
            AstNodeStmt* const bodyp = nodep->stmtsp()->unlinkFrBackWithNext();
            AstIf* const ifp = new AstIf{
                flp, new AstLogNot{flp, new AstVarRef{flp, activeVscp, VAccess::READ}}};
            ifp->addThensp(new AstAssign{flp, new AstVarRef{flp, activeVscp, VAccess::WRITE},
                                         new AstConst{flp, AstConst::BitTrue{}}});
            ifp->addThensp(bodyp);
            ifp->addThensp(new AstAssign{flp, new AstVarRef{flp, activeVscp, VAccess::WRITE},
                                         new AstConst{flp, AstConst::BitFalse{}}});
            nodep->addStmtsp(ifp);
            return;
        }
        if (sentreep->hasClocked()) {
            AstNodeStmt* const bodysp = nodep->stmtsp()->unlinkFrBackWithNext();
            auto* const controlp = new AstEventControl{flp, sentreep->cloneTree(false), bodysp};
            nodep->addStmtsp(controlp);
            iterate(controlp);
        }
        // A suspendable 'always' is an 'initial forever', which stops on $finish
        AstLoop* const loopp = new AstLoop{flp};
        loopp->addStmtsp(new AstLoopTest{
            flp, loopp, new AstCExpr{flp, "VL_LIKELY(!vlSymsp->_vm_contextp__->gotFinish())", 1}});
        loopp->addStmtsp(nodep->stmtsp()->unlinkFrBackWithNext());
        AstInitial* const initialp = new AstInitial{flp, loopp};
        initialp->user1(true);  // Already processed
        initialp->setSuspendable();
        ++m_statSuspendableProcs;
        if (nodep->needsVlProcess()) initialp->setNeedsVlProcess();
        auto* const activep = new AstActive{
            flp, "", new AstSenTree{flp, new AstSenItem{flp, AstSenItem::Initial{}}}};
        activep->senTreeStorep(activep->sentreep());
        activep->addProcsp(initialp);
        m_activep->addNextHere(activep);
        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
    }
    void visit(AstCFunc* nodep) override {
        VL_RESTORER(m_procp);
        VL_RESTORER(m_hasProcess);
        m_procp = nodep;
        m_hasProcess = hasFlags(nodep, T_HAS_PROC);
        iterateChildren(nodep);
        if (hasFlags(nodep, T_HAS_PROC)) {
            nodep->setNeedsVlProcess();
            if (!hasFlags(nodep, T_FORCES_PROC) && !nodep->isConstructor()) {
                nodep->setOptionalVlProcess();
            }
        }
        if (!hasFlags(nodep, T_SUSPENDEE)) return;

        nodep->rtnType("VlCoroutine");

        if (nodep->isProcessKill()) {
            FileLine* const flp = nodep->fileline();
            AstCExpr* const processp = new AstCExpr{flp, "vlProcess"};
            processp->dtypeSetVoid();
            AstCMethodHard* const isKilledp
                = new AstCMethodHard{flp, processp, VCMethod::PROCESS_IS_KILLED};
            isKilledp->usePtr(true);
            isKilledp->dtypeSetBit();
            AstIf* const ifp = new AstIf{flp, isKilledp};

            AstCMethodHard* const foreverMethodp = new AstCMethodHard{
                flp, new AstVarRef{flp, getCreateDelayScheduler(), VAccess::WRITE},
                VCMethod::SCHED_WAIT_FOREVER};
            foreverMethodp->dtypeSetVoid();
            addProcessInfo(foreverMethodp);
            addDebugInfo(foreverMethodp);
            AstCAwait* const awaitp = new AstCAwait{flp, foreverMethodp};
            ifp->addThensp(awaitp);

            nodep->addStmtsp(ifp);
        }
        // If in a class, create a shared pointer to 'this'
        if (m_classp) {
            AstCStmt* const cstmtp = new AstCStmt{nodep->fileline(), "VL_KEEP_THIS;"};
            nodep->prependStmtsp(cstmtp);
        }
    }
    void visit(AstCFuncHard* nodep) override {
        if (nodep->function() == VCFunction::CALL_IMPORT_FUNCTION
            || nodep->function() == VCFunction::CALL_IMPORT_TASK) {
            if (m_hasProcess) {
                AstCExpr* const processp = VN_AS(nodep->pinsp(), CExpr);
                processp->replaceWith(new AstCExpr{nodep->fileline(), "vlProcess"});
                VL_DO_DANGLING(pushDeletep(processp), processp);
            }
        }
        if (nodep->function() == VCFunction::CALL_IMPORT_TASK) {
            // Do not use awaitable DPI dispatcher, if there are no suspendable DPI exports
            if (!v3Global.usesSuspendableExports()) return;
            // Only emit awaitable dispatcher when the enclosing scope can suspend
            if (!hasFlags(m_procp, T_SUSPENDEE)) return;
            AstStmtExpr* const stmtExprp = VN_AS(nodep->backp(), StmtExpr);
            nodep->function(VCFunction::AWAIT_IMPORT_TASK);
            AstCFuncHard* const cFuncp = nodep->unlinkFrBack();
            stmtExprp->replaceWith(new AstCAwait{nodep->fileline(), cFuncp});
            VL_DO_DANGLING(pushDeletep(stmtExprp), stmtExprp);
        }
    }
    void visit(AstNodeCCall* nodep) override {
        AstCFunc* const funcp = nodep->funcp();

        // Skip automatic covergroup sampling calls
        if (funcp->isCovergroupSample()) {
            iterateChildren(nodep);
            return;
        }

        if (funcp->needsVlProcess()) m_hasProcess = true;
        if (hasFlags(funcp, T_SUSPENDEE) && !nodep->user1SetOnce()) {  // If suspendable
            if (VN_IS(nodep, CNew)) {
                if (VN_IS(nodep->dtypep(), VoidDType)) {
                    iterateChildren(nodep);
                    return;
                }
                AstAssign* const assignp = VN_AS(nodep->backp(), Assign);
                AstCAwait* const awaitp = new AstCAwait{nodep->fileline(), nodep->unlinkFrBack()};
                awaitp->resultp(assignp->lhsp()->unlinkFrBack());
                assignp->replaceWith(awaitp);
                VL_DO_DANGLING(pushDeletep(assignp), assignp);
                iterateChildren(awaitp);
                return;
            }
            // Calls to suspendables are always void return type, hence parent must be StmtExpr
            AstStmtExpr* const stmtp = VN_AS(nodep->backp(), StmtExpr);
            stmtp->replaceWith(new AstCAwait{nodep->fileline(), nodep->unlinkFrBack()});
            VL_DO_DANGLING(pushDeletep(stmtp), stmtp);
        }
        iterateChildren(nodep);
    }
    void visit(AstDelay* nodep) override {
        UASSERT_OBJ(!nodep->isCycleDelay(), nodep,
                    "Cycle delays should have been handled in V3AssertPre");
        FileLine* const flp = nodep->fileline();

        AstNodeExpr* valuep = delayToIntegral(nodep, nodep->lhsp()->unlinkFrBack());

        // Statistics
        if (valuep->isZero()) {
            ++m_statZeroDelays;
        } else if (VN_IS(valuep, Const)) {
            ++m_statConstDelays;
        } else {
            ++m_statVariableDelays;
        }

        // Decide scheduling support for #0
        if (v3Global.opt.schedZeroDelay().isSetTrue()) {
            // User said to schedule for #0 support, nothing else to do
            v3Global.setUsesZeroDelay();
        } else if (v3Global.opt.schedZeroDelay().isSetFalse()) {
            // User said to schedule without #0 support. Still warn if a static #0 delay exists
            if (valuep->isZero()) {
                nodep->v3warn(
                    ZERODLY,
                    "Static #0 delay exists, but '--no-sched-zero-delay' was given.\n"
                        << nodep->warnMore()  //
                        << "... Can proceed, but this will fail at runtime if executed.");
            }
        } else {
            // User did not express preference, decide based on presence of delays
            if (valuep->isZero()) {
                // Statically known #0 delay exists, schedule for #0 support
                v3Global.setUsesZeroDelay();
                m_hasStaticZeroDelay = true;
                // Don't warn on variable delays, as no point
                m_unknownDelayFlps.clear();
            } else if (staticallyNonZeroDelay(valuep)) {
                // Delay is dynamic, but every statically known outcome is non-zero.
                // So we don't need #0 delay support and there should be no warning.
            } else if (!VN_IS(valuep, Const)) {
                // Delay is not known at compiile time. Conservatively schedule for #0 support,
                // but warn if no static #0 delays used as performance might be improved
                v3Global.setUsesZeroDelay();
                if (!m_hasStaticZeroDelay) m_unknownDelayFlps.push_back(nodep->fileline());
            }
        }

        // Replace self with a 'co_await dlySched.delay(<valuep>)'
        AstCMethodHard* const delayMethodp = new AstCMethodHard{
            flp, new AstVarRef{flp, getCreateDelayScheduler(), VAccess::WRITE},
            VCMethod::SCHED_DELAY, valuep};
        delayMethodp->dtypeSetVoid();
        addProcessInfo(delayMethodp);
        addDebugInfo(delayMethodp);
        // Create the co_await
        AstNode* const awaitp = new AstCAwait{flp, delayMethodp, getCreateDelaySenTree()};
        // Relink child statements after the co_await
        if (AstNode* const stmtsp = nodep->stmtsp()) {
            awaitp->addNext(stmtsp->unlinkFrBackWithNext());
        }
        nodep->replaceWith(awaitp);
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }
    void visit(AstEventControl* nodep) override {
        // Do not allow waiting on local named events, as they get enqueued for clearing, but can
        // go out of scope before that happens
        if (!nodep->sentreep()) {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported: Event control with implicit sensitivity (@*)"
                          " in this context; use an explicit sensitivity list instead");
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
            return;
        }
        FileLine* const flp = nodep->fileline();
        if (AstNodeExpr* const countp = nodep->countp()) {
            // Wait for the event as many times, counted in a variable of this process, as a
            // cycle delay of a pending synchronous drive runs in parallel with others
            AstVarScope* const cntVscp
                = createTemp(flp, m_eventCountNames.get(nodep), countp->dtypep());
            localizeVars(m_procp, {cntVscp->varp()});
            AstNode* const stmtsp
                = nodep->stmtsp() ? nodep->stmtsp()->unlinkFrBackWithNext() : nullptr;
            AstAssign* const initp = new AstAssign{
                flp, new AstVarRef{flp, cntVscp, VAccess::WRITE}, countp->unlinkFrBack()};
            nodep->replaceWith(initp);
            AstLoop* const loopp = new AstLoop{flp};
            loopp->addStmtsp(new AstLoopTest{
                flp, loopp,
                new AstGt{flp, new AstVarRef{flp, cntVscp, VAccess::READ}, new AstConst{flp, 0}}});
            loopp->addStmtsp(nodep);
            loopp->addStmtsp(
                new AstAssign{flp, new AstVarRef{flp, cntVscp, VAccess::WRITE},
                              new AstSub{flp, new AstVarRef{flp, cntVscp, VAccess::READ},
                                         new AstConst{flp, 1}}});
            initp->addNextHere(loopp);
            if (stmtsp) loopp->addNextHere(stmtsp);
            // The loop is visited next, as the replacement of this event control
            return;
        }
        // Relink child statements after the event control
        if (nodep->stmtsp()) nodep->addNextHere(nodep->stmtsp()->unlinkFrBackWithNext());
        // IEEE 1800-2023 16.4.2: Cycle delays and built-in std:: synchronization methods
        // (mailbox, semaphore, process::await) are not deferred assertion flush points.
        const bool flushDeferred = m_hasProcess && !nodep->isCycleDelay() && !m_inStdPackage
                                   && hasFlags(m_procp, T_OBS_FLUSH_CALLER);
        if (needDynamicTrigger(nodep->sentreep())) {
            // Create the trigger variable and init it with 0
            AstVarScope* const trigvscp
                = createTemp(flp, m_dynTrigNames.get(nodep), nodep->findBitDType());
            localizeVars(m_procp, {trigvscp->varp()});
            auto* const initp = new AstAssign{flp, new AstVarRef{flp, trigvscp, VAccess::WRITE},
                                              new AstConst{flp, AstConst::BitFalse{}}};
            // Await the eval step with the dynamic trigger scheduler. First, create the method
            // call
            auto* const evalMethodp = new AstCMethodHard{
                flp, new AstVarRef{flp, getCreateDynamicTriggerScheduler(), VAccess::WRITE},
                VCMethod::SCHED_EVALUATION};
            evalMethodp->dtypeSetVoid();
            addProcessInfo(evalMethodp);
            auto* const sentreep = nodep->sentreep();
            addEventDebugInfo(evalMethodp, sentreep);
            // Create the co_await
            AstCAwait* const awaitEvalp
                = new AstCAwait{flp, evalMethodp, getCreateDynamicTriggerSenTree()};
            // Construct the sen expression for this sentree
            UASSERT_OBJ(m_senExprBuilderp, nodep, "No SenExprBuilder for this scope");
            auto* const assignp = new AstAssign{flp, new AstVarRef{flp, trigvscp, VAccess::WRITE},
                                                m_senExprBuilderp->build(sentreep).first};
            // Get the SenExprBuilder results
            const SenExprBuilder::Results senResults = m_senExprBuilderp->getAndClearResults();
            localizeVars(m_procp, senResults.m_vars);
            // Create the trigger eval loop, which will await the evaluation step and check the
            // trigger
            AstNodeExpr* const condp
                = new AstLogNot{flp, new AstVarRef{flp, trigvscp, VAccess::READ}};
            AstLoop* const loopp = new AstLoop{flp};
            loopp->addStmtsp(new AstLoopTest{flp, loopp, condp});
            loopp->addStmtsp(awaitEvalp);
            // Put pre updates before the trigger check and assignment
            for (AstNodeStmt* const stmtp : senResults.m_preUpdates) loopp->addStmtsp(stmtp);
            // Then the trigger check and assignment
            loopp->addStmtsp(assignp);
            // Let the dynamic trigger scheduler know if this trigger was set
            // If it was, a call to the scheduler's evaluate() will return true
            AstCMethodHard* const anyTriggeredMethodp = new AstCMethodHard{
                flp, new AstVarRef{flp, getCreateDynamicTriggerScheduler(), VAccess::WRITE},
                VCMethod::SCHED_ANY_TRIGGERED, new AstVarRef{flp, trigvscp, VAccess::READ}};
            anyTriggeredMethodp->dtypeSetVoid();
            loopp->addStmtsp(anyTriggeredMethodp->makeStmt());
            // Put the post updates at the end of the loop
            for (AstNodeStmt* const stmtp : senResults.m_postUpdates) loopp->addStmtsp(stmtp);
            // Finally, await the resumption step in 'act'
            AstCAwait* const awaitResumep = awaitEvalp->cloneTree(false);
            VN_AS(awaitResumep->exprp(), CMethodHard)->method(VCMethod::SCHED_RESUMPTION);
            AstNode::addNext<AstNodeStmt, AstNodeStmt>(loopp, awaitResumep);
            // Replace the event control with one explicit stmt chain:
            //   init -> [inits] -> loop -> awaitResumption
            AstNodeStmt* chainp = nullptr;
            chainp = AstNode::addNextNull(chainp, initp);
            for (AstNodeStmt* const stmtp : senResults.m_inits) {
                chainp = AstNode::addNextNull(chainp, stmtp);
            }
            chainp = AstNode::addNextNull(chainp, loopp);
            if (flushDeferred) {
                chainp = AstNode::addNextNull(
                    chainp,
                    new AstCStmt{flp, "if (vlProcess) vlProcess->flushDeferredAsserts();"});
            }
            nodep->replaceWith(chainp);
        } else {
            auto* const sentreep = m_finder.getSenTree(nodep->sentreep());
            nodep->sentreep()->unlinkFrBack()->deleteTree();
            // Get this sentree's trigger scheduler
            // Replace self with a 'co_await trigSched.trigger()'
            auto* const triggerMethodp = new AstCMethodHard{
                flp, new AstVarRef{flp, getCreateTriggerSchedulerp(sentreep), VAccess::WRITE},
                VCMethod::SCHED_TRIGGER};
            triggerMethodp->dtypeSetVoid();
            // If it should be committed immediately, pass true, otherwise false
            triggerMethodp->addPinsp(nodep->user2() ? new AstConst{flp, AstConst::BitTrue{}}
                                                    : new AstConst{flp, AstConst::BitFalse{}});
            addProcessInfo(triggerMethodp);
            addEventDebugInfo(triggerMethodp, sentreep);
            // Create the co_await
            AstNodeStmt* const awaitp = new AstCAwait{flp, triggerMethodp, sentreep};
            if (flushDeferred) {
                awaitp->addNext(
                    new AstCStmt{flp, "if (vlProcess) vlProcess->flushDeferredAsserts();"});
            }
            nodep->replaceWith(awaitp);
        }
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }
    void visit(AstNodeAssign* nodep) override {
        // Only process once to avoid infinite loops (due to the net delay)
        if (nodep->user1SetOnce()) return;
        UINFO(9, "control-visit " << nodep);
        FileLine* const flp = nodep->fileline();
        AstNodeStmt* controlp = factorOutTimingControl(nodep, nodep->timingControlp());
        const bool inAssignDly = VN_IS(nodep, AssignDly);
        // Handle the intra assignment timing control
        if (!controlp) {
            iterateChildren(nodep);
            return;
        }
        // The timing control, which is put in a fork for an NBA
        AstNode* const timingp = controlp;
        // Special case for NBA
        if (inAssignDly) {
            // Put it in a fork so it doesn't block
            // Could already be the only thing directly under a fork, reuse that if possible
            AstFork* forkp = !nodep->nextp() ? VN_CAST(nodep->firstAbovep(), Fork) : nullptr;
            if (!forkp) forkp = new AstFork{flp, VJoinType::JOIN_NONE};
            controlp->replaceWith(forkp);
            AstForkItem* const itemp = new AstForkItem{nodep->fileline(), controlp};
            forkp->addForksp(itemp);
            addFlags(itemp, T_NBA_UPDATE);
            controlp = forkp;
        }
        UASSERT_OBJ(nodep, controlp, "Assignment should have timing control");
        // NBAs with delays evaluate the indices selecting the target now (IEEE 1800-2023 10.4.2)
        if (inAssignDly) evaluateTargetIndicesNow(nodep, controlp, nodep->lhsp());
        // Replace the RHS with an intermediate value var
        replaceWithIntermediate(nodep, controlp, nodep->rhsp(), m_intraValueNames.get(nodep),
                                inAssignDly);
        if (inAssignDly) evaluateImpureDelayNow(nodep, controlp, timingp);
    }
    void visit(AstFireEvent* nodep) override {
        AstNodeStmt* const controlp = factorOutTimingControl(nodep, nodep->timingControlp());
        if (!controlp) {
            iterateChildren(nodep);
            return;
        }
        // Put the trigger in a fork so the process doesn't block, as for an NBA
        FileLine* const flp = nodep->fileline();
        AstFork* const forkp = new AstFork{flp, VJoinType::JOIN_NONE};
        controlp->replaceWith(forkp);
        AstForkItem* const itemp = new AstForkItem{flp, controlp};
        forkp->addForksp(itemp);
        addFlags(itemp, T_NBA_UPDATE);
        evaluateTargetIndicesNow(nodep, forkp, nodep->operandp());
        evaluateImpureDelayNow(nodep, forkp, controlp);
    }
    void visit(AstAssignW* nodep) override {
        FileLine* const flp = nodep->fileline();
        // Get the net delay unless this assignment was created for handling the net delay (user1)
        AstDelay* const netDelayp = nodep->user1() ? nullptr : nodep->getLhsNetDelay();
        if (netDelayp) {
            if (nodep->timingControlp()) {
                // If this assignment has a delay, create another one to handle the net delay
                AstVarScope* const newvscp = m_assignWTmps.make(flp, m_scopep, nodep->dtypep());
                AstAssignW* assignp = new AstAssignW{
                    nodep->fileline(), nodep->lhsp()->unlinkFrBack(),
                    new AstVarRef{flp, newvscp, VAccess::READ}, netDelayp->cloneTree(false)};
                assignp->user1(true);
                nodep->addNextHere(assignp);
                nodep->lhsp(new AstVarRef{flp, newvscp, VAccess::WRITE});
            } else {
                // Else just use this one with the net delay
                nodep->timingControlp(netDelayp->cloneTree(false));
            }
        }
        if (!nodep->timingControlp()) return;
        // There will be some circular logic here, suppress the warning for newly created vars
        flp->modifyWarnOff(V3ErrorCode::UNOPTFLAT, true);
        // Also suppress the warning for the LHS var, for cases like `assign #1 clk = ~clk;`
        // TODO: Restore the warning for other, non-delayed drivers
        nodep->lhsp()->foreach([](AstVarRef* refp) {
            if (refp->access().isWriteOrRW()) {
                refp->varp()->fileline()->modifyWarnOff(V3ErrorCode::UNOPTFLAT, true);
            }
        });
        // Should be under an always
        AstAlways* const alwaysp = VN_AS(m_procp, Always);
        // Convert it to an Assign; the new assign with intra delay will be handled by
        // visit(AstNodeAssign*)
        AstNodeExpr* const lhs1p = nodep->lhsp()->unlinkFrBack();
        AstNodeExpr* const rhs1p = nodep->rhsp()->unlinkFrBack();
        AstNode* const controlp = nodep->timingControlp()->unlinkFrBack();
        if (AstDelay* const delayp = VN_CAST(controlp, Delay)) {
            if (AstNodeExpr* fallDelayp = delayp->fallDelay()) {
                fallDelayp = fallDelayp->unlinkFrBack();
                AstNodeExpr* lhsp = delayp->lhsp()->unlinkFrBack();
                // Use fall only for an all-zero value, rise otherwise.
                lhsp = delayToIntegral(delayp, lhsp);
                fallDelayp = delayToIntegral(delayp, fallDelayp);
                delayp->lhsp(
                    new AstCond{flp, new AstEq{flp, rhs1p->cloneTree(false), new AstConst{flp, 0}},
                                fallDelayp, lhsp});
                // Both values are now in ticks, so visit(AstDelay) must not scale them again
                delayp->timeunit(v3Global.rootp()->timeprecision());
            }
        }
        AstAssign* const assignp = new AstAssign{nodep->fileline(), lhs1p, rhs1p, controlp};
        // Put the assignment in a fork..join_none.
        AstFork* const forkp = new AstFork{flp, VJoinType::JOIN_NONE};
        nodep->replaceWith(forkp);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
        AstForkItem* const itemp = new AstForkItem{flp, assignp};
        forkp->addForksp(itemp);
        visit(forkp);  // Visit now as we need to do some post-processing
        // IEEE 1800-2023 10.3.3 - if the RHS value differs from the currently scheduled value to
        // be assigned, the currently scheduled assignment is descheduled. To keep track if an
        // assignment should be descheduled, each scheduled assignment event has a 'generation',
        // and if at assignment time its generation differs from the current generation, it won't
        // be performed
        AstAssign* const preAssignp = VN_AS(itemp->stmtsp(), Assign);
        UASSERT_OBJ(preAssignp, alwaysp, "Pre-assign should be there from visit(AstFork)");
        AstAssign* const postAssignp = VN_AS(preAssignp->nextp()->nextp(), Assign);
        UASSERT_OBJ(postAssignp, alwaysp, "Post-assign should be there from visit(AstFork)");
        // Increment generation and copy it to a local
        AstVarScope* const generationVarp
            = m_assignWGens.make(flp, m_scopep, alwaysp->findUInt64DType());
        AstVarScope* const genLocalVarp = createTemp(
            flp, generationVarp->varp()->name() + "__local", alwaysp->findUInt64DType());
        localizeVars(itemp, {genLocalVarp->varp()});
        preAssignp->addHereThisAsNext(
            new AstAssign{flp, new AstVarRef{flp, generationVarp, VAccess::WRITE},
                          new AstAdd{flp, new AstVarRef{flp, generationVarp, VAccess::READ},
                                     new AstConst{flp, 1}}});
        preAssignp->addHereThisAsNext(
            new AstAssign{flp, new AstVarRef{flp, genLocalVarp, VAccess::WRITE},
                          new AstVarRef{flp, generationVarp, VAccess::READ}});
        // If the current generation is same as the one saved in the local var, assign
        itemp->addStmtsp(
            new AstIf{flp,
                      new AstEq{flp, new AstVarRef{flp, generationVarp, VAccess::READ},
                                new AstVarRef{flp, genLocalVarp, VAccess::READ}},
                      postAssignp->unlinkFrBack()});
        // Save scheduled RHS value before delay
        AstVarScope* const tmpVarp
            = m_assignWTmps.make(flp, m_scopep, preAssignp->rhsp()->dtypep());
        AstVarRef* const tmpAssignRhsp = VN_AS(preAssignp->lhsp(), VarRef)->cloneTree(false);
        tmpAssignRhsp->access(VAccess::WRITE);
        preAssignp->addNextHere(
            new AstAssign{flp, new AstVarRef{flp, tmpVarp, VAccess::WRITE}, tmpAssignRhsp});
        // If the RHS is different from the currently scheduled value, schedule the new assignment
        // The generation will increase, effectively 'descheduling' the previous assignment.
        AstNodeExpr* const didNotInitp
            = new AstLogNot{flp, new AstCExpr{flp, "vlSymsp->__Vm_didInit", 1}};
        AstVarRef* const firstIterp
            = new AstVarRef{flp, m_netlistp->stlFirstIterationp(), VAccess::READ};
        AstNodeExpr* const schedCondp
            = new AstLogOr{flp,
                           new AstNeq{flp, preAssignp->rhsp()->cloneTree(false),
                                      new AstVarRef{flp, tmpVarp, VAccess::READ}},
                           new AstLogAnd{flp, didNotInitp, firstIterp}};
        alwaysp->addStmtsp(new AstIf{flp, schedCondp, forkp->unlinkFrBack()});
    }
    void visit(AstDeferredAssertFlush* nodep) override {
        iterateChildren(nodep);
        if (!nodep->registerResumeFlush()) {
            nodep->replaceWith(nodep->stmtsp()->unlinkFrBackWithNext());
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
            return;
        }
        UASSERT_OBJ(m_procp, nodep, "AstDeferredAssertFlush outside procedure");
        AstNodeStmt* replp = nodep->initsp() ? nodep->initsp()->unlinkFrBackWithNext() : nullptr;
        if (hasFlags(m_procp, T_FLUSHES_ASSERTS)) {
            UASSERT_OBJ(m_hasProcess, nodep, "Observed deferred flush process needs VlProcess");
            UASSERT_OBJ(!m_classp, nodep, "Observed deferred assertion in class");
            FileLine* const flp = nodep->fileline();
            AstCFunc* const flushFuncp = new AstCFunc{flp, m_obsFlushNames.get(m_procp), m_scopep};
            flushFuncp->isLoose(true);
            flushFuncp->dontCombine(true);
            flushFuncp->declPrivate(true);
            flushFuncp->noLife(true);
            flushFuncp->addStmtsp(nodep->stmtsp()->unlinkFrBackWithNext());
            m_scopep->addBlocksp(flushFuncp);
            AstCCall* const callp = new AstCCall{flp, flushFuncp};
            callp->dtypeSetVoid();
            AstCStmt* const setp = new AstCStmt{flp};
            setp->add("vlProcess->setDeferredAssertFlush([vlSelf]() { ");
            setp->add(callp);
            setp->add("; });");
            replp = AstNode::addNextNull(replp, setp);
        }
        if (replp) {
            nodep->replaceWith(replp);
        } else {
            nodep->unlinkFrBack();
        }
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstDisableFork* nodep) override {
        if (m_hasProcess) return;
        // never reached by any process; remove to avoid compilation error
        VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
    }
    void visit(AstWaitFork* nodep) override {
        if (m_hasProcess) {
            FileLine* const flp = nodep->fileline();
            AstCExpr* const exprp = new AstCExpr{flp, "vlProcess->completedFork()", 1};
            AstWait* const waitp = new AstWait{flp, exprp, nullptr};
            nodep->replaceWith(waitp);
        } else {
            // never reached by any process; remove to avoid compilation error
            nodep->unlinkFrBack();
        }
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }
    void visit(AstWait* nodep) override {
        // Wait on changed events related to the vars in the wait statement
        UINFO(9, "control-visit " << nodep);
        FileLine* const flp = nodep->fileline();
        AstNode* const stmtsp = nodep->stmtsp();
        if (stmtsp) stmtsp->unlinkFrBackWithNext();
        AstNodeExpr* const condp = V3Const::constifyEdit(nodep->condp()->unlinkFrBack());
        auto* const constp = VN_CAST(condp, Const);
        if (constp) {
            if (constp->isZero()) {
                // We have to await forever instead of simply returning in case we're deep in a
                // callstack
                AstCMethodHard* const foreverMethodp = new AstCMethodHard{
                    flp, new AstVarRef{flp, getCreateDelayScheduler(), VAccess::WRITE},
                    VCMethod::SCHED_WAIT_FOREVER};
                foreverMethodp->dtypeSetVoid();
                addProcessInfo(foreverMethodp);
                addDebugInfo(foreverMethodp);
                AstCAwait* const awaitp = new AstCAwait{flp, foreverMethodp};
                nodep->replaceWith(awaitp);
                if (stmtsp) VL_DO_DANGLING(stmtsp->deleteTree(), stmtsp);
                VL_DO_DANGLING(condp->deleteTree(), condp);
            } else {
                nodep->v3fatalSrc("constant wait should have been removed in "
                                  "TimingSuspendableVisitor::visit(AstWait)");
            }
        } else if (needDynamicTrigger(condp)) {
            // No point in making a sentree, just use the expression as sensitivity
            // Put the event control in an if so we only wait if the condition isn't met already
            AstNodeExpr* const senCondp = condp->cloneTree(false);
            UASSERT_OBJ(m_senExprBuilderp, nodep, "No SenExprBuilder for this scope");
            AstNodeExpr* const initialCondp = m_senExprBuilderp->guardExpr(condp);
            auto* const ifp = new AstIf{
                flp, new AstLogNot{flp, initialCondp},
                new AstEventControl{
                    flp, new AstSenTree{flp, new AstSenItem{flp, VEdgeType::ET_TRUE, senCondp}},
                    nullptr}};
            if (stmtsp) AstNode::addNext<AstNode, AstNode>(ifp, stmtsp);
            nodep->replaceWith(ifp);
        } else {
            // We are using a global sentree, so we cannot use ET_TRUE, as that could lead to the
            // active region never converging. Because of this, we need to use ET_CHANGED in a
            // loop.
            AstEventControl* const controlp = new AstEventControl{
                flp,
                new AstSenTree{
                    flp, new AstSenItem{flp, VEdgeType::ET_CHANGED, condp->cloneTree(false)}},
                nullptr};
            controlp->user2(true);  // Commit immediately
            AstLoop* const loopp = new AstLoop{flp};
            loopp->addStmtsp(new AstLoopTest{flp, loopp, new AstLogNot{flp, condp}});
            loopp->addStmtsp(controlp);
            if (stmtsp) AstNode::addNext<AstNode, AstNode>(loopp, stmtsp);
            nodep->replaceWith(loopp);
        }
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }
    void visit(AstForkItem* nodep) override {
        VL_RESTORER(m_procp);
        VL_RESTORER(m_hasProcess);
        m_hasProcess |= hasFlags(nodep, T_HAS_PROC);
        // A pending NBA update is not a subprocess of the process that scheduled it, so it is
        // unaffected by 'disable fork' and 'wait fork' (IEEE 1800-2023 9.6.1, 9.6.3)
        if (hasFlags(nodep, T_NBA_UPDATE)) m_hasProcess = false;
        m_procp = nodep;
        if (m_hasProcess) nodep->setNeedsVlProcess();
        if (nodep->disableWrapper() && m_hasProcess && hasFlags(nodep, T_OBS_FLUSH_CALLER)) {
            nodep->prependStmtsp(
                new AstCStmt{nodep->fileline(),
                             "if (vlProcess) vlProcess->inheritDeferredAssertFlush();"});
        }
        iterateChildren(nodep);
    }
    void visit(AstFork* nodep) override {
        if (nodep->user1SetOnce()) return;
        UINFO(9, "control-visit " << nodep);
        v3Global.setUsesTiming();

        // Create a unique name for this fork
        nodep->name("__Vfork_" + std::to_string(++m_forkCnt));

        // TODO: Should process nodep->stmtsp() in case an earlier pass
        //       inserted something there, but as of today we don't need to.

        // Process each fork item
        for (AstForkItem* const itemp : nodep->forkspList()) {
            iterate(itemp);
            // Note: Even if we do not find any awaits, we cannot simply inline
            // the process here, as new awaits could be added later.
            if (itemp->needsVlProcess()) {
                itemp->addStmtsp(
                    new AstCStmt{itemp->fileline(), "vlProcess->state(VlProcess::FINISHED);"});
            }
        }
        if (!nodep->joinType().joinNone()) makeForkJoin(nodep);
    }

    //--------------------
    void visit(AstVar*) override {}  // Accelerate
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit TimingControlVisitor(AstNetlist* nodep)
        : m_netlistp{nodep} {
        iterate(nodep);

        // If there is no static #0 in the design, but an unknown delay was found,
        // and the user did not specify preference, then warn on all unknown delays
        // as we will be assuming they can be #0, which can cause performance degradation.
        for (FileLine* const flp : m_unknownDelayFlps) {
            flp->v3warn(ZERODLY,
                        "Value of # delay control statically unknown. Assuming it can be #0.\n"
                            << flp->warnMore()  //
                            << "... If all # delays are non-zero at runtime,\n"
                            << flp->warnMore()  //
                            << "... use '--no-sched-zero-delay' for improved performance.\n"
                            << flp->warnMore()  //
                            << "... If a real #0 is expected at runtime,\n"
                            << flp->warnMore()  //
                            << "... use '--sched-zero-delay' to suppress this warning.");
        }
    }
    ~TimingControlVisitor() override {
        V3Stats::addStat("Timing, known #0 delays", m_statZeroDelays);
        V3Stats::addStat("Timing, known #const delays", m_statConstDelays);
        V3Stats::addStat("Timing, unknown #variable delays", m_statVariableDelays);
        V3Stats::addStat("Timing, suspendable processes", m_statSuspendableProcs);
    }
};

//######################################################################
// Timing class functions

AstNodeExpr* V3Timing::delayToTicks(AstNodeExpr* valuep, VTimescale timeunit) {
    FileLine* const flp = valuep->fileline();
    if (const AstConst* const constp = VN_CAST(valuep, Const)) {
        if (constp->num().is1Step()) {
            // A step is one tick of the global time precision (IEEE 1800-2023 3.14.3)
            VL_DO_DANGLING(valuep->deleteTree(), valuep);
            AstConst* const tickp = new AstConst{flp, AstConst::Unsized64{}, 1};
            tickp->dtypeSetBitSized(64, VSigning::UNSIGNED);
            return tickp;
        }
        if (constp->isZero()) return valuep;
    }
    UASSERT_OBJ(!timeunit.isNone(), valuep, "timeunit must be set");
    const double timescaleFactorD
        = std::pow(10.0, timeunit.powerOfTen() - v3Global.rootp()->timeprecision().powerOfTen());
    if (valuep->dtypep()->skipRefp()->isDouble()) {
        AstConst* const tsfp = new AstConst{flp, AstConst::RealDouble{}, timescaleFactorD};
        valuep = new AstMulD{flp, valuep, tsfp};
        valuep = new AstRToIRoundS{flp, valuep};
        valuep->dtypeSetBitSized(64, VSigning::UNSIGNED);
    } else {
        valuep->dtypeSetBitSized(64, VSigning::UNSIGNED);
        const uint64_t timescaleFactorU = static_cast<uint64_t>(timescaleFactorD);
        AstConst* const tsfp = new AstConst{flp, AstConst::Unsized64{}, timescaleFactorU};
        valuep = new AstMul{flp, valuep, tsfp};
    }
    return V3Const::constifyEdit(valuep);  // Simplify
}

void V3Timing::timingAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    {
        const VNUser1InUse m_user1InUse;
        const VNUser2InUse m_user2InUse;
        { TimingSuspendableVisitor{nodep}; }
        if (v3Global.usesTiming()) TimingControlVisitor{nodep};
    }
    V3Global::dumpCheckGlobalTree("timing", 0, dumpTreeEitherLevel() >= 3);
}
