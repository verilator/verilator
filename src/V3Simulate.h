// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Simulate code to determine output values/variables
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
// void example_usage() {
//      SimulateVisitor simvis{false, false};
//      simvis.clear();
//      // Set all inputs to the constant
//      for (deque<AstVarScope*>::iterator it = m_inVarps.begin(); it!=m_inVarps.end(); ++it) {
//          simvis.newValue(invscp, #);
//      }
//      // Simulate
//      simvis.main(nodep);
//      // Read outputs
//      for (deque<AstVarScope*>::iterator it = m_outVarps.begin(); it!=m_outVarps.end(); ++it) {
//          AstConst* outconstp = simvis.fetchOutNumberNull(outvscp);
//
//*************************************************************************

#ifndef VERILATOR_V3SIMULATE_H_
#define VERILATOR_V3SIMULATE_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3Const.h"
#include "V3Error.h"
#include "V3Task.h"
#include "V3VNUserAllocator.h"
#include "V3Width.h"

#include <deque>
#include <set>
#include <sstream>
#include <stack>
#include <string>
#include <unordered_map>
#include <vector>

//============================================================================

//######################################################################
// Simulate class functions

class SimStackNode final {
public:
    // MEMBERS
    AstFuncRef* const m_funcp;  // Function call being simulated
    V3TaskConnects* const m_tconnectsp;  // Connections of the call's arguments
    // CONSTRUCTORS
    SimStackNode(AstFuncRef* funcp, V3TaskConnects* tconnectsp)
        : m_funcp{funcp}
        , m_tconnectsp{tconnectsp} {}
    ~SimStackNode() = default;
};

class SimulateVisitor VL_NOT_FINAL : public VNVisitorConst {
    // Simulate a node tree, returning value of variables
    // Two major operating modes:
    //   Test the tree to see if it is conformant
    //   Given a set of input values, find the output values
    // Both are done in this same visitor to reduce risk; if a visitor
    // is missing, we will not apply the optimization, rather then bomb.

private:
    // CONSTANTS
    static constexpr int CALL_STACK_MAX = 100;

    // NODE STATE
    // Cleared on each always/assignw
    const VNUser1InUse m_inuser1;

    // AstNode::user1p()     -> See AuxAstVar via m_varAux

    enum VarUsage : uint8_t { VU_NONE = 0, VU_LV = 1, VU_RV = 2, VU_LVDLY = 4 };

    struct AuxVariable final {
        // Checking:
        //  Set true to indicate tracking as lvalue/rvalue
        uint8_t usage = VU_NONE;
        // Simulating:
        //  Output value of variable (delayed assignments)
        AstNodeExpr* outValuep = nullptr;
        //  Input value of variable or node (and output for non-delayed assignments)
        AstNodeExpr* valuep = nullptr;
    };

    VNUser1Allocator<AstNode, AuxVariable> m_varAux;

    // We want to re-use allocated constants across calls to clear(), but we want to be able
    // to 'clear()' fast, so we use a generation number based allocator.
    struct ConstAllocator final {
        size_t m_generation = 0;  // Generation as of last clear(); invalidates m_nextFree cheaply
        size_t m_nextFree = 0;  // Index of the next unused constant in m_constps
        std::deque<AstConst*> m_constps;  // Pool of allocated constants, reused across generations
        AstConst* allocate(size_t currentGeneration, AstNode* nodep) {
            if (m_generation != currentGeneration) {
                m_generation = currentGeneration;
                m_nextFree = 0;
            }
            UASSERT_OBJ(m_nextFree <= m_constps.size(), nodep, "Should only allocate at end");
            if (m_nextFree == m_constps.size()) {
                m_constps.push_back(
                    new AstConst{nodep->fileline(), AstConst::DTyped{}, nodep->dtypep()});
            }
            AstConst* const constp = m_constps[m_nextFree++];
            constp->num().nodep(nodep);
            return constp;
        }

        ~ConstAllocator() {
            for (AstConst* const constp : m_constps) VL_DO_DANGLING(delete constp, constp);
        }
    };

    // STATE
    // Major mode
    bool m_checkOnly;  ///< Checking only (no simulation) mode
    bool m_scoped;  ///< Running with AstVarScopes instead of AstVars
    bool m_params;  ///< Doing parameter propagation
    // Checking:
    string m_whyNotOptimizable;  ///< String explaining why not optimizable or nullptr to optimize
    AstNode* m_whyNotNodep;  ///< First node not optimizable
    bool m_anyAssignDly;  ///< True if found a delayed assignment
    bool m_anyAssignComb;  ///< True if found a non-delayed assignment
    bool m_inDlyAssign;  ///< Under delayed assignment
    bool m_isImpure;  // Not pure
    bool m_isCoverage;  // Has coverage
    uint64_t m_instrCount;  ///< Number of nodes
    int m_dataCount;  ///< Bytes of data
    int m_recurseCount = 0;  // Now deep in current recursion
    AstNode* m_jumptargetp = nullptr;  // AstJumpBlock/AstLoop we are branching over
    // Simulating:
    // Allocators for constants of various data types
    std::unordered_map<const AstNodeDType*, ConstAllocator> m_constps;
    size_t m_constGeneration = 0;
    std::vector<SimStackNode*> m_callStack;  // Call stack for verbose error messages

    // Cleanup
    // V3Numbers that represents strings are a bit special and the API for
    // V3Number does not allow changing them.
    std::vector<AstNode*> m_reclaimValuesp;  // List of allocated string numbers

    // Note level 8&9 include debugging each simulation value
    VL_DEFINE_DEBUG_FUNCTIONS;

    // Potentially very slow, intended for debugging
    string prettyNumber(const V3Number* nump, const AstNodeDType* dtypep) {
        if (const AstRefDType* const refdtypep = VN_CAST(dtypep, RefDType)) {  //
            dtypep = refdtypep->skipRefp();
        }
        if (const AstNodeUOrStructDType* const stp = VN_CAST(dtypep, NodeUOrStructDType)) {
            if (stp->packed()) {
                std::ostringstream out;
                out << "'{";
                for (AstMemberDType* const itemp : stp->memberspList()) {
                    const int width = itemp->width();
                    const int lsb = itemp->lsb();
                    const int msb = lsb + width - 1;
                    V3Number fieldNum{nump, width};
                    fieldNum.opSel(*nump, msb, lsb);
                    out << itemp->name() << ": ";
                    if (const AstNodeDType* const childTypep = itemp->subDTypep()) {
                        out << prettyNumber(&fieldNum, childTypep);
                    } else {
                        out << fieldNum;
                    }
                    if (itemp->nextp()) out << ", ";
                }
                out << "}";
                return out.str();
            }
        } else if (const AstPackArrayDType* const arrayp = VN_CAST(dtypep, PackArrayDType)) {
            if (const AstNodeDType* const childTypep = arrayp->subDTypep()) {
                std::ostringstream out;
                out << "[";
                const int arrayElements = arrayp->elementsConst();
                for (int element = 0; element < arrayElements; ++element) {
                    const int width = childTypep->width();
                    const int lsb = width * element;
                    const int msb = lsb + width - 1;
                    V3Number fieldNum{nump, width};
                    fieldNum.opSel(*nump, msb, lsb);
                    const int arrayElem = arrayp->lo() + element;
                    out << arrayElem << " = " << prettyNumber(&fieldNum, childTypep);
                    if (element < arrayElements - 1) out << ", ";
                }
                out << "]";
                return out.str();
            }
        }
        return nump->ascii();
    }

    // Checking METHODS
public:
    /// Call other-this function on all new *non-constant* var references
    virtual void varRefCb(AstVarRef* nodep) {}

    void clearOptimizable(AstNode* nodep /*null ok*/, const string& why) {
        //  Something bad found.  optimizable() will return false,
        //  and fetchConst should not be called or it may assert.
        if (!m_whyNotNodep) {
            m_whyNotNodep = nodep;
            if (debug() >= 5) {  // LCOV_EXCL_START
                UINFO_PREFIX("Clear optimizable: " << why);
                if (nodep) std::cout << ": " << nodep;
                std::cout << '\n';
            }  // LCOV_EXCL_STOP
            m_whyNotOptimizable = why;
            std::ostringstream stack;
            int n = 0;
            for (const auto& callstack : vlstd::reverse_view(m_callStack)) {
                const AstFuncRef* const funcp = callstack->m_funcp;
                stack << "\n        " << funcp->fileline() << "... Called from '"
                      << funcp->prettyName() << "()' with parameters:";
                V3TaskConnects* tconnectsp = callstack->m_tconnectsp;
                for (V3TaskConnects::iterator conIt = tconnectsp->begin();
                     conIt != tconnectsp->end(); ++conIt) {
                    const AstVar* const portp = conIt->first;
                    AstNodeExpr* const pinp = conIt->second->exprp();
                    const AstNodeDType* const dtypep = pinp->dtypep();
                    if (AstConst* const valp = fetchConstNull(pinp)) {
                        stack << "\n           " << portp->prettyName() << " = "
                              << prettyNumber(&valp->num(), dtypep);
                    } else if (AstNodeExpr* const valuep = fetchValueNull(pinp)) {
                        stack << "\n           " << portp->prettyName() << " = "
                              << toStringRecurse(valuep);
                    }
                }
                if (++n > CALL_STACK_MAX) {
                    stack << "\n           ... stack truncated";
                    break;
                }
            }
            m_whyNotOptimizable += stack.str();
        }
    }
    bool optimizable() const { return m_whyNotNodep == nullptr; }
    string whyNotMessage() const { return m_whyNotOptimizable; }
    AstNode* whyNotNodep() const { return m_whyNotNodep; }

    bool isAssignDly() const { return m_anyAssignDly; }
    bool isImpure() const { return m_isImpure; }
    bool isCoverage() const { return m_isCoverage; }
    uint64_t instrCount() const { return m_instrCount; }
    int dataCount() const { return m_dataCount; }

    // Simulation METHODS
private:
    AstConst* allocConst(AstNode* nodep) {
        // Allocate a constant with this dtype. Reuse them across a 'clear()' call for efficiency.
        return m_constps[nodep->dtypep()].allocate(m_constGeneration, nodep);
    }

public:
    static void assignValueNumber(AstNode* nodep, V3Number& out, const V3Number& value) {
        out.opAssign(value);
        if (VN_IS(nodep, Var) || VN_IS(nodep, VarScope)) {
            out.opCleanTwoStateNumber(nodep->dtypep());
        }
    }
    static void cleanTwoStateValue(AstNodeExpr* const valuep, AstNodeDType* const dtypep) {
        if (AstConst* const constp = VN_CAST(valuep, Const)) {
            constp->num().opCleanTwoStateNumber(dtypep->skipRefp());
        } else if (AstConsArray* const arrayp = VN_CAST(valuep, ConsArray)) {
            AstNodeDType* const subDTypep
                = VN_AS(dtypep->skipRefp(), UnpackArrayDType)->subDTypep();
            if (arrayp->defaultp()) cleanTwoStateValue(arrayp->defaultp(), subDTypep);
            for (AstConsArrayItem* itemp = arrayp->itemsp(); itemp;
                 itemp = VN_AS(itemp->nextp(), ConsArrayItem)) {
                cleanTwoStateValue(itemp->valuep(), subDTypep);
            }
        } else if (AstConsStruct* const structp = VN_CAST(valuep, ConsStruct)) {
            for (AstConsStructItem* const itemp : structp->itemspList()) {
                cleanTwoStateValue(itemp->valuep(), itemp->memberp()->subDTypep());
            }
        }
    }
    static AstNodeExpr* defaultOf(FileLine* const flp, AstNodeDType* const dtypep) {
        AstNodeDType* const dtypeSkippedp = dtypep->skipRefp();
        if (const AstBasicDType* const basicp = VN_CAST(dtypeSkippedp, BasicDType)) {
            if (basicp->isIntegralOrPacked()) {
                AstConst* const constp = new AstConst{flp, AstConst::DTyped{}, dtypep};
                if (basicp->isZeroInit()) {
                    constp->num().setAllBits0();
                } else {
                    constp->num().setAllBitsX();
                }
                constp->dtypep(dtypep);
                return constp;
            }
            if (basicp->isDouble()) {
                AstConst* const constp = new AstConst{flp, AstConst::DTyped{}, dtypep};
                constp->num().setDouble(0.0);
                constp->dtypep(dtypep);
                return constp;
            }
            if (basicp->isString()) {
                AstConst* const constp = new AstConst{flp, AstConst::String{}, ""};
                constp->dtypep(dtypep);
                return constp;
            }
            switch (basicp->keyword()) {
            case VBasicDTypeKwd::EVENT:
            case VBasicDTypeKwd::CHANDLE:
            case VBasicDTypeKwd::NULLTYPE: {
                AstConst* const constp = new AstConst{flp, AstConst::Null{}};
                constp->dtypep(dtypep);
                return constp;
            }
            default: flp->v3fatalSrc("Unhandled dtype keyword: " << basicp->keyword());
            }
        }
        if (const AstPackArrayDType* const packArrayDTypep
            = VN_CAST(dtypeSkippedp, PackArrayDType)) {
            AstConst* const constp = new AstConst{flp, AstConst::DTyped{}, dtypep};
            if (packArrayDTypep->basicp()->isZeroInit()) {
                constp->num().setAllBits0();
            } else {
                constp->num().setAllBitsX();
            }
            constp->dtypep(dtypep);
            return constp;
        }
        if (const AstUnpackArrayDType* const unpackedArrayDtypep
            = VN_CAST(dtypeSkippedp, UnpackArrayDType)) {
            if (AstNodeExpr* const defaultp = defaultOf(flp, unpackedArrayDtypep->subDTypep())) {
                AstConsArray* const arrayp = new AstConsArray{flp, dtypep, defaultp};
                arrayp->dtypep(dtypep);
                return arrayp;
            }
            return nullptr;
        }
        if (VN_IS(dtypeSkippedp, DynArrayDType)) {
            AstConsDynArray* const dynArrayp = new AstConsDynArray{flp};
            dynArrayp->dtypep(dtypep);
            return dynArrayp;
        }
        if (VN_IS(dtypeSkippedp, QueueDType)) {
            AstConsQueue* const queuep = new AstConsQueue{flp};
            queuep->dtypep(dtypep);
            return queuep;
        }
        if (AstAssocArrayDType* const assocArrayDTypep = VN_CAST(dtypeSkippedp, AssocArrayDType)) {
            if (AstNodeExpr* const defaultp = defaultOf(flp, assocArrayDTypep->subDTypep())) {
                AstConsAssoc* const assocArrayp = new AstConsAssoc{flp, defaultp};
                assocArrayp->dtypep(dtypep);
                return assocArrayp;
            }
            return nullptr;
        }
        if (const AstWildcardArrayDType* const wildCardArrayDTypep
            = VN_CAST(dtypeSkippedp, WildcardArrayDType)) {
            if (AstNodeExpr* const defaultp = defaultOf(flp, wildCardArrayDTypep->subDTypep())) {
                AstConsWildcard* const assocArrayp = new AstConsWildcard{flp, defaultp};
                assocArrayp->dtypep(dtypep);
                return assocArrayp;
            }
            return nullptr;
        }
        if (AstStructDType* const structDTypep = VN_CAST(dtypeSkippedp, StructDType)) {
            if (structDTypep->packed()) {
                AstConst* const constp
                    = new AstConst{flp, AstConst::DTyped{}, structDTypep->basicp()};
                if (structDTypep->isFourstate()) {
                    constp->num().setAllBitsX();
                } else {
                    constp->num().setAllBits0();
                }
                constp->dtypep(dtypep);
                return constp;
            }
            AstConsStruct* const structp = new AstConsStruct{flp, structDTypep};
            for (AstMemberDType* const memberDTypep : structDTypep->memberspList()) {
                if (AstNodeExpr* const defaultp
                    = memberDTypep->valuep()
                          ? VN_AS(memberDTypep->valuep(), NodeExpr)->cloneTreePure(false)
                          : defaultOf(flp, memberDTypep->subDTypep())) {
                    structp->addItemsp(new AstConsStructItem{flp, memberDTypep, defaultp});
                } else {
                    VL_DO_DANGLING(structp->deleteTree(), structp);
                    return nullptr;
                }
            }
            structp->dtypep(dtypep);
            return structp;
        }
        if (const AstUnionDType* const unionDType = VN_CAST(dtypeSkippedp, UnionDType)) {
            if (unionDType->packed()) {
                AstNodeExpr* const resultp = defaultOf(flp, unionDType->basicp());
                resultp->dtypep(dtypep);
                return resultp;
            }
        }
        return nullptr;
    }
    static VBoolOrUnknown isMatch(const AstNodeExpr* const lhsp, const AstNodeExpr* const rhsp) {
        // IEEE 1800-2023 11.4.11 considers the values matching only when logical equality is 1.
        if (const AstConst* const lconstp = VN_CAST(lhsp, Const)) {
            const AstConst* const rconstp = VN_CAST(rhsp, Const);
            if (!rconstp) return VBoolOrUnknown::BU_FALSE;
            V3Number result{&lconstp->num()};
            result.opEq(lconstp->num(), rconstp->num());
            return result.isEqOne() ? VBoolOrUnknown::BU_TRUE : VBoolOrUnknown::BU_FALSE;
        }
        if (const AstConsArray* const larrayp = VN_CAST(lhsp, ConsArray)) {
            const AstConsArray* const rarrayp = VN_CAST(rhsp, ConsArray);
            if (!rarrayp) return VBoolOrUnknown::BU_FALSE;
            const AstUnpackArrayDType* const dtypep
                = VN_AS(larrayp->dtypep()->skipRefp(), UnpackArrayDType);
            for (int index = 0; index < dtypep->elementsConst(); ++index) {
                const VBoolOrUnknown match
                    = isMatch(larrayp->valuep(index), rarrayp->valuep(index));
                if (!match.trueKnown()) return match;
            }
            return VBoolOrUnknown::BU_TRUE;
        }
        if (const AstConsStruct* const lstructp = VN_CAST(lhsp, ConsStruct)) {
            const AstConsStruct* const rstructp = VN_CAST(rhsp, ConsStruct);
            if (!rstructp) return VBoolOrUnknown::BU_FALSE;
            const AstConsStructItem* ritemp = rstructp->itemsp();
            for (const AstConsStructItem* const litemp : lstructp->itemspList()) {
                if (!ritemp) return VBoolOrUnknown::BU_FALSE;
                const VBoolOrUnknown match = isMatch(litemp->valuep(), ritemp->valuep());
                if (!match.trueKnown()) return match;
                ritemp = VN_AS(ritemp->nextp(), ConsStructItem);
            }
            return ritemp ? VBoolOrUnknown::BU_FALSE : VBoolOrUnknown::BU_TRUE;
        }
        if (const AstConsQueue* const lqueuep = VN_CAST(lhsp, ConsQueue)) {
            const AstConsQueue* const rqueuep = VN_CAST(rhsp, ConsQueue);
            if (!rqueuep) return VBoolOrUnknown::BU_FALSE;
            const AstConsQueueItem* ritemp = rqueuep->itemsp();
            for (const AstConsQueueItem* const litemp : lqueuep->itemspList()) {
                if (!ritemp) return VBoolOrUnknown::BU_FALSE;
                const VBoolOrUnknown match = isMatch(litemp->valuep(), ritemp->valuep());
                if (!match.trueKnown()) return match;
                ritemp = VN_AS(ritemp->nextp(), ConsQueueItem);
            }
            return ritemp ? VBoolOrUnknown::BU_FALSE : VBoolOrUnknown::BU_TRUE;
        }
        if (const AstConsDynArray* const larrayp = VN_CAST(lhsp, ConsDynArray)) {
            const AstConsDynArray* const rarrayp = VN_CAST(rhsp, ConsDynArray);
            if (!rarrayp) return VBoolOrUnknown::BU_FALSE;
            const AstConsDynArrayItem* ritemp = rarrayp->itemsp();
            for (const AstConsDynArrayItem* const litemp : larrayp->itemspList()) {
                if (!ritemp) return VBoolOrUnknown::BU_FALSE;
                const VBoolOrUnknown match = isMatch(litemp->valuep(), ritemp->valuep());
                if (!match.trueKnown()) return match;
                ritemp = VN_AS(ritemp->nextp(), ConsDynArrayItem);
            }
            return ritemp ? VBoolOrUnknown::BU_FALSE : VBoolOrUnknown::BU_TRUE;
        }
        return VBoolOrUnknown::BU_UNKNOWN;
    }
    static AstNodeExpr* conditionalMerge(FileLine* const fl, const V3Number& cond,
                                         AstNodeExpr* const thenp, const AstNodeExpr* const elsep,
                                         AstNodeDType* const dtypep) {
        AstNodeDType* const skippedDTypep = dtypep->skipRefp();
        if (skippedDTypep->isIntegralOrPacked()) {
            const AstConst* const thenConstp = VN_CAST(thenp, Const);
            const AstConst* const elseConstp = VN_CAST(elsep, Const);
            if (!thenConstp || !elseConstp) return nullptr;
            V3Number result{thenConstp->num()};
            result.opCond(cond, thenConstp->num(), elseConstp->num());
            AstConst* const constp = new AstConst{fl, result};
            constp->dtypep(dtypep);
            return constp;
        }
        if (const AstUnpackArrayDType* const arrayDTypep
            = VN_CAST(skippedDTypep, UnpackArrayDType)) {
            const AstConsArray* const thenArrayp = VN_CAST(thenp, ConsArray);
            const AstConsArray* const elseArrayp = VN_CAST(elsep, ConsArray);
            if (!thenArrayp || !elseArrayp) return nullptr;
            AstConsArray* const resultp = new AstConsArray{fl, dtypep};
            for (int index = 0; index < arrayDTypep->elementsConst(); ++index) {
                AstNodeExpr* const thenValuep = thenArrayp->valuep(index);
                switch (isMatch(thenValuep, elseArrayp->valuep(index))) {
                case VBoolOrUnknown::BU_FALSE:
                    resultp->valuep(index, defaultOf(fl, arrayDTypep->subDTypep()));
                    break;
                case VBoolOrUnknown::BU_TRUE:
                    resultp->valuep(index, thenValuep->cloneTreePure(false));
                    break;
                default:
                    VL_DO_DANGLING(resultp->deleteTree(), resultp);
                    return defaultOf(fl, dtypep);
                }
            }
            resultp->dtypep(dtypep);
            return resultp;
        }
        if (const AstQueueDType* const queueDTypep = VN_CAST(skippedDTypep, QueueDType)) {
            const AstConsQueue* const thenArrayp = VN_CAST(thenp, ConsQueue);
            const AstConsQueue* const elseArrayp = VN_CAST(elsep, ConsQueue);
            if (!thenArrayp || !elseArrayp) return nullptr;
            AstConsQueue* const resultp = new AstConsQueue{fl};
            AstConsQueueItem* elseItemp = elseArrayp->itemsp();
            for (AstConsQueueItem* const thenItemp : thenArrayp->itemspList()) {
                if (!elseItemp) {
                    VL_DO_DANGLING(resultp->deleteTree(), resultp);
                    return defaultOf(fl, dtypep);
                }
                switch (isMatch(thenItemp->valuep(), elseItemp->valuep())) {
                case VBoolOrUnknown::BU_FALSE:
                    resultp->addItemsp(
                        new AstConsQueueItem{fl, defaultOf(fl, queueDTypep->subDTypep())});
                    break;
                case VBoolOrUnknown::BU_TRUE:
                    resultp->addItemsp(thenItemp->cloneTreePure(false));
                    break;
                default:
                    VL_DO_DANGLING(resultp->deleteTree(), resultp);
                    return defaultOf(fl, dtypep);
                }
                elseItemp = VN_AS(elseItemp->nextp(), ConsQueueItem);
            }
            if (elseItemp) {
                VL_DO_DANGLING(resultp->deleteTree(), resultp);
                return defaultOf(fl, dtypep);
            }
            resultp->dtypep(dtypep);
            return resultp;
        }
        if (const AstDynArrayDType* const dynArrayDTypep = VN_CAST(skippedDTypep, DynArrayDType)) {
            const AstConsDynArray* const thenArrayp = VN_CAST(thenp, ConsDynArray);
            const AstConsDynArray* const elseArrayp = VN_CAST(elsep, ConsDynArray);
            if (!thenArrayp || !elseArrayp) return nullptr;
            AstConsDynArray* const resultp = new AstConsDynArray{fl};
            AstConsDynArrayItem* elseItemp = elseArrayp->itemsp();
            for (AstConsDynArrayItem* const thenItemp : thenArrayp->itemspList()) {
                if (!elseItemp) {
                    VL_DO_DANGLING(resultp->deleteTree(), resultp);
                    return defaultOf(fl, dtypep);
                }
                switch (isMatch(thenItemp->valuep(), elseItemp->valuep())) {
                case VBoolOrUnknown::BU_FALSE:
                    resultp->addItemsp(
                        new AstConsDynArrayItem{fl, defaultOf(fl, dynArrayDTypep->subDTypep())});
                    break;
                case VBoolOrUnknown::BU_TRUE:
                    resultp->addItemsp(thenItemp->cloneTreePure(false));
                    break;
                default:
                    VL_DO_DANGLING(resultp->deleteTree(), resultp);
                    return defaultOf(fl, dtypep);
                }
                elseItemp = VN_AS(elseItemp->nextp(), ConsDynArrayItem);
            }
            if (elseItemp) {
                VL_DO_DANGLING(resultp->deleteTree(), resultp);
                return defaultOf(fl, dtypep);
            }
            resultp->dtypep(dtypep);
            return resultp;
        }
        // Check this at the end because if `thenp` and `elsep` are matching and they fall into one
        // of above `if`'s the result will be the same as it would be here. But if they don't match
        // at the last element the recursive check would be preformed twice
        if (isMatch(thenp, elsep).trueKnown()) {
            AstNodeExpr* const resultp = thenp->cloneTreePure(false);
            resultp->dtypep(dtypep);
            return resultp;
        }
        return defaultOf(fl, dtypep);
    }
    void newValue(AstNode* nodep, const AstNodeExpr* valuep) {
        if (const AstConst* const constp = VN_CAST(valuep, Const)) {
            assignValueNumber(nodep, newConst(nodep)->num(), constp->num());
            UINFO(9, "     new val " << valuep->name() << " on " << nodep);
        } else if (fetchValueNull(nodep) != valuep) {
            // const_cast, as clonep() is set on valuep, but nothing should care
            AstNodeExpr* const newp = newTrackedClone(const_cast<AstNodeExpr*>(valuep));
            if (VN_IS(nodep, Var) || VN_IS(nodep, VarScope)) {
                cleanTwoStateValue(newp, nodep->dtypep());
            }
            setValue(nodep, newp);
        }
    }
    void newOutValue(AstNode* nodep, const AstNodeExpr* valuep) {
        if (const AstConst* const constp = VN_CAST(valuep, Const)) {
            assignValueNumber(nodep, newOutConst(nodep)->num(), constp->num());
            UINFO(9, "     new oval " << valuep->name() << " on " << nodep);
        } else if (fetchOutValueNull(nodep) != valuep) {
            // const_cast, as clonep() is set on valuep, but nothing should care
            AstNodeExpr* const newp = newTrackedClone(const_cast<AstNodeExpr*>(valuep));
            if (VN_IS(nodep, Var) || VN_IS(nodep, VarScope)) {
                cleanTwoStateValue(newp, nodep->dtypep());
            }
            setOutValue(nodep, newp);
        }
    }

private:
    AstNodeExpr* newTrackedClone(AstNodeExpr* nodep) {
        AstNodeExpr* const newp = nodep->cloneTree(false);
        m_reclaimValuesp.push_back(newp);
        return newp;
    }
    AstConst* newConst(AstNode* nodep) {
        // Set a constant value for this node
        if (!VN_IS(m_varAux(nodep).valuep, Const)) {
            AstConst* const constp = allocConst(nodep);
            m_varAux(nodep).valuep = constp;
            return constp;
        }
        return fetchConst(nodep);
    }
    AstConst* newOutConst(AstNode* nodep) {
        // Set a var-output constant value for this node
        if (!VN_IS(m_varAux(nodep).outValuep, Const)) {
            AstConst* const constp = allocConst(nodep);
            m_varAux(nodep).outValuep = constp;
            return constp;
        }
        return fetchOutConst(nodep);
    }

public:
    AstNodeExpr* fetchValueNull(AstNode* nodep) { return m_varAux(nodep).valuep; }

private:
    AstNodeExpr* fetchOutValueNull(AstNode* nodep) { return m_varAux(nodep).outValuep; }
    AstConst* fetchConstNull(AstNode* nodep) { return VN_CAST(fetchValueNull(nodep), Const); }
    AstConst* fetchOutConstNull(AstNode* nodep) {
        return VN_CAST(fetchOutValueNull(nodep), Const);
    }
    AstNodeExpr* fetchValue(AstNode* nodep) {
        AstNodeExpr* const valuep = fetchValueNull(nodep);
        UASSERT_OBJ(valuep, nodep, "No value found for node.");
        // UINFO(9, "     fetch val " << *valuep << " on " << nodep);
        return valuep;
    }
    AstConst* fetchConst(AstNode* nodep) {
        AstConst* const constp = fetchConstNull(nodep);
        UASSERT_OBJ(constp, nodep, "No value found for node.");
        // UINFO(9, "     fetch num " << *constp << " on " << nodep);
        return constp;
    }
    AstConst* fetchOutConst(AstNode* nodep) {
        AstConst* const constp = fetchOutConstNull(nodep);
        UASSERT_OBJ(constp, nodep, "No value found for node.");
        return constp;
    }

public:
    V3Number* fetchNumberNull(AstNode* nodep) {
        AstConst* const constp = fetchConstNull(nodep);
        if (constp) return &constp->num();
        return nullptr;
    }
    V3Number* fetchOutNumberNull(AstNode* nodep) {
        AstConst* const constp = fetchOutConstNull(nodep);
        if (constp) return &constp->num();
        return nullptr;
    }

private:
    void setValue(AstNode* nodep, AstNodeExpr* valuep) {
        UASSERT_OBJ(valuep, nodep, "Simulate setting null value");
        UINFO(9, "     set val " << valuep->name() << " on " << nodep);
        m_varAux(nodep).valuep = valuep;
    }
    void setOutValue(AstNode* nodep, AstNodeExpr* valuep) {
        UASSERT_OBJ(valuep, nodep, "Simulate setting null value");
        UINFO(9, "     set oval " << valuep->name() << " on " << nodep);
        m_varAux(nodep).outValuep = valuep;
    }

    void checkNodeInfo(AstNode* nodep, bool ignorePredict = false) {
        if (m_checkOnly) {
            m_instrCount += nodep->instrCount();
            m_dataCount += nodep->width();
        }
        if (!ignorePredict && !nodep->isPredictOptimizable()) {
            // UINFO(9, "     !predictopt " << nodep);
            clearOptimizable(nodep, "Isn't predictable");
        }
        if (!nodep->isPure()) m_isImpure = true;
    }

    void knownBadNodeType(AstNode* nodep) {
        // Call for node types we know we can't handle
        if (jumpingOver()) return;
        checkNodeInfo(nodep);
        if (optimizable()) {
            clearOptimizable(nodep, "Known unhandled node type "s + nodep->typeName());
        }
    }
    void badNodeType(AstNode* nodep) {
        // Call for default node types, or other node types we don't know how to handle
        checkNodeInfo(nodep);
        if (optimizable()) {
            // Hmm, what is this then?
            // In production code, we'll just not optimize.  It should be fixed though.
            clearOptimizable(nodep,
                             "Unknown node type, perhaps missing visitor in SimulateVisitor");
#ifdef VL_DEBUG
            static std::set<VNType> s_typePrinted;
            const auto pair = s_typePrinted.emplace(nodep->type());
            if (pair.second)
                UINFO(0, "Unknown node type in SimulateVisitor: " << nodep->prettyTypeNameQ());
#endif
        }
    }

    AstNode* varOrScope(AstVarRef* nodep) const {
        AstNode* vscp;
        if (m_scoped) {
            vscp = nodep->varScopep();
        } else {
            vscp = nodep->varp();
        }
        UASSERT_OBJ(vscp, nodep, "Not linked");
        return vscp;
    }

    // True if current node might be jumped over - all visitors must call this up front
    bool jumpingOver() const { return m_jumptargetp; }
    void assignOutValue(const AstNodeAssign* nodep, AstNode* vscp, const AstNodeExpr* valuep) {
        if (VN_IS(nodep, AssignDly)) {
            // Don't do setValue, as value isn't yet visible to following statements
            newOutValue(vscp, valuep);
        } else {
            newValue(vscp, valuep);
            setOutValue(vscp, fetchValue(vscp));
        }
    }

    string toStringRecurse(AstNodeExpr* valuep) {
        // Return string representation of a value, or clearOptimizable
        if (const AstConst* const avaluep = VN_CAST(valuep, Const)) {
            return "'h"s + avaluep->num().displayed(valuep, "%0x");
        }
        if (const AstConsArray* const avaluep = VN_CAST(valuep, ConsArray)) {
            string result = "'{";
            string comma;
            const AstUnpackArrayDType* const dtypep
                = VN_AS(valuep->dtypep()->skipRefp(), UnpackArrayDType);
            for (int n = 0; n < dtypep->elementsConst(); ++n) {
                result += comma + toStringRecurse(avaluep->valuep(n));
                comma = ", ";
            }
            result += "}";
            return result;
        }
        if (const AstConsStruct* const avaluep = VN_CAST(valuep, ConsStruct)) {
            string result = "'{";
            string comma;
            for (const AstConsStructItem* const itemp : avaluep->itemspList()) {
                result
                    += comma + itemp->memberp()->name() + ":" + toStringRecurse(itemp->valuep());
                comma = ", ";
            }
            result += "}";
            return result;
        }
        clearOptimizable(valuep, "Cannot convert to string");  // LCOV_EXCL_LINE
        return "";
    }

    void initVar(AstVar* nodep) {
        if (AstNodeExpr* const valuep = defaultOf(nodep->fileline(), nodep->dtypep())) {
            newValue(nodep, valuep);
            VL_DO_DANGLING(valuep->deleteTree(), valuep);
        }
    }

    // VISITORS
    void visit(AstAlways* nodep) override {
        if (jumpingOver()) return;
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstSenTree* nodep) override {
        // Sensitivities aren't inputs per se; we'll keep our tree under the same sens.
    }
    void visit(AstVarRef* nodep) override {
        if (jumpingOver()) return;
        if (!optimizable()) return;  // Accelerate
        UASSERT_OBJ(nodep->varp(), nodep, "Unlinked");
        iterateChildrenConst(nodep->varp());
        AstNode* const vscp = varOrScope(nodep);

        // We can't have non-delayed assignments with same value on LHS and RHS
        // as we don't figure out variable ordering.
        // Delayed is OK though, as we'll decode the next state separately.
        if (!VN_IS(nodep->varp()->dtypeSkipRefp(), BasicDType)
            && !VN_IS(nodep->varp()->dtypeSkipRefp(), PackArrayDType)
            && !VN_IS(nodep->varp()->dtypeSkipRefp(), UnpackArrayDType)
            && !VN_IS(nodep->varp()->dtypeSkipRefp(), NodeUOrStructDType))
            clearOptimizable(nodep, "Array references/not basic");
        if (nodep->access().isWriteOrRW()) {
            if (m_inDlyAssign) {
                if (!(m_varAux(vscp).usage & VU_LVDLY)) {
                    m_varAux(vscp).usage |= VU_LVDLY;
                    if (m_checkOnly) varRefCb(nodep);
                }
            } else {  // nondly asn
                if (!(m_varAux(vscp).usage & VU_LV)) {
                    if (!m_params && (m_varAux(vscp).usage & VU_RV)) {
                        clearOptimizable(nodep, "Var read & write");
                    }
                    m_varAux(vscp).usage |= VarUsage::VU_LV;
                    if (m_checkOnly) varRefCb(nodep);
                }
            }
        }
        if (nodep->access().isReadOrRW()) {
            if (!(m_varAux(vscp).usage & VU_RV)) {
                if (!m_params && (m_varAux(vscp).usage & VU_LV)) {
                    clearOptimizable(nodep, "Var write & read");
                }
                m_varAux(vscp).usage |= VU_RV;
                const bool varIsConst = (nodep->varp()->isConst() || nodep->varp()->isParam())
                                        && nodep->varp()->valuep();
                const AstNodeExpr* const valuep
                    = varIsConst ? fetchValueNull(nodep->varp()->valuep()) : nullptr;
                // Propagate PARAM constants for constant function analysis
                if (varIsConst && valuep) {
                    if (!m_checkOnly && optimizable()) newValue(vscp, valuep);
                } else {
                    if (m_checkOnly) varRefCb(nodep);
                }
            }
        }
        if (m_checkOnly || !optimizable()) return;  // Not simulating
        UASSERT_OBJ(nodep->access().isReadOnly(), nodep,
                    "LHS varref should be handled in AstAssign visitor.");
        {
            // Return simulation value - copy by reference instead of value for speed
            AstNodeExpr* valuep = fetchValueNull(vscp);
            if (!valuep) {
                if (m_params) {
                    clearOptimizable(
                        nodep, "Language violation: reference to non-function-local variable");
                } else {
                    nodep->v3fatalSrc(
                        "Variable value should have been set before any visitor called.");
                }
                valuep = allocConst(nodep);  // Any value; just so recover from error
            }
            setValue(nodep, valuep);
        }
    }
    void visit(AstVarXRef* nodep) override {
        if (jumpingOver()) return;
        if (m_scoped) {
            badNodeType(nodep);
            return;
        }
        clearOptimizable(nodep, "Language violation: Dotted hierarchical references not "
                                "allowed in constant functions");
    }
    void visit(AstNodeFTask* nodep) override {
        if (jumpingOver()) return;
        if (!m_params) {
            badNodeType(nodep);
            return;
        }
        if (nodep->dpiImport()) {
            if (m_params) {
                nodep->v3error("Constant function may not be DPI import (IEEE 1800-2023 13.4.3)");
            }
            clearOptimizable(nodep, "DPI import functions aren't simulatable");
        }
        if (nodep->underGenerate()) {
            nodep->v3error(
                "Constant function may not be declared under generate (IEEE 1800-2023 13.4.3)");
            clearOptimizable(nodep, "Constant function called under generate");
        }
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialAutomaticStmt* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialStaticStmt* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialStatic* nodep) override {
        if (jumpingOver()) return;
        if (!m_params) {
            badNodeType(nodep);
            return;
        }
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstIf* nodep) override {
        if (jumpingOver()) return;
        UINFO(5, "   IF " << nodep);
        checkNodeInfo(nodep);
        if (m_checkOnly) {
            iterateChildrenConst(nodep);
        } else {
            iterateAndNextConstNull(nodep->condp());
            if (optimizable()) {
                V3Number cond{nodep, 1, 0};
                cond.opRedOr(fetchConst(nodep->condp())->num());
                if (cond.isEqOne()) {
                    iterateAndNextConstNull(nodep->thensp());
                } else {
                    iterateAndNextConstNull(nodep->elsesp());
                }
            }
        }
    }
    void visit(AstConst* nodep) override {
        checkNodeInfo(nodep);
        if (m_checkOnly || !optimizable()) return;
        newValue(nodep, nodep);
    }
    // An aggregate value is a tree of only AstConst, AstConsArray and AstConsStruct
    // nodes, so the value of an element or member is its subtree
    void visit(AstConsArray* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        AstConsArray* const valuep = new AstConsArray{
            nodep->fileline(), nodep->dtypep(),
            nodep->defaultp() ? fetchValue(nodep->defaultp())->cloneTree(false) : nullptr};
        for (const AstConsArrayItem* itemp = nodep->itemsp(); itemp;
             itemp = VN_AS(itemp->nextp(), ConsArrayItem)) {
            valuep->valuep(itemp->index(), fetchValue(itemp->valuep())->cloneTree(false));
        }
        m_reclaimValuesp.push_back(valuep);
        setValue(nodep, valuep);
    }
    void visit(AstConsStruct* nodep) override {
        if (!m_params) {
            badNodeType(nodep);
            return;
        }
        checkNodeInfo(nodep);
        for (AstConsStructItem* const itemp : nodep->itemspList()) {
            iterateConst(itemp->valuep());
        }
        if (m_checkOnly || !optimizable()) return;
        AstConsStruct* const valuep = new AstConsStruct{
            nodep->fileline(), VN_AS(nodep->dtypep()->skipRefp(), StructDType)};
        for (AstConsStructItem* const itemp : nodep->itemspList()) {
            valuep->addItemsp(
                new AstConsStructItem{itemp->fileline(), itemp->memberp(),
                                      fetchValue(itemp->valuep())->cloneTree(false)});
        }
        m_reclaimValuesp.push_back(valuep);
        setValue(nodep, valuep);
    }
    void visit(AstCvtUnpackToUnpack* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        // An array value is an AstConsArray, so V3Const folds the conversion
        AstNodeExpr* const cvtp = new AstCvtUnpackToUnpack{
            nodep->fileline(), fetchValue(nodep->fromp())->cloneTree(false), nodep->dtypep()};
        AstNodeExpr* const valuep = V3Const::constifyEdit(cvtp);
        m_reclaimValuesp.push_back(valuep);
        setValue(nodep, valuep);
    }
    void visit(AstConsArrayItem* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstEnumItemRef* nodep) override {
        checkNodeInfo(nodep);
        UASSERT_OBJ(nodep->itemp(), nodep, "Not linked");
        if (m_checkOnly || !optimizable()) return;
        AstNode* const valuep = nodep->itemp()->valuep();
        if (valuep) {
            iterateAndNextConstNull(valuep);
            if (!optimizable()) return;
            newValue(nodep, fetchValue(valuep));
        } else {
            clearOptimizable(nodep, "No value found for enum item");  // LCOV_EXCL_LINE
        }
    }
    void visit(AstNodeUniop* nodep) override {
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        nodep->numberOperate(newConst(nodep)->num(), fetchConst(nodep->lhsp())->num());
    }
    // Set resultr to whether the aggregate values are equal, like a logical and of comparing
    // each element or member. V3Width allows comparing only values of matching types, so the
    // values have the same shape, and an array value is of an unpacked array, as associative
    // and dynamic arrays and queues are not values here.
    void aggregateEqRecurse(V3Number& resultr, AstNode* nodep, bool caseEq, AstNodeExpr* lhsp,
                            AstNodeExpr* rhsp) {
        if (const AstConst* const lconstp = VN_CAST(lhsp, Const)) {
            const V3Number& lnum = lconstp->num();
            const V3Number& rnum = VN_AS(rhsp, Const)->num();
            V3Number eq{nodep, 1};
            if (lnum.isDouble()) {
                eq.opEqD(lnum, rnum);
            } else if (lnum.isString()) {
                eq.opEqN(lnum, rnum);
            } else if (caseEq) {
                eq.opCaseEq(lnum, rnum);
            } else {
                eq.opEq(lnum, rnum);
            }
            const V3Number prev = resultr;
            resultr.opLogAnd(prev, eq);
        } else if (const AstConsArray* const lconsp = VN_CAST(lhsp, ConsArray)) {
            const AstUnpackArrayDType* const dtypep
                = VN_AS(lhsp->dtypep()->skipRefp(), UnpackArrayDType);
            for (int n = 0; n < dtypep->elementsConst(); ++n) {
                aggregateEqRecurse(resultr, nodep, caseEq, lconsp->valuep(n),
                                   VN_AS(rhsp, ConsArray)->valuep(n));
            }
        } else {
            const AstConsStructItem* ritemp = VN_AS(rhsp, ConsStruct)->itemsp();
            for (const AstConsStructItem* litemp = VN_AS(lhsp, ConsStruct)->itemsp(); litemp;
                 litemp = VN_AS(litemp->nextp(), ConsStructItem),
                                          ritemp = VN_AS(ritemp->nextp(), ConsStructItem)) {
                aggregateEqRecurse(resultr, nodep, caseEq, litemp->valuep(), ritemp->valuep());
            }
        }
    }
    void handleAggregateCompare(AstNodeBiop* nodep) {
        // V3Width allows only equality operators on aggregates (IEEE 1800-2023 11.3)
        const bool caseEq = VN_IS(nodep, EqCase) || VN_IS(nodep, NeqCase);
        const bool neq = VN_IS(nodep, Neq) || VN_IS(nodep, NeqCase);
        UASSERT_OBJ(caseEq || neq || VN_IS(nodep, Eq), nodep, "Unexpected operator on aggregate");
        V3Number& resultr = newConst(nodep)->num();
        resultr.setAllBits1();
        aggregateEqRecurse(resultr, nodep, caseEq, fetchValue(nodep->lhsp()),
                           fetchValue(nodep->rhsp()));
        if (neq) {
            const V3Number eq = resultr;
            resultr.opLogNot(eq);
        }
    }
    void visit(AstNodeBiop* nodep) override {
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        // A value that is not a constant is an aggregate, and V3Width allows only
        // equality operators on aggregates (IEEE 1800-2023 11.3)
        if (!VN_IS(fetchValue(nodep->lhsp()), Const)) {
            handleAggregateCompare(nodep);
            return;
        }
        AstConst* const valuep = newConst(nodep);
        nodep->numberOperate(newConst(nodep)->num(), fetchConst(nodep->lhsp())->num(),
                             fetchConst(nodep->rhsp())->num());
        // See #5490. 'numberOperate' on partially out of range select yields 'x' bits,
        // but in reality it would yield '0's without V3Table, so force 'x' bits to '0',
        // to ensure the result is the same with and without V3Table.
        if (!m_params && VN_IS(nodep, Sel) && valuep->num().isAnyX()) {
            const V3Number num{valuep, valuep->width(), valuep->num()};
            valuep->num().opBitsOne(num);
        }
    }
    void visit(AstNodeTriop* nodep) override {
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        nodep->numberOperate(newConst(nodep)->num(), fetchConst(nodep->lhsp())->num(),
                             fetchConst(nodep->rhsp())->num(), fetchConst(nodep->thsp())->num());
    }
    void visit(AstNodeQuadop* nodep) override {
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        nodep->numberOperate(newConst(nodep)->num(), fetchConst(nodep->lhsp())->num(),
                             fetchConst(nodep->rhsp())->num(), fetchConst(nodep->thsp())->num(),
                             fetchConst(nodep->fhsp())->num());
    }
    void visit(AstLogAnd* nodep) override {
        // Need to short circuit
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        if (m_checkOnly) {
            iterateChildrenConst(nodep);
        } else {
            iterateConst(nodep->lhsp());
            if (!optimizable()) return;
            V3Number num{nodep, 1, 0};
            num.opRedOr(fetchConst(nodep->lhsp())->num());
            if (num.isEqZero()) {
                const AstConst result{nodep->fileline(), num};
                newValue(nodep, &result);  // a zero
            } else {
                iterateConst(nodep->rhsp());
                if (!optimizable()) return;
                V3Number rhs{nodep, 1, 0};
                rhs.opRedOr(fetchConst(nodep->rhsp())->num());
                num.opLogAnd(V3Number{num}, rhs);
                const AstConst result{nodep->fileline(), num};
                newValue(nodep, &result);
            }
        }
    }
    void visit(AstLogOr* nodep) override {
        // Need to short circuit
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        if (m_checkOnly) {
            iterateChildrenConst(nodep);
        } else {
            iterateConst(nodep->lhsp());
            if (!optimizable()) return;
            V3Number num{nodep, 1, 0};
            num.opRedOr(fetchConst(nodep->lhsp())->num());
            if (num.isEqOne()) {
                const AstConst result{nodep->fileline(), num};
                newValue(nodep, &result);  // a one
            } else {
                iterateConst(nodep->rhsp());
                if (!optimizable()) return;
                V3Number rhs{nodep, 1, 0};
                rhs.opRedOr(fetchConst(nodep->rhsp())->num());
                num.opLogOr(V3Number{num}, rhs);
                const AstConst result{nodep->fileline(), num};
                newValue(nodep, &result);
            }
        }
    }
    void visit(AstLogIf* nodep) override {
        // Need to short circuit, same as (!A || B)
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        if (m_checkOnly) {
            iterateChildrenConst(nodep);
        } else {
            iterateConst(nodep->lhsp());
            if (!optimizable()) return;
            V3Number num{nodep, 1, 0};
            num.opRedOr(fetchConst(nodep->lhsp())->num());
            num.opLogNot(V3Number{num});
            if (num.isEqOne()) {
                const AstConst result{nodep->fileline(), num};
                newValue(nodep, &result);  // a one
            } else {
                iterateConst(nodep->rhsp());
                if (!optimizable()) return;
                V3Number rhs{nodep, 1, 0};
                rhs.opRedOr(fetchConst(nodep->rhsp())->num());
                num.opLogOr(V3Number{num}, rhs);
                const AstConst result{nodep->fileline(), num};
                newValue(nodep, &result);
            }
        }
    }
    void visit(AstCond* nodep) override {
        // We could use above visit(AstNodeTriop), but need to do short circuiting.
        // It's also slower even O(n^2) to evaluate both sides when we
        // really only need to evaluate one side.
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        if (m_checkOnly) {
            iterateChildrenConst(nodep);
        } else {
            iterateConst(nodep->condp());
            if (!optimizable()) return;
            V3Number cond{nodep->fileline(), 1, 0};
            cond.opRedOr(fetchConst(nodep->condp())->num());
            if (cond.isEqOne()) {
                iterateConst(nodep->thenp());
                if (!optimizable()) return;
                newValue(nodep, fetchValue(nodep->thenp()));
            } else if (cond.isEqZero()) {
                iterateConst(nodep->elsep());
                if (!optimizable()) return;
                newValue(nodep, fetchValue(nodep->elsep()));
            } else {
                iterateConst(nodep->thenp());
                iterateConst(nodep->elsep());
                if (!optimizable()) return;
                AstNodeExpr* const valuep
                    = conditionalMerge(nodep->fileline(), cond, fetchValue(nodep->thenp()),
                                       fetchValue(nodep->elsep()), nodep->dtypep());
                if (!valuep) {
                    clearOptimizable(nodep, "Unexpected conditional result type");
                    return;
                }
                newValue(nodep, valuep);
                VL_DO_DANGLING(valuep->deleteTree(), valuep);
            }
        }
    }

    void handleAssignElement(AstNodeAssign* nodep, AstNodeExpr* lhsp, AstNodeExpr* valueFromp) {
        // Assign an element or member, maybe nested, of a variable, by editing the variable's
        // value. Selects, from the element inwards:
        std::vector<AstNodeExpr*> selps;
        AstNodeExpr* fromp = lhsp;
        while (true) {
            if (AstArraySel* const selp = VN_CAST(fromp, ArraySel)) {
                checkNodeInfo(selp);
                iterateAndNextConstNull(selp->bitp());  // Bit index
                selps.push_back(selp);
                fromp = selp->fromp();
            } else if (AstStructSel* const selp = VN_CAST(fromp, StructSel)) {
                checkNodeInfo(selp);
                selps.push_back(selp);
                fromp = selp->fromp();
            } else {
                break;
            }
        }
        AstVarRef* const varrefp = VN_CAST(fromp, VarRef);
        if (!varrefp) {
            clearOptimizable(fromp, "Array select LHS isn't simple variable");
            return;
        }
        if (m_checkOnly || !optimizable()) return;
        AstNode* const vscp = varOrScope(varrefp);
        AstNodeExpr* rootp = fetchOutValueNull(vscp);
        if (!rootp) rootp = fetchValueNull(vscp);
        if (!rootp) {  // As initVar couldn't make an initial value of its type
            clearOptimizable(varrefp, "Assigned variable has unsupported data type");
            return;
        }
        // Find the value of the selected element, making a defaulted array element explicit
        AstNodeExpr* itemp = rootp;
        for (AstNodeExpr* const selp : vlstd::reverse_view(selps)) {
            if (const AstArraySel* const aselp = VN_CAST(selp, ArraySel)) {
                AstConsArray* const consp = VN_AS(itemp, ConsArray);
                const AstConst* const indexp = fetchConst(aselp->bitp());
                if (!indexp->num().fitsInUInt()) return;  // X/Z, or out of bounds
                const uint32_t index = indexp->toUInt();
                const int elements
                    = VN_AS(consp->dtypep()->skipRefp(), UnpackArrayDType)->elementsConst();
                if (index >= static_cast<uint32_t>(elements)) {
                    return;  // Ignore a write out of bounds (IEEE 1800-2023 7.4.6)
                }
                itemp = consp->valuep(index);
                if (itemp == consp->defaultp()) {  // Make a defaulted element explicit
                    itemp = itemp->cloneTree(false);
                    consp->valuep(index, itemp);
                }
            } else {
                const AstMemberDType* const memberp = VN_AS(selp, StructSel)->memberp();
                itemp = VN_AS(itemp, ConsStruct)->memberValuep(memberp);
            }
        }
        // Clone first, as the value assigned may be the old value of the element
        AstNodeExpr* const valuep = newTrackedClone(fetchValue(valueFromp));
        cleanTwoStateValue(valuep, itemp->dtypep());
        UINFO(9, "     set " << lhsp << " = " << valuep);
        itemp->replaceWith(valuep);
        m_reclaimValuesp.push_back(itemp);
        UINFOTREE(9, rootp, "", "aggregate");
        assignOutValue(nodep, vscp, rootp);
    }
    void handleAssignAggregateSel(AstNodeAssign* const nodep, AstSel* const selp,
                                  AstNodeExpr* const valueFromp) {
        // Write a packed select whose base is an unpacked array element or struct member.
        checkNodeInfo(selp);
        iterateAndNextConstNull(selp->lsbp());  // Bit index
        V3Number lsb{fetchConst(selp->lsbp())->num()};
        AstNodeExpr* fromp = selp->fromp();
        while (AstSel* const subselp = VN_CAST(fromp, Sel)) {
            checkNodeInfo(subselp);
            iterateAndNextConstNull(subselp->lsbp());  // Bit index
            const V3Number& sublsb = fetchConst(subselp->lsbp())->num();
            V3Number sum{nodep, std::max(lsb.width(), sublsb.width())};
            sum.opAdd(lsb, sublsb);
            lsb = sum;
            fromp = subselp->fromp();
        }
        // Selects, from the element inwards:
        std::vector<AstNodeExpr*> selps;
        while (true) {
            if (AstArraySel* const aselp = VN_CAST(fromp, ArraySel)) {
                checkNodeInfo(aselp);
                iterateAndNextConstNull(aselp->bitp());  // Element index
                selps.push_back(aselp);
                fromp = aselp->fromp();
            } else if (AstStructSel* const stselp = VN_CAST(fromp, StructSel)) {
                checkNodeInfo(stselp);
                selps.push_back(stselp);
                fromp = stselp->fromp();
            } else {
                break;
            }
        }
        AstVarRef* const varrefp = VN_CAST(fromp, VarRef);
        if (!varrefp) {
            clearOptimizable(fromp, "Select LHS isn't simple variable or aggregate");
            return;
        }
        AstNode* const vscp = varOrScope(varrefp);
        AstNodeExpr* rootp = fetchOutValueNull(vscp);
        if (!rootp) rootp = fetchValueNull(vscp);
        if (!rootp) {  // As initVar couldn't make an initial value of its type
            clearOptimizable(varrefp, "Assigned variable has unsupported data type");
            return;
        }
        // Find the value of the selected element, making a defaulted array element explicit
        AstNodeExpr* itemp = rootp;
        for (AstNodeExpr* const sp : vlstd::reverse_view(selps)) {
            if (const AstArraySel* const aselp = VN_CAST(sp, ArraySel)) {
                AstConsArray* const consp = VN_AS(itemp, ConsArray);
                const AstConst* const indexp = fetchConst(aselp->bitp());
                if (!indexp->num().fitsInUInt()) return;  // X/Z, or out of bounds
                const uint32_t index = indexp->toUInt();
                const int elements
                    = VN_AS(consp->dtypep()->skipRefp(), UnpackArrayDType)->elementsConst();
                if (index >= static_cast<uint32_t>(elements)) {
                    return;  // Ignore a write out of bounds (IEEE 1800-2023 7.4.6)
                }
                itemp = consp->valuep(index);
                if (itemp == consp->defaultp()) {  // Make a defaulted element explicit
                    itemp = itemp->cloneTree(false);
                    consp->valuep(index, itemp);
                }
                continue;
            }
            const AstMemberDType* const memberp = VN_AS(sp, StructSel)->memberp();
            itemp = VN_AS(itemp, ConsStruct)->memberValuep(memberp);
        }
        AstConst* const oldp = VN_CAST(itemp, Const);
        if (!oldp) {
            clearOptimizable(itemp, "Packed select of non-basic aggregate element");
            return;
        }
        // Clone first, as the value assigned may be the old value of the element
        AstNodeExpr* const newp = newTrackedClone(oldp);
        V3Number value{fetchConst(valueFromp)->num()};
        // As in handleAssignSel, clean only the inserted value. Cleaning the whole element
        // would also alter unselected bits, unlike a packed select assignment.
        value.opCleanTwoStateNumber(selp->dtypep());
        VN_AS(newp, Const)->num().opSelInto(value, lsb, selp->widthConst());
        itemp->replaceWith(newp);
        m_reclaimValuesp.push_back(itemp);
        UINFOTREE(9, rootp, "", "aggregate");
        assignOutValue(nodep, vscp, rootp);
    }
    void handleAssignSel(AstNodeAssign* nodep, AstSel* selp, AstNodeExpr* valueFromp) {
        AstNodeExpr* basep = selp->fromp();
        while (AstSel* const subselp = VN_CAST(basep, Sel)) basep = subselp->fromp();
        if (VN_IS(basep, ArraySel) || VN_IS(basep, StructSel)) {
            handleAssignAggregateSel(nodep, selp, valueFromp);
            return;
        }
        AstVarRef* varrefp = nullptr;
        V3Number lsb{nodep};
        handleAssignSelRecurse(nodep, selp, varrefp /*ref*/, lsb /*ref*/, 0);
        if (m_checkOnly || !optimizable()) return;
        UASSERT_OBJ(varrefp, nodep,
                    "Indicated optimizable, but no variable found on RHS of select");
        AstNode* const vscp = varOrScope(varrefp);
        AstConst* outconstp = nullptr;
        if (AstConst* const vscpnump = fetchOutConstNull(vscp)) {
            outconstp = vscpnump;
        } else if (AstConst* const vscpnump = fetchConstNull(vscp)) {
            outconstp = vscpnump;
        } else {  // Assignment to unassigned variable, all bits are X or 0
            outconstp = new AstConst{nodep->fileline(), AstConst::WidthedValue{},
                                     varrefp->varp()->widthMin(), 0};
            if (varrefp->varp()->basicp() && varrefp->varp()->basicp()->isZeroInit()) {
                outconstp->num().setAllBits0();
            } else {
                outconstp->num().setAllBitsX();
            }
            m_reclaimValuesp.emplace_back(outconstp);
        }
        V3Number value{fetchConst(valueFromp)->num()};
        value.opCleanTwoStateNumber(selp->dtypep());
        outconstp->num().opSelInto(value, lsb, selp->widthConst());
        assignOutValue(nodep, vscp, outconstp);
    }
    void handleAssignSelRecurse(AstNodeAssign* nodep, AstSel* selp, AstVarRef*& outVarrefpRef,
                                V3Number& lsbRef, int depth) {
        // Recurse down to find final variable being set (outVarrefp), with
        // lsb to be eventually set on lsbRef
        checkNodeInfo(selp);
        iterateAndNextConstNull(selp->lsbp());  // Bit index
        if (AstVarRef* const varrefp = VN_CAST(selp->fromp(), VarRef)) {
            outVarrefpRef = varrefp;
            lsbRef = fetchConst(selp->lsbp())->num();
            return;  // And presumably still optimizable()
        }
        if (AstSel* const subselp = VN_CAST(selp->fromp(), Sel)) {
            V3Number sublsb{nodep};
            handleAssignSelRecurse(nodep, subselp, outVarrefpRef, sublsb /*ref*/, depth + 1);
            if (optimizable()) {
                lsbRef = sublsb;
                lsbRef.opAdd(sublsb, fetchConst(selp->lsbp())->num());
            }
        } else {
            clearOptimizable(selp->fromp(), "Select LHS isn't simple variable");
        }
    }
    void handleAssignRecurse(AstNodeAssign* nodep, AstNodeExpr* lhsp, AstNodeExpr* valueFromp) {
        if (!optimizable()) return;
        if (VN_IS(lhsp, ArraySel) || VN_IS(lhsp, StructSel)) {
            if (!m_params) {
                clearOptimizable(lhsp, "Assign LHS has select");
                return;
            }
            handleAssignElement(nodep, lhsp, valueFromp);
        } else if (AstConcat* const selp = VN_CAST(lhsp, Concat)) {
            checkNodeInfo(selp);
            if (!VN_IS(selp->rhsp()->dtypep()->skipRefp(), BasicDType)) {
                clearOptimizable(lhsp, "Assign LHS concat of non-basic type");
                return;
            }
            // Split value into left and right concat values
            if (!m_checkOnly) {
                {
                    AstConst* const outconstp
                        = new AstConst{selp->lhsp()->fileline(), AstConst::WidthedValue{},
                                       selp->lhsp()->width(), 0};
                    outconstp->num().opSel(fetchConst(valueFromp)->num(),
                                           selp->lhsp()->width() + selp->rhsp()->width() + 1,
                                           selp->rhsp()->width());
                    newValue(selp->lhsp(), outconstp);
                    VL_DO_DANGLING(outconstp->deleteTree(), outconstp);
                }
                {
                    AstConst* const outconstp
                        = new AstConst{selp->rhsp()->fileline(), AstConst::WidthedValue{},
                                       selp->rhsp()->widthMin(), 0};
                    outconstp->num().opSel(fetchConst(valueFromp)->num(),
                                           selp->rhsp()->width() - 1, 0);
                    newValue(selp->rhsp(), outconstp);
                    VL_DO_DANGLING(outconstp->deleteTree(), outconstp);
                }
            }
            handleAssignRecurse(nodep, selp->lhsp(), selp->lhsp());
            handleAssignRecurse(nodep, selp->rhsp(), selp->rhsp());
        } else if (AstReplicate* const selp = VN_CAST(lhsp, Replicate)) {
            checkNodeInfo(selp);
            iterateAndNextConstNull(selp->countp());
            AstConst* const countp = VN_CAST(selp->countp(), Const);
            if (!countp || !countp->num().isEqOne()) {
                clearOptimizable(selp, "Replicate LHS count isn't one");
                return;
            }
            handleAssignRecurse(nodep, selp->srcp(), valueFromp);
        } else if (AstSel* const selp = VN_CAST(lhsp, Sel)) {
            if (!m_params) {
                clearOptimizable(lhsp, "Assign LHS has select");
                return;
            }
            handleAssignSel(nodep, selp, valueFromp);
        } else if (VN_IS(lhsp, VarRef)) {
            if (m_checkOnly) {
                iterateAndNextConstNull(lhsp);
            } else {
                AstNode* const vscp = varOrScope(VN_CAST(lhsp, VarRef));
                assignOutValue(nodep, vscp, fetchValue(valueFromp));
            }
        } else {
            clearOptimizable(lhsp, "Assign LHS isn't simple variable");
        }
    }
    void visit(AstNodeAssign* nodep) override {
        if (jumpingOver()) return;
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);

        VL_RESTORER(m_inDlyAssign);

        if (VN_IS(nodep, AssignForce)) {
            clearOptimizable(nodep, "Force");
        } else if (VN_IS(nodep, AssignDly)) {
            if (m_anyAssignComb) clearOptimizable(nodep, "Mix of dly/non-dly assigns");
            m_anyAssignDly = true;
            m_inDlyAssign = true;
        } else {
            if (m_anyAssignDly) clearOptimizable(nodep, "Mix of dly/non-dly assigns");
            m_anyAssignComb = true;
        }

        if (VN_IS(nodep->rhsp(), CReset)) {
            initVar(VN_AS(nodep->lhsp(), VarRef)->varp());
            return;
        }

        iterateAndNextConstNull(nodep->rhsp());  // Value to assign
        handleAssignRecurse(nodep, nodep->lhsp(), nodep->rhsp());
        // UINFO(9, "set " << fetchConst(nodep->rhsp())->num().ascii() << " for assign "
        //  << nodep->lhsp()->name());
    }
    void visit(AstArraySel* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (const AstConsArray* const consp = VN_CAST(fetchValueNull(nodep->fromp()), ConsArray)) {
            const AstConst* const indexp = fetchConst(nodep->bitp());
            const int elements
                = VN_AS(consp->dtypep()->skipRefp(), UnpackArrayDType)->elementsConst();
            // An invalid index, out of bounds or with X/Z bits, reads the default value
            // (IEEE 1800-2023 7.4.6)
            if (!indexp->num().fitsInUInt()
                || indexp->toUInt() >= static_cast<uint32_t>(elements)) {
                AstNodeExpr* const valuep = defaultOf(nodep->fileline(), nodep->dtypep());
                if (!valuep) {
                    clearOptimizable(nodep, "Unsupported array element type");
                    return;
                }
                newValue(nodep, valuep);
                VL_DO_DANGLING(valuep->deleteTree(), valuep);
                return;
            }
            AstNodeExpr* const itemp = consp->valuep(indexp->toUInt());
            UASSERT_OBJ(itemp, nodep, "Array value has neither the element nor a default");
            setValue(nodep, itemp);
        } else {
            clearOptimizable(nodep, "Array select of non-array");
        }
    }
    void visit(AstStructSel* nodep) override {
        if (!m_params) {
            badNodeType(nodep);
            return;
        }
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        AstConsStruct* const consp = VN_AS(fetchValue(nodep->fromp()), ConsStruct);
        setValue(nodep, consp->memberValuep(nodep->memberp()));
    }

    // Evaluate a slice of an unpacked array.  If the base value is a constant
    // AstConsArray, build a new AstConsArray representing the slice and assign
    // it as this node's value.  New index 0 corresponds to the lowest index of
    // the slice.  Otherwise, mark this node as unoptimizable.
    void visit(AstSliceSel* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        // Fetch the base constant array
        if (const AstConsArray* const consp = VN_CAST(fetchValueNull(nodep->fromp()), ConsArray)) {
            const VNumRange& sliceRange = nodep->declRange();
            const uint32_t sliceElements = sliceRange.elements();
            const int sliceLo = sliceRange.lo();
            // Use this node's dtype for the slice array
            AstNodeDType* const dtypep = nodep->dtypep()->skipRefp();
            AstConsArray* const newConsp = new AstConsArray{nodep->fileline(), dtypep};
            // Copy slice elements in ascending order
            for (uint32_t idx = 0; idx < sliceElements; ++idx) {
                const uint32_t baseIdx = sliceLo + idx;
                newConsp->valuep(idx, consp->valuep(baseIdx)->cloneTree(false));
            }
            // Assign the new constant array and track it for later deletion
            setValue(nodep, newConsp);
            m_reclaimValuesp.push_back(newConsp);
        } else {
            clearOptimizable(nodep, "Slice select of non-array");
        }
    }

    void visit(AstBegin* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    static bool caseItemMatches(const AstCase* casep, const V3Number& expr, const V3Number& item) {
        if (casep->caseSimple() || expr.isOpaque() || item.isOpaque()) {
            return expr.isCaseEq(item);
        }
        UASSERT_OBJ(expr.width() == item.width(), casep, "Case item width mismatch");
        FileLine* const flp = casep->fileline();
        if (casep->caseInside()) return V3Number{flp, 1, 0}.opWildEq(expr, item).isEqOne();
        if (casep->casex() || casep->casez()) {
            V3Number num1{expr};
            V3Number num2{expr};
            V3Number mask{expr};
            if (casep->casex()) {
                num1.opBitsXZ(expr);
                num2.opBitsXZ(item);
            } else {
                num1.opBitsZ(expr);
                num2.opBitsZ(item);
            }
            mask.opOr(num1, num2);
            num1.opOr(expr, mask);
            num2.opOr(item, mask);
            return num1.isCaseEq(num2);
        }
        return expr.isCaseEq(item);
    }
    static bool insideRangeBoundMatches(AstNode* nodep, const V3Number& expr,
                                        const AstNodeExpr* exprp, const V3Number& bound,
                                        const AstNodeExpr* boundp, bool lowerBound) {
        V3Number match{nodep, 1};
        if (expr.isDouble() || bound.isDouble()) {
            if (lowerBound) {
                match.opGteD(expr, bound);
            } else {
                match.opLteD(expr, bound);
            }
        } else if (exprp->isSigned() && boundp->isSigned()) {
            if (lowerBound) {
                match.opGteS(expr, bound);
            } else {
                match.opLteS(expr, bound);
            }
        } else if (lowerBound) {
            match.opGte(expr, bound);
        } else {
            match.opLte(expr, bound);
        }

        return match.isEqOne();
    }
    bool caseInsideRangeMatches(AstCase* casep, AstInsideRange* rangep) {
        UASSERT_OBJ(casep->caseInside(), rangep, "Range item outside case inside");
        if (casep->exprp()->dtypep()->skipRefp()->isString()) {
            clearOptimizable(rangep, "Unsupported: string range item");
            return false;
        }
        const AstConst* const exprp = fetchConst(casep->exprp());
        if (!VN_IS(rangep->lhsp(), Unbounded)) {
            iterateConst(rangep->lhsp());
            if (!optimizable()) return false;
            if (!insideRangeBoundMatches(rangep, exprp->num(), casep->exprp(),
                                         fetchConst(rangep->lhsp())->num(), rangep->lhsp(),
                                         true)) {
                return false;
            }
        }
        if (!VN_IS(rangep->rhsp(), Unbounded)) {
            iterateConst(rangep->rhsp());
            if (!optimizable()) return false;
            if (!insideRangeBoundMatches(rangep, exprp->num(), casep->exprp(),
                                         fetchConst(rangep->rhsp())->num(), rangep->rhsp(),
                                         false)) {
                return false;
            }
        }
        return true;
    }
    void visit(AstCase* nodep) override {
        if (jumpingOver()) return;
        UINFO(5, "   CASE " << nodep);
        checkNodeInfo(nodep);
        if (m_checkOnly) {
            iterateChildrenConst(nodep);
        } else if (optimizable()) {
            iterateAndNextConstNull(nodep->exprp());
            bool hit = false;
            for (AstCaseItem* const itemp : nodep->itemspList()) {
                if (!itemp->isDefault()) {
                    for (AstNode* const ep : itemp->condspList()) {
                        if (hit) break;
                        bool match = false;
                        AstInsideRange* rangep = VN_CAST(ep, InsideRange);
                        if (const AstCvtPackString* const cvtp = VN_CAST(ep, CvtPackString)) {
                            rangep = VN_CAST(cvtp->lhsp(), InsideRange);
                        }
                        if (rangep) {
                            match = caseInsideRangeMatches(nodep, rangep);
                        } else {
                            iterateAndNextConstNull(ep);
                            if (optimizable()) {
                                match = caseItemMatches(nodep, fetchConst(nodep->exprp())->num(),
                                                        fetchConst(ep)->num());
                            }
                        }
                        if (optimizable()) {
                            if (match) {
                                iterateAndNextConstNull(itemp->stmtsp());
                                hit = true;
                            }
                        }
                    }
                }
            }
            // Else default match
            for (AstCaseItem* const itemp : nodep->itemspList()) {
                if (hit) break;
                if (itemp->isDefault()) {
                    iterateAndNextConstNull(itemp->stmtsp());
                    hit = true;
                }
            }
        }
    }

    void visit(AstCaseItem* nodep) override {
        // Real handling is in AstCase
        if (jumpingOver()) return;
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstInsideRange* nodep) override {
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }

    void visit(AstComment*) override {}
    void visit(AstTypedef*) override {}

    void visit(AstStmtExpr* nodep) override {
        if (jumpingOver()) return;
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstExprStmt* nodep) override {
        if (jumpingOver()) return;
        checkNodeInfo(nodep);
        iterateAndNextConstNull(nodep->stmtsp());
        if (!optimizable()) return;
        iterateAndNextConstNull(nodep->resultp());
        if (m_checkOnly || !optimizable()) return;
        newValue(nodep, fetchValue(nodep->resultp()));
    }

    void visit(AstJumpBlock* nodep) override {
        if (jumpingOver()) return;
        iterateChildrenConst(nodep);
        if (m_jumptargetp == nodep) {
            UINFO(5, "   JUMP DONE " << nodep);
            m_jumptargetp = nullptr;
        }
    }
    void visit(AstJumpGo* nodep) override {
        if (jumpingOver()) return;
        checkNodeInfo(nodep);
        if (!m_checkOnly) {
            UINFO(5, "   JUMP GO " << nodep);
            UASSERT_OBJ(!m_jumptargetp, nodep, "Jump inside jump");
            m_jumptargetp = nodep->blockp();
        }
    }
    void visit(AstLoop* nodep) override {
        UASSERT_OBJ(!nodep->contsp(), nodep, "'contsp' only used before LinkJump");
        if (jumpingOver()) return;
        UINFO(5, "   LOOP " << nodep);
        // Doing lots of loops is slow, so only for parameters
        if (!m_params) {
            badNodeType(nodep);
            return;
        }
        checkNodeInfo(nodep);
        if (m_checkOnly) {
            iterateChildrenConst(nodep);
            return;
        }
        if (!optimizable()) return;

        size_t iterCount = 0;
        const size_t iterLimit = v3Global.opt.unrollLimit();
        while (true) {
            if (iterCount > iterLimit) {
                clearOptimizable(nodep, "Loop simulation took too long; probably this is an "
                                        "infinite loop, otherwise set '--unroll-limit' above "
                                            + std::to_string(iterLimit));
                break;
            }
            ++iterCount;

            UINFO(5, "    LOOP-ITER " << nodep);
            iterateAndNextConstNull(nodep->stmtsp());
            if (jumpingOver()) break;
        }

        if (m_jumptargetp == nodep) {
            UINFO(5, "   LOOP TEST DONE " << nodep);
            m_jumptargetp = nullptr;
        }
    }
    void visit(AstLoopTest* nodep) override {
        if (jumpingOver()) return;
        checkNodeInfo(nodep);
        iterateConst(nodep->condp());
        if (m_checkOnly || !optimizable()) return;
        V3Number cond{nodep, 1, 0};
        cond.opRedOr(fetchConst(nodep->condp())->num());
        if (!cond.isEqOne()) {
            UINFO(5, "   LOOP TEST GO " << nodep);
            UASSERT_OBJ(!m_jumptargetp, nodep, "Jump inside jump");
            m_jumptargetp = nodep->loopp();
        }
    }

    void visit(AstStop* nodep) override {
        if (jumpingOver()) return;
        if (m_params) {  // This message seems better than an obscure $stop
            // The spec says $stop is just ignored, it seems evil to ignore assertions
            clearOptimizable(
                nodep,
                "$stop executed during function constification; maybe indicates assertion firing");
        }
        checkNodeInfo(nodep);
    }
    void visit(AstFuncRef* nodep) override {
        if (jumpingOver()) return;
        if (!optimizable()) return;  // Accelerate
        UINFO(5, "   FUNCREF " << nodep);
        checkNodeInfo(nodep);
        if (!m_params) {
            badNodeType(nodep);
            return;
        }
        AstNodeFTask* funcp = nodep->taskp();
        UASSERT_OBJ(funcp, nodep, "Not linked");
        if (m_params) V3Width::widthParamsEdit(funcp);
        VL_DANGLING(funcp);  // Make sure we've sized the function
        funcp = nodep->taskp();
        UASSERT_OBJ(funcp, nodep, "Not linked");

        if (funcp->recursive()) {
            if (m_recurseCount >= v3Global.opt.funcRecursionDepth()) {
                clearOptimizable(funcp, "Constant function recursed more than "s
                                            + std::to_string(v3Global.opt.funcRecursionDepth())
                                            + " times");
                return;
            }
            ++m_recurseCount;
        }

        // Values from previous call, so can save to stack
        // The "stack" is this visit function's local stack, as this visit is itself recursing
        std::map<AstNode*, AstNodeExpr*> oldValues;

        if (funcp->recursive() && !m_checkOnly) {
            // Save local automatics
            funcp->foreach([this, &oldValues](AstVar* varp) {
                if (varp->lifetime().isAutomatic()) {  // This also does function's I/O
                    if (AstNodeExpr* const valuep = fetchValueNull(varp)) {
                        AstNodeExpr* const nvaluep = newTrackedClone(valuep);
                        oldValues.emplace(varp, nvaluep);
                    }
                }
            });
            // Save every expression value, as might be in middle of expression
            // that calls recursively back to this same function.
            // This is much heavier-weight then likely is needed, in theory
            // we could look at the visit stack to determine what nodes
            // need save-restore, but that is difficult to get right, and
            // recursion is rare.
            funcp->foreach([this, &oldValues](AstNodeExpr* exprp) {
                if (VN_IS(exprp, Const)) return;  // Speed up as won't change
                if (AstNodeExpr* const valuep = fetchValueNull(exprp)) {
                    AstNodeExpr* const nvaluep = newTrackedClone(valuep);
                    oldValues.emplace(exprp, nvaluep);
                }
            });
        }
        // Apply function call values to function
        V3TaskConnects tconnects = V3Task::taskConnects(nodep, nodep->taskp()->declsp());
        // Must do this in two steps, eval all params, then apply them
        // Otherwise chained functions may have the wrong results
        std::vector<std::pair<AstVar*, AstNodeExpr*>> portValues;
        for (V3TaskConnects::iterator it = tconnects.begin(); it != tconnects.end(); ++it) {
            AstVar* const portp = it->first;
            AstNode* const pinp = it->second->exprp();
            if (pinp) {  // Else too few arguments in function call - ignore it
                if (portp->isWritable()) {
                    clearOptimizable(
                        portp,
                        "Language violation: Outputs/refs not allowed in constant functions");
                    return;
                }
                // Evaluate pin value
                iterateConst(pinp);
                // Clone in case are recursing
                portValues.emplace_back(std::make_pair(portp, newTrackedClone(fetchValue(pinp))));
            }
        }
        // Apply value to the function
        if (!m_checkOnly && optimizable())
            for (const auto& it : portValues) {
                if (!m_checkOnly && optimizable()) newValue(it.first, it.second);
            }
        SimStackNode stackNode{nodep, &tconnects};
        // cppcheck-suppress danglingLifetime
        m_callStack.push_back(&stackNode);
        if (!m_checkOnly) {
            // Clear output variable
            initVar(funcp->fvarp());
            // Clear other automatic variables
            funcp->foreach([this](AstVar* varp) {
                if (varp->lifetime().isAutomatic() && (!varp->isIO() || varp->isFuncReturn()))
                    initVar(varp);
            });
        }

        // Evaluate the function
        iterateConst(funcp);
        m_callStack.pop_back();
        const AstNodeExpr* returnp = nullptr;
        if (!m_checkOnly && optimizable()) {
            // Grab return value from output variable
            UASSERT_OBJ(funcp->fvarp(), nodep, "Function reference points at non-function");
            returnp = newTrackedClone(fetchValue(funcp->fvarp()));
            UINFO(5, "func " << nodep->name() << " return = " << returnp);
        }
        // Restore local automatics (none unless recursed)
        for (const auto& it : oldValues) {
            if (it.second) newValue(it.first, it.second);
        }
        if (returnp) newValue(nodep, returnp);
        if (funcp->recursive()) {
            UASSERT_OBJ(m_recurseCount > 0, nodep, "recurse underflow");
            --m_recurseCount;
        }
    }

    void visit(AstVar* nodep) override {
        if (jumpingOver()) return;
        if (!m_params) {
            badNodeType(nodep);
            return;
        }
    }

    void visit(AstScopeName* /*nodep*/) override {
        if (jumpingOver()) return;
        // Ignore
    }

    void visit(AstSFormatArg* nodep) override {
        checkNodeInfo(nodep);
        // Constant enum names come from the dtype, not the runtime lookup.
        iterateAndNextConstNull(nodep->exprp());
    }
    void visit(AstSFormatF* nodep) override {
        if (jumpingOver()) return;
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;

        AstNode* nextArgp = nodep->exprsp();
        string result;
        const string format = nodep->text();
        auto pos = format.cbegin();
        bool inPct = false;
        string width;
        for (; pos != format.cend(); ++pos) {
            if (!inPct && pos[0] == '%') {
                inPct = true;
                width = "";
            } else if (!inPct) {  // Normal text
                result += *pos;
            } else {  // Format character
                if (std::isdigit(pos[0])) {
                    width += pos[0];
                    continue;
                }

                inPct = false;

                if (V3Number::displayedFmtHasArg(std::tolower(pos[0]), false)) {
                    AstNode* const argp = nextArgp;
                    nextArgp = nextArgp->nextp();
                    AstSFormatArg* const fargp = VN_CAST(argp, SFormatArg);
                    AstNode* const subargp = fargp ? fargp->exprp() : argp;
                    AstConst* const constp = fetchConstNull(subargp);
                    const VFormatAttr formatAttr
                        = argp ? AstSFormatArg::formatAttrDefauled(fargp, subargp->dtypep())
                               : VFormatAttr{};
                    if (!constp) {
                        clearOptimizable(nodep,
                                         "Argument for $display-like statement is not constant");
                        break;
                    }
                    const string pformat = "%"s + width + pos[0];
                    result += formatAttr.isEnum()
                                  ? constp->num().displayedEnum(fargp, pformat)
                                  : constp->num().displayed(nodep, pformat, formatAttr);
                } else {
                    switch (std::tolower(pos[0])) {
                    case '%': result += "%"; break;
                    case 'm':
                        // This happens prior to AstScope so we don't
                        // know the scope name. Leave the %m in place.
                        result += "%m";
                        break;
                    default: clearOptimizable(nodep, "Unknown $display-like format code."); break;
                    }
                }
            }
        }

        AstConst* const resultConstp = new AstConst{nodep->fileline(), AstConst::String{}, result};
        setValue(nodep, resultConstp);
        m_reclaimValuesp.push_back(resultConstp);
    }

    void visit(AstDisplay* nodep) override {
        if (jumpingOver()) return;
        if (!optimizable()) return;  // Accelerate
        // We ignore isPredictOptimizable as $display is often in constant
        // functions and we want them to work if used with parameters
        checkNodeInfo(nodep, /*display:*/ true);
        iterateChildrenConst(nodep);
        if (m_params) {
            const AstConst* const textp = fetchConst(nodep->fmtp());
            switch (nodep->displayType()) {
            case VDisplayType::DT_DISPLAY:  // FALLTHRU
            case VDisplayType::DT_INFO: v3warn(USERINFO, textp->name()); break;
            case VDisplayType::DT_ERROR: v3warn(USERERROR, textp->name()); break;
            case VDisplayType::DT_WARNING: v3warn(USERWARN, textp->name()); break;
            case VDisplayType::DT_FATAL: v3warn(USERFATAL, textp->name()); break;
            case VDisplayType::DT_WRITE:  // FALLTHRU
            default: clearOptimizable(nodep, "Unexpected display type");
            }
        }
    }
    void visit(AstToStringN* nodep) override {
        if (jumpingOver()) return;
        if (!optimizable()) return;  // Accelerate
        checkNodeInfo(nodep);
        iterateChildrenConst(nodep);
        if (m_checkOnly || !optimizable()) return;
        const std::string result = toStringRecurse(fetchValue(nodep->lhsp()));
        if (!optimizable()) return;
        AstConst* const resultConstp = new AstConst{nodep->fileline(), AstConst::String{}, result};
        setValue(nodep, resultConstp);
        m_reclaimValuesp.push_back(resultConstp);
    }

    void visit(AstCoverInc* /*nodep*/) override { m_isCoverage = true; }

    // ====
    // Known Bad
    void visit(AstCMethodHard* nodep) override {
        // Some CMethods such as size() on queues could be supported, but
        // instead we should change those methods to new Ast types so we can
        // properly dispatch them
        knownBadNodeType(nodep);
    }
    void visit(AstDeferredAssertFlush* nodep) override { knownBadNodeType(nodep); }
    void visit(AstGetInitialRandomSeed* nodep) override { knownBadNodeType(nodep); }
    void visit(AstMemberRef* nodep) override { knownBadNodeType(nodep); }
    void visit(AstSampled* nodep) override { knownBadNodeType(nodep); }
    // ====
    // default
    // These types are definitely not reducible
    //   AstCoverInc, AstFinish,
    //   AstRand, AstTime, AstCCall, AstCStmt*, AstCExpr*
    void visit(AstNode* nodep) override {
        if (jumpingOver()) return;
        badNodeType(nodep);
    }

    // MEMBERS - called by constructor
    void setMode(bool scoped, bool checkOnly, bool params) {
        m_checkOnly = checkOnly;
        m_scoped = scoped;
        m_params = params;
    }
    void mainGuts(AstNode* nodep) {
        iterateConst(nodep);
        UASSERT_OBJ(!m_jumptargetp, m_jumptargetp, "Jump target was not found");
    }

public:
    // CONSTRUCTORS
    SimulateVisitor() {
        // Note AstUser#InUse ensures only one invocation exists at once
        setMode(false, false, false);
        clear();  // We reuse this structure in the main loop, so put initializers inside clear()
    }
    void clear() {
        m_whyNotOptimizable = "";
        m_whyNotNodep = nullptr;
        m_anyAssignComb = false;
        m_anyAssignDly = false;
        m_inDlyAssign = false;
        m_isImpure = false;
        m_isCoverage = false;
        m_instrCount = 0;
        m_dataCount = 0;
        m_jumptargetp = nullptr;

        AstNode::user1ClearTree();
        m_varAux.clear();
        ++m_constGeneration;
    }
    void mainTableCheck(AstNode* nodep) {
        setMode(true /*scoped*/, true /*checking*/, false /*params*/);
        mainGuts(nodep);
    }
    void mainTableEmulate(AstNode* nodep) {
        setMode(true /*scoped*/, false /*checking*/, false /*params*/);
        mainGuts(nodep);
    }
    void mainParamEmulate(AstNode* nodep) {
        setMode(false /*scoped*/, false /*checking*/, true /*params*/);
        mainGuts(nodep);
    }
    ~SimulateVisitor() override {
        m_constps.clear();
        // A value replaced in an aggregate may be listed twice
        std::set<AstNode*> unusedRootps;
        for (AstNode* const nodep : m_reclaimValuesp) {
            if (!nodep->backp()) unusedRootps.emplace(nodep);
        }
        m_reclaimValuesp.clear();
        for (AstNode* const nodep : unusedRootps) VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }
};

#endif  // Guard
