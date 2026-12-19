// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Add C++ casts across expression size changes
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2004-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
// V3Cast's Transformations:
//
// Each module:
//      For each expression, if above expression requires 32 bits,
//      and this isn't, cast to 32 bits.
//      Likewise for 64 bit expressions.
//
// C++ rules:
//      Integral promotions allow conversion to larger int.  Unsigned is only
//      used if a int would not fit the value.
//
//      Bools converts to int, not unsigned.
//
//      Most operations return unsigned if either operand is unsigned.
//
//      Unsignedness can be lost on results of the below operations, as they
//      may need the sign bit for proper operation:
//              /, %, /=, %=, <, <=, >, or >=
//
//      Signed values are always sign extended on promotion or right shift,
//      even if assigning to a unsigned.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Cast.h"

#include "V3MemberMap.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Cast state, as a visitor of each AstNode

class CastVisitor final : public VNVisitor {
    // NODE STATE
    // Entire netlist:
    //   AstNode::user1()               // bool.  Node is of known size
    const VNUser1InUse m_inuser1;

    // STATE
    const AstNodeDType* m_consArrayElemDTypep = nullptr;  // Current array constructor element type
    VMemberMap m_memberMap;  // Struct members by name

    // METHODS

    void insertCast(AstNodeExpr* nodep, int needsize) {  // We'll insert ABOVE passed node
        VNRelinker relinkHandle;
        nodep->unlinkFrBack(&relinkHandle);
        //
        AstCCast* const castp
            = new AstCCast{nodep->fileline(), nodep, needsize, nodep->widthMin()};
        UINFO(4, "  MadeCast " << static_cast<void*>(castp) << " for " << nodep);
        relinkHandle.relink(castp);
        // UINFOTREE(9, castp, "", "castins");
        //
        ensureLower32Cast(castp);
        nodep->user1(1);  // Now must be of known size
    }
    static int castSize(int width) {
        if (width > VL_IDATASIZE && width <= VL_QUADSIZE) {
            return VL_QUADSIZE;
        } else if (width <= 8) {
            return 8;
        } else if (width <= 16) {
            return 16;
        } else {
            return VL_IDATASIZE;
        }
    }
    static int castSize(const AstNode* nodep) { return castSize(nodep->width()); }
    void ensureCast(AstNodeExpr* nodep) {
        if (castSize(nodep->backp()) != castSize(nodep) || !nodep->user1()) {
            if (!nodep->isNull() && !nodep->isString() && !nodep->isDouble())
                insertCast(nodep, castSize(nodep->backp()));
        }
    }
    // Cast a constructor value to the C type of the element or member 'dtypep' it is stored in,
    // as V3Clean widened the value to its C++ width
    void ensureCastValue(AstNodeExpr* valuep, const AstNodeDType* dtypep) {
        dtypep = dtypep->skipRefp();
        if (dtypep->isIntegralOrPacked() && dtypep->width() <= VL_QUADSIZE) {
            insertCast(valuep, castSize(dtypep->width()));
        }
    }
    // cppcheck-suppress constParameterPointer // lhsp might be changed
    void ensureLower32Cast(AstCCast* nodep) {
        // If we have uint64 = CAST(uint64(x)) then the upcasting
        // really needs to be CAST(uint64(CAST(uint32(x))).
        // Otherwise a (uint64)(a>b) would return wrong value, as
        // less than has nondeterministic signedness.
        if (nodep->isQuad() && !nodep->lhsp()->isQuad() && !VN_IS(nodep->lhsp(), CCast)) {
            insertCast(nodep->lhsp(), VL_IDATASIZE);
        }
    }
    void ensureNullChecked(AstNodeExpr* nodep) {
        // TODO optimize to track null checked values and avoid where possible
        if (!VN_IS(nodep->backp(), NullCheck)) {
            VNRelinker relinkHandle;
            nodep->unlinkFrBack(&relinkHandle);
            relinkHandle.relink(new AstNullCheck{nodep->fileline(), nodep});
        }
    }
    void markCallArgs(AstNode* argsp) {
        // A variable may bind to a reference parameter, so it must not be cast
        for (AstNode* argp = argsp; argp; argp = argp->nextp())
            if (VN_IS(argp, VarRef)) argp->user1(true);
    }

    // True if values of this type are stored as 'CData' or 'SData'
    static bool isNarrowStorage(const AstNodeDType* dtypep) {
        dtypep = dtypep->skipRefp();
        return dtypep->isIntegralOrPacked() && dtypep->width() <= VL_SHORTSIZE;
    }
    // True if the C++ type of the expression is narrower than 'int' (e.g. 'bool' or 'CData'),
    // or is 'int', so it promotes to (or is) signed 'int'
    bool promotesToSignedInt(const AstNodeExpr* nodep) {
        switch (nodep->type()) {
        // C++ relational, equality and logical operators yield 'bool'. (Signed compares and
        // reductions are runtime functions or macros, which return 'IData'.)
        case VNType::Eq:  // FALLTHRU
        case VNType::EqCase:  // FALLTHRU
        case VNType::EqD:  // FALLTHRU
        case VNType::EqN:  // FALLTHRU
        case VNType::Gt:  // FALLTHRU
        case VNType::GtD:  // FALLTHRU
        case VNType::GtN:  // FALLTHRU
        case VNType::Gte:  // FALLTHRU
        case VNType::GteD:  // FALLTHRU
        case VNType::GteN:  // FALLTHRU
        case VNType::LogAnd:  // FALLTHRU
        case VNType::LogNot:  // FALLTHRU
        case VNType::LogOr:  // FALLTHRU
        case VNType::Lt:  // FALLTHRU
        case VNType::LtD:  // FALLTHRU
        case VNType::LtN:  // FALLTHRU
        case VNType::Lte:  // FALLTHRU
        case VNType::LteD:  // FALLTHRU
        case VNType::LteN:  // FALLTHRU
        case VNType::Neq:  // FALLTHRU
        case VNType::NeqCase:  // FALLTHRU
        case VNType::NeqD:  // FALLTHRU
        case VNType::NeqN: return true;
        // Element and member reads have the C++ type of their storage, not of their dtype,
        // which V3Expand might have widened
        case VNType::ArraySel:  // FALLTHRU
        case VNType::AssocSel:  // FALLTHRU
        case VNType::WildcardSel: {
            const AstNodeDType* const fromDTypep = VN_AS(nodep, NodeSel)->fromp()->dtypep();
            return isNarrowStorage(fromDTypep->skipRefp()->subDTypep());
        }
        case VNType::MemberRef: return isNarrowStorage(VN_AS(nodep, MemberRef)->varp()->dtypep());
        case VNType::StructSel: {
            const AstStructSel* const selp = VN_AS(nodep, StructSel);
            const AstNode* const memberp
                = m_memberMap.findMember(selp->fromp()->dtypep()->skipRefp(), selp->name());
            return isNarrowStorage(VN_AS(memberp, MemberDType)->subDTypep());
        }
        // Methods might return 'int' (e.g. 'size()') or a narrow element (e.g. 'at()')
        case VNType::CMethodHard:
            return nodep->dtypep()->isIntegralOrPacked() && nodep->width() <= VL_IDATASIZE;
        // Type compares are folded by V3Width, implications are lowered by V3Const
        case VNType::EqT:  // FALLTHRU
        case VNType::LogEq:  // FALLTHRU
        case VNType::LogIf:  // FALLTHRU
        case VNType::NeqT: nodep->v3fatalSrc("Should have been removed before V3Cast");
        default: return false;
        }
    }

    // VISITORS
    void visit(AstNodeUniop* nodep) override {
        iterateChildren(nodep);
        nodep->user1(!promotesToSignedInt(nodep) && nodep->lhsp()->user1());
        if (nodep->sizeMattersLhs()) ensureCast(nodep->lhsp());
    }
    void visit(AstNodeBiop* nodep) override {
        iterateChildren(nodep);
        nodep->user1(!promotesToSignedInt(nodep)
                     && (nodep->lhsp()->user1() | nodep->rhsp()->user1()));
        if (nodep->sizeMattersLhs()) ensureCast(nodep->lhsp());
        if (nodep->sizeMattersRhs()) ensureCast(nodep->rhsp());
    }
    void visit(AstCond* nodep) override {
        // All class types are castable to each other. If they are of different types,
        // a compilation error will be thrown, so an explicit cast is required. Types were
        // already checked by V3Width and dtypep of a condition operator is a type of their
        // common base class, so both classes can be safely casted.
        const AstClassRefDType* const thenClassDtypep
            = VN_CAST(nodep->thenp()->dtypep()->skipRefp(), ClassRefDType);
        const AstClassRefDType* const elseClassDtypep
            = VN_CAST(nodep->elsep()->dtypep()->skipRefp(), ClassRefDType);
        const bool castRequired = thenClassDtypep && elseClassDtypep
                                  && (thenClassDtypep->classp() != elseClassDtypep->classp());
        if (castRequired) {
            const AstClass* const commonBaseClassp
                = VN_AS(nodep->dtypep()->skipRefp(), ClassRefDType)->classp();
            if (thenClassDtypep->classp() != commonBaseClassp) {
                AstNodeExpr* thenp = nodep->thenp()->unlinkFrBack();
                nodep->thenp(new AstCCast{thenp->fileline(), thenp, nodep});
            }
            if (elseClassDtypep->classp() != commonBaseClassp) {
                AstNodeExpr* elsep = nodep->elsep()->unlinkFrBack();
                nodep->elsep(new AstCCast{elsep->fileline(), elsep, nodep});
            }
        }
        visit(static_cast<AstNodeTriop*>(nodep));
        // C++ '?:' takes the type of its branches, not of the condition
        nodep->user1(nodep->thenp()->user1() | nodep->elsep()->user1());
    }
    void visit(AstNodeTriop* nodep) override {
        iterateChildren(nodep);
        nodep->user1(nodep->lhsp()->user1() | nodep->rhsp()->user1() | nodep->thsp()->user1());
        if (nodep->sizeMattersLhs()) ensureCast(nodep->lhsp());
        if (nodep->sizeMattersRhs()) ensureCast(nodep->rhsp());
        if (nodep->sizeMattersThs()) ensureCast(nodep->thsp());
    }
    void visit(AstNodeQuadop* nodep) override {
        iterateChildren(nodep);
        nodep->user1(nodep->lhsp()->user1() | nodep->rhsp()->user1() | nodep->thsp()->user1()
                     | nodep->fhsp()->user1());
        if (nodep->sizeMattersLhs()) ensureCast(nodep->lhsp());
        if (nodep->sizeMattersRhs()) ensureCast(nodep->rhsp());
        if (nodep->sizeMattersThs()) ensureCast(nodep->thsp());
        if (nodep->sizeMattersFhs()) ensureCast(nodep->fhsp());
    }
    void visit(AstCCast* nodep) override {
        iterateChildren(nodep);
        ensureLower32Cast(nodep);
        nodep->user1(1);
    }
    void visit(AstConsArray* nodep) override {
        VL_RESTORER(m_consArrayElemDTypep);
        m_consArrayElemDTypep = nodep->dtypep()->skipRefp()->subDTypep();
        iterateChildren(nodep);
        if (nodep->defaultp()) ensureCastValue(nodep->defaultp(), m_consArrayElemDTypep);
        nodep->user1(1);
    }
    void visit(AstConsArrayItem* nodep) override {
        iterateChildren(nodep);
        // V3Clean widened valuep()->dtypep(), so use the parent array's element type
        // to avoid narrowing conversions in C++ aggregate initialization.
        ensureCastValue(nodep->valuep(), m_consArrayElemDTypep);
    }
    void visit(AstConsAssoc* nodep) override {
        iterateChildren(nodep);
        if (nodep->defaultp()) {
            ensureCastValue(nodep->defaultp(), nodep->dtypep()->skipRefp()->subDTypep());
        }
        nodep->user1(1);
    }
    void visit(AstConsDynArray* nodep) override {
        iterateChildren(nodep);
        if (nodep->defaultp()) {
            ensureCastValue(nodep->defaultp(), nodep->dtypep()->skipRefp()->subDTypep());
        }
        nodep->user1(1);
    }
    void visit(AstConsQueue* nodep) override {
        iterateChildren(nodep);
        if (nodep->defaultp()) {
            ensureCastValue(nodep->defaultp(), nodep->dtypep()->skipRefp()->subDTypep());
        }
        nodep->user1(1);
    }
    void visit(AstConsStructItem* nodep) override {
        iterateChildren(nodep);
        ensureCastValue(nodep->valuep(), nodep->memberp());
    }
    void visit(AstConsWildcard* nodep) override {
        iterateChildren(nodep);
        if (nodep->defaultp()) {
            ensureCastValue(nodep->defaultp(), nodep->dtypep()->skipRefp()->subDTypep());
        }
        nodep->user1(1);
    }
    void visit(AstExprStmt* nodep) override {
        iterateChildren(nodep);
        nodep->user1(1);
    }
    void visit(AstNegate* nodep) override {
        iterateChildren(nodep);
        nodep->user1(nodep->lhsp()->user1());
        if (nodep->lhsp()->widthMin() == 1 && !nodep->lhsp()->isWide()) {
            // We want to avoid a GCC "converting of negative value" warning
            // from our expansion of
            //    out = {32{a<b}}  =>   out = - (a<b)
            insertCast(nodep->lhsp(), castSize(nodep));
        } else {
            if (nodep->sizeMattersLhs()) ensureCast(nodep->lhsp());
        }
    }
    void visit(AstVarRef* nodep) override {
        if (nodep->user1()) return;
        const AstNode* const backp = nodep->backp();
        if (nodep->access().isReadOnly() && VN_IS(backp, NodeExpr) && !VN_IS(backp, CCast)
            && !VN_IS(backp, CMethodHard) && !VN_IS(backp, SFormatF) && !VN_IS(backp, ArraySel)
            && !VN_IS(backp, StructSel) && !VN_IS(backp, RedXor)
            && (nodep->varp()->basicp() && !nodep->varp()->basicp()->isForkSync()
                && !nodep->varp()->basicp()->isProcessRef() && !nodep->varp()->basicp()->isEvent())
            && backp->width() && castSize(nodep) != castSize(nodep->varp())) {
            // Cast vars to IData first, else below has upper bits wrongly set
            //  CData x=3; out = (QData)(x<<30);
            insertCast(nodep, castSize(nodep));
        }
        nodep->user1(1);
    }
    void visit(AstNodeCCall* nodep) override {
        markCallArgs(nodep->argsp());
        iterateChildren(nodep);
    }
    void visit(AstConst* nodep) override {
        // Constants are of unknown size if smaller than 33 bits, because
        // we're too lazy to wrap every constant in the universe in
        // ((IData)#).
        nodep->user1(nodep->isQuad() || nodep->isWide() || nodep->isNull());
    }

    // Null dereference protection
    void visit(AstNullCheck* nodep) override {
        iterateChildren(nodep);
        nodep->user1(nodep->lhsp()->user1());
    }
    void visit(AstCMethodCall* nodep) override {
        markCallArgs(nodep->argsp());
        iterateChildren(nodep);
        ensureNullChecked(nodep->fromp());
        // V3Task passes results through output arguments
        UASSERT_OBJ(VN_IS(nodep->dtypep()->skipRefp(), VoidDType), nodep,
                    "Method call should not have a value");
        nodep->user1(true);
    }
    void visit(AstCMethodHard* nodep) override {
        iterateChildren(nodep);
        nodep->user1(!promotesToSignedInt(nodep));
    }
    void visit(AstMemberRef* nodep) override {
        iterateChildren(nodep);
        ensureNullChecked(nodep->fromp());
        nodep->user1(!promotesToSignedInt(nodep));
    }
    void visit(AstStructSel* nodep) override {
        iterateChildren(nodep);
        nodep->user1(!promotesToSignedInt(nodep));
    }

    // NOPs
    void visit(AstVar*) override {}

    //--------------------
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit CastVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~CastVisitor() override = default;
};

//######################################################################
// Cast class functions

void V3Cast::castAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { CastVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("cast", 0, dumpTreeEitherLevel() >= 3);
}
