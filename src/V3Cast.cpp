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

    // Cast the operands of 'nodep' whose C++ size affects its result
    void ensureCastOperands(AstNodeUniop* nodep) {
        using Subtype = AstNodeUniop::Subtype;
        switch (nodep->subtype()) {
        case Subtype::Negate:
        case Subtype::Not:
        case Subtype::Signed:
        case Subtype::Unsigned:  //
            ensureCast(nodep->lhsp());
            break;
        case Subtype::AcosD:
        case Subtype::AcoshD:
        case Subtype::AsinD:
        case Subtype::AsinhD:
        case Subtype::AtanD:
        case Subtype::AtanhD:
        case Subtype::AtoN:
        case Subtype::BitsToRealD:
        case Subtype::CCast:  // Handled by visit(AstCCast)
        case Subtype::CLog2:
        case Subtype::CastWrap:
        case Subtype::CeilD:
        case Subtype::CosD:
        case Subtype::CoshD:
        case Subtype::CountOnes:
        case Subtype::CvtPackString:
        case Subtype::ExpD:
        case Subtype::Extend:  // Self-casting
        case Subtype::ExtendS:  // Self-casting
        case Subtype::FEof:
        case Subtype::FGetC:
        case Subtype::FloorD:
        case Subtype::ISToRD:
        case Subtype::IToRD:
        case Subtype::IsUnbounded:
        case Subtype::IsUnknown:
        case Subtype::LenN:
        case Subtype::Log10D:
        case Subtype::LogD:
        case Subtype::LogNot:
        case Subtype::MostSetBitP1:
        case Subtype::NToI:
        case Subtype::NegateD:
        case Subtype::NullCheck:
        case Subtype::OneHot:
        case Subtype::OneHot0:
        case Subtype::RToIRoundS:
        case Subtype::RToIS:
        case Subtype::RealToBits:
        case Subtype::RedAnd:
        case Subtype::RedOr:
        case Subtype::RedXor:
        case Subtype::ResizeLValue:
        case Subtype::SinD:
        case Subtype::SinhD:
        case Subtype::SqrtD:
        case Subtype::TanD:
        case Subtype::TanhD:
        case Subtype::TimeImport:
        case Subtype::ToLowerN:
        case Subtype::ToStringN:
        case Subtype::ToUpperN:  //
            break;
        case Subtype::PostDec:
        case Subtype::PostInc:
        case Subtype::PreDec:
        case Subtype::PreInc:  //
            nodep->v3fatalSrc("Unexpected node type");
        }
    }
    void ensureCastOperands(AstNodeBiop* nodep) {
        using Subtype = AstNodeBiop::Subtype;
        switch (nodep->subtype()) {
        case Subtype::Add:
        case Subtype::Div:
        case Subtype::DivS:
        case Subtype::ModDiv:
        case Subtype::ModDivS:
        case Subtype::Mul:
        case Subtype::MulD:
        case Subtype::MulS:
        case Subtype::Sub:
            ensureCast(nodep->lhsp());
            ensureCast(nodep->rhsp());
            break;
        case Subtype::Pow:
        case Subtype::PowSS:
        case Subtype::PowSU:
        case Subtype::PowUS:
        case Subtype::ShiftL:
        case Subtype::ShiftLOvr:  //
            ensureCast(nodep->lhsp());
            break;
        case Subtype::AddD:
        case Subtype::And:
        case Subtype::ArraySel:
        case Subtype::AssocSel:
        case Subtype::Atan2D:
        case Subtype::BufIf1:
        case Subtype::CastDynamic:
        case Subtype::CompareNN:
        case Subtype::Concat:
        case Subtype::ConcatN:
        case Subtype::DistChiSquare:
        case Subtype::DistExponential:
        case Subtype::DistPoisson:
        case Subtype::DistT:
        case Subtype::DivD:
        case Subtype::DynArraySel:
        case Subtype::Eq:
        case Subtype::EqCase:
        case Subtype::EqD:
        case Subtype::EqN:
        case Subtype::EqT:
        case Subtype::EqWild:
        case Subtype::FGetS:
        case Subtype::FUngetC:
        case Subtype::GetcN:
        case Subtype::GetcRefN:
        case Subtype::Gt:
        case Subtype::GtD:
        case Subtype::GtN:
        case Subtype::GtS:
        case Subtype::Gte:
        case Subtype::GteD:
        case Subtype::GteN:
        case Subtype::GteS:
        case Subtype::HypotD:
        case Subtype::LogAnd:
        case Subtype::LogEq:
        case Subtype::LogIf:
        case Subtype::LogOr:
        case Subtype::Lt:
        case Subtype::LtD:
        case Subtype::LtN:
        case Subtype::LtS:
        case Subtype::Lte:
        case Subtype::LteD:
        case Subtype::LteN:
        case Subtype::LteS:
        case Subtype::Neq:
        case Subtype::NeqCase:
        case Subtype::NeqD:
        case Subtype::NeqN:
        case Subtype::NeqT:
        case Subtype::NeqWild:
        case Subtype::Or:
        case Subtype::PowD:
        case Subtype::QueueSel:
        case Subtype::Replicate:
        case Subtype::ReplicateN:
        case Subtype::SAnd:
        case Subtype::SIntersect:
        case Subtype::SOr:
        case Subtype::SThroughout:
        case Subtype::SWithin:
        case Subtype::Sel:
        case Subtype::ShiftR:  // LHS may be wider than the result
        case Subtype::ShiftROvr:  // LHS may be wider than the result
        case Subtype::ShiftRS:
        case Subtype::ShiftRSOvr:
        case Subtype::StreamL:
        case Subtype::StreamR:
        case Subtype::SubD:
        case Subtype::URandomRange:
        case Subtype::WildcardSel:
        case Subtype::WordSel:
        case Subtype::Xor:  //
            break;
        }
    }
    void ensureCastOperands(AstNodeTriop* nodep) {
        using Subtype = AstNodeTriop::Subtype;
        switch (nodep->subtype()) {
        case Subtype::Cond:
        case Subtype::DistErlang:
        case Subtype::DistNormal:
        case Subtype::DistUniform:
        case Subtype::PutcN:
        case Subtype::SliceSel:
        case Subtype::SubstrN:  //
            break;
        }
    }
    void ensureCastOperands(AstNodeQuadop* nodep) {
        using Subtype = AstNodeQuadop::Subtype;
        switch (nodep->subtype()) {
        case Subtype::CountBits:  //
            break;
        }
    }

    // VISITORS
    void visit(AstNodeUniop* nodep) override {
        iterateChildren(nodep);
        nodep->user1(nodep->lhsp()->user1());
        ensureCastOperands(nodep);
    }
    void visit(AstNodeBiop* nodep) override {
        iterateChildren(nodep);
        nodep->user1(nodep->lhsp()->user1() | nodep->rhsp()->user1());
        ensureCastOperands(nodep);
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
    }
    void visit(AstNodeTriop* nodep) override {
        iterateChildren(nodep);
        nodep->user1(nodep->lhsp()->user1() | nodep->rhsp()->user1() | nodep->thsp()->user1());
        ensureCastOperands(nodep);
    }
    void visit(AstNodeQuadop* nodep) override {
        iterateChildren(nodep);
        nodep->user1(nodep->lhsp()->user1() | nodep->rhsp()->user1() | nodep->thsp()->user1()
                     | nodep->fhsp()->user1());
        ensureCastOperands(nodep);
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
            ensureCastOperands(nodep);
        }
    }
    void visit(AstVarRef* nodep) override {
        const AstNode* const backp = nodep->backp();
        if (nodep->access().isReadOnly() && VN_IS(backp, NodeExpr) && !VN_IS(backp, CCast)
            && !VN_IS(backp, NodeCCall) && !VN_IS(backp, CMethodHard) && !VN_IS(backp, SFormatF)
            && !VN_IS(backp, ArraySel) && !VN_IS(backp, StructSel) && !VN_IS(backp, RedXor)
            && (nodep->varp()->basicp() && !nodep->varp()->basicp()->isForkSync()
                && !nodep->varp()->basicp()->isProcessRef() && !nodep->varp()->basicp()->isEvent())
            && backp->width() && castSize(nodep) != castSize(nodep->varp())) {
            // Cast vars to IData first, else below has upper bits wrongly set
            //  CData x=3; out = (QData)(x<<30);
            insertCast(nodep, castSize(nodep));
        }
        nodep->user1(1);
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
        iterateChildren(nodep);
        ensureNullChecked(nodep->fromp());
        nodep->user1(true);
    }
    void visit(AstCMethodHard* nodep) override {
        iterateChildren(nodep);
        nodep->user1(true);
    }
    void visit(AstMemberRef* nodep) override {
        iterateChildren(nodep);
        ensureNullChecked(nodep->fromp());
        nodep->user1(true);
    }
    void visit(AstStructSel* nodep) override {
        iterateChildren(nodep);
        nodep->user1(true);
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
