// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: AstNode sub-types representing data types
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
// This files contains all 'AstNode' sub-types that relate to the
// representation of data types.
//
//*************************************************************************

#ifndef VERILATOR_V3ASTNODEDTYPE_H_
#define VERILATOR_V3ASTNODEDTYPE_H_

#ifndef VERILATOR_V3AST_H_
#error "Use V3Ast.h as the include"
#include "V3Ast.h"  // This helps code analysis tools pick up symbols in V3Ast.h
#define VL_NOT_FINAL  // This #define fixes broken code folding in the CLion IDE
#endif

// === Abstract base node types (AstNode*) =====================================

class AstNodeDType VL_NOT_FINAL : public AstNode {
    // Ideally width() would migrate to BasicDType as that's where it makes sense,
    // but it's currently so prevalent in the code we leave it here.
    // Note the below members are included in AstTypeTable::Key lookups
    // dist-ast-dump-suppress  // Part of dumpSmall
    int m_width = 0;  // (also in AstTypeTable::Key) Bit width of operation
    // (also in AstTypeTable::Key) If unsized, bitwidth of minimum implementation
    // dist-ast-dump-suppress  // Part of dumpSmall
    int m_widthMin = 0;
    mutable uint64_t m_grains = 0;  // Cached 'grains()'
    // dist-ast-dump-suppress  // Part of dumpSmall
    VSigning m_numeric;  // (also in AstTypeTable::Key) Node is signed
    // dist-ast-dump-suppress  // Part of dumpSmall
    bool m_generic = false;  // Simple globally referenced type, don't garbage collect
    // Unique number assigned to each dtype during creation for IEEE matching
    static int s_uniqueNum;

protected:
    // CONSTRUCTORS
    AstNodeDType(VNType t, FileLine* fl)
        : AstNode{t, fl} {}

private:
    // METHODS
    const AstNodeDType* skipRefIterp(bool skipConst, bool skipEnum,
                                     bool assertOn = true) const VL_MT_STABLE;

protected:
    // METHODS
    virtual bool similarDTypeNode(const AstNodeDType* samep) const = 0;
    // Matching means IEEE 1800-2023 6.22.1 matching types, which defaults to similar
    virtual bool matchingDTypeNode(const AstNodeDType* samep) const {
        return similarDTypeNode(samep);
    }

public:
    ASTGEN_MEMBERS_AstNodeDType;
    // ACCESSORS
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
    virtual void dumpSmall(std::ostream& str) const VL_MT_STABLE;
    // Have a structure, union or enumeration cache declScope(), before it moves from there
    virtual void cacheDeclScope() const {}
    bool hasDType() const override VL_MT_SAFE { return true; }
    /// Require VlUnpacked, instead of [] for POD elements.
    /// A non-POD object is always compound, but some POD elements
    /// are compound when methods calls operate on object, or when
    /// under another compound-requiring object e.g. class
    virtual bool isCompound() const = 0;
    // Integral or packed, allowed inside a packed union/struct
    virtual bool isIntegralOrPacked() const { return !isCompound(); }
    // (Slow) recurse down to find basic data type
    virtual AstBasicDType* basicp() const VL_MT_STABLE = 0;
    // (Slow) Recurse over MemberDType|ParamTypeDType|RefDType|ConstDType|EnumDType to other type
    const AstNodeDType* skipRefp() const VL_MT_STABLE { return skipRefIterp(true, true); }
    AstNodeDType* skipRefp() VL_MT_STABLE {
        return const_cast<AstNodeDType*>(
            static_cast<const AstNodeDType*>(this)->skipRefIterp(true, true));
    }
    // (Slow) Recurse over MemberDType|ParamTypeDType|RefDType|ConstDType|EnumDType to other type,
    // Returns null if not resolved
    const AstNodeDType* skipRefOrNullp() const VL_MT_STABLE {
        return skipRefIterp(true, true, false);
    }
    AstNodeDType* skipRefOrNullp() VL_MT_STABLE {
        return const_cast<AstNodeDType*>(
            static_cast<const AstNodeDType*>(this)->skipRefIterp(true, true, false));
    }
    // (Slow) Recurse over MemberDType|ParamTypeDType|RefDType|EnumDType to ConstDType
    const AstNodeDType* skipRefToConstp() const { return skipRefIterp(false, true); }
    AstNodeDType* skipRefToConstp() {
        return const_cast<AstNodeDType*>(
            static_cast<const AstNodeDType*>(this)->skipRefIterp(false, true));
    }
    // (Slow) Recurse over MemberDType|ParamTypeDType|RefDType|ConstDType to EnumDType
    // if skipDerived is set to true then it calls skipDerivedDTypep() on the result
    const AstNodeDType* skipRefToEnump(const bool skipDerived = false) const {
        const AstNodeDType* const resultp = skipRefIterp(true, false);
        return skipDerived ? resultp->skipDerivedDTypep() : resultp;
    }
    AstNodeDType* skipRefToEnump(const bool skipDerived = false) {
        return const_cast<AstNodeDType*>(
            static_cast<const AstNodeDType*>(this)->skipRefToEnump(skipDerived));
    }
    // (Slow) Recurse over MemberDType|ParamTypeDType|RefDType|ConstDType to EnumDType,
    // Returns null if not resolved
    const AstNodeDType* skipRefToEnumOrNullp() const { return skipRefIterp(true, false, false); }
    // (Slow) Recurse over MemberDType|ParamTypeDType|RefDType to other type
    const AstNodeDType* skipRefToNonRefp() const { return skipRefIterp(false, false); }
    AstNodeDType* skipRefToNonRefp() {
        return const_cast<AstNodeDType*>(
            static_cast<const AstNodeDType*>(this)->skipRefIterp(false, false));
    }
    // Skips derived DType (which may be only an incomplete mock) to its original DType
    // Particularly important with derived enums since those have no itemps
    // Where original DType: is a two-state struct or enum
    // Where derived DType: is a four-state dtype (created artificially by V3Width) which
    // represents the two-state original dtype but with a four-state value domain. Derived DTypes
    // should only occur in expressions and never as a variable (unless it is an internal temporary
    // variable keeping some lifted expression). This is necessary for cases like:
    // ('x ? TWO_STATE_ENUM : TWO_STATE_ENUM_VAL2) - since result of this expression
    // is a two-state enum but contains an 'x in its value
    const AstNodeDType* skipDerivedDTypep() const;
    AstNodeDType* skipDerivedDTypep() {
        return const_cast<AstNodeDType*>(
            static_cast<const AstNodeDType*>(this)->skipDerivedDTypep());
    }
    // If array, returns element dtype, otherwise returns skipRef dtype
    // If skipRef is false, RefDTypes are not followed (safe before typedef linking)
    const AstNodeDType* elemDTypep(bool skipRef = true) const VL_MT_STABLE;
    AstNodeDType* elemDTypep(bool skipRef = true) VL_MT_STABLE {
        return const_cast<AstNodeDType*>(
            static_cast<const AstNodeDType*>(this)->elemDTypep(skipRef));
    }
    // (Slow) recurses - Structure alignment 1,2,4 or 8 bytes (arrays affect this)
    virtual int widthAlignBytes() const = 0;
    // (Slow) recurses - Width in bytes rounding up 1,2,4,8,12,...
    virtual int widthTotalBytes() const = 0;
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    // Iff has a non-null refDTypep(), as generic node function
    virtual AstNodeDType* virtRefDTypep() const { return nullptr; }
    // Iff has refDTypep(), set as generic node function
    virtual void virtRefDTypep(AstNodeDType* nodep) {}
    // Iff has a non-null second dtypep, as generic node function
    virtual AstNodeDType* virtRefDType2p() const { return nullptr; }
    // Iff has second dtype, set as generic node function
    virtual void virtRefDType2p(AstNodeDType* nodep) {}
    // Matching equivalence (IEEE 1800-2023 6.22.1). Calls skipRefToNonRefp() during comparisons.
    bool matchingDType(const AstNodeDType* samep) const;
    // Assignable equivalence.  Calls skipRefToNonRefp() during comparisons.
    bool similarDType(const AstNodeDType* samep) const;
    // Iff has a non-null subDTypep(), as generic node function
    virtual AstNodeDType* subDTypep() const VL_MT_STABLE { return nullptr; }
    virtual AstNodeDType* subDType2p() const VL_MT_STABLE { return nullptr; }
    virtual bool isAggregateType() const { return false; }
    // True for unpacked, dynamic, queue, and associative arrays (not packed arrays)
    bool isNonPackedArray() const;
    // DPI representation of this type, or of its elements if an unpacked array
    bool isDpiBitVec() const;  // DPI uses svBitVecVal
    bool isDpiLogicVec() const;  // DPI uses svLogicVecVal
    bool isDpiPrimitive() const { return !isDpiBitVec() && !isDpiLogicVec(); }
    virtual bool isFourstate() const;
    // Originally four-state, converted by V3Unknown to two-state domain
    virtual bool mimicsFourstate() const VL_MT_STABLE;
    // Ideally an IEEE $typename
    virtual string prettyDTypeName(bool) const { return prettyTypeNameQ(); }
    string prettyDTypeNameQ(bool full = false) const { return "'" + prettyDTypeName(full) + "'"; }
    string stateDTypeName() const { return this->isFourstate() ? "(4-state)" : "(2-state)"; }
    //
    // Changing the width may confuse the data type resolution, so must clear
    // TypeTable cache after use.
    void widthForce(int width, int widthMin) {
        m_width = width;
        m_widthMin = widthMin;
    }
    // For backward compatibility inherit width and signing from the subDType/base type
    void widthFromSub(const AstNodeDType* nodep) {
        m_width = nodep->m_width;
        m_widthMin = nodep->m_widthMin;
        m_numeric = nodep->m_numeric;
    }
    //
    int width() const VL_MT_STABLE { return m_width; }
    void numeric(VSigning flag) { m_numeric = flag; }
    bool isSigned() const VL_MT_STABLE { return m_numeric.isSigned(); }
    bool isNosign() const VL_MT_SAFE { return m_numeric.isNosign(); }
    VSigning numeric() const VL_MT_STABLE { return m_numeric; }
    int widthWords() const VL_MT_STABLE { return VL_WORDS_I(width()); }
    int widthMin() const VL_MT_STABLE {  // If sized, the size,
                                         // if unsized the min digits to represent it
        return m_widthMin ? m_widthMin : m_width;
    }
    int widthPow2() const;
    void widthMinFromWidth() { m_widthMin = m_width; }
    bool widthSized() const VL_MT_SAFE { return !m_widthMin || m_widthMin == m_width; }
    bool generic() const VL_MT_SAFE { return m_generic; }
    void generic(bool flag) { m_generic = flag; }
    std::pair<uint32_t, uint32_t> dimensions(bool includeBasic) const;
    uint32_t arrayUnpackedElements() const;  // 1, or total multiplication of all dimensions
    // Size in 'grains'. Grains are a flattened index space over a type, defined recursively:
    //   - A packed type has one grain per bit.
    //   - An unpacked array has the grains of its elements, in order.
    //   - An unpacked struct has the grains of its members, in order.
    //   - Any other type (unpacked union, string, dynamically sized type, etc.) is one grain.
    // This allows tracking statically sized variables at a finer 'granularity'.
    uint64_t grains() const;
    // Fixed aggregate streaming properties
    bool isStreamableFixedAggregate() const;
    // Whether is a string, or an unpacked array or structure containing one
    bool containsString() const;
    bool containsUnpackedStruct() const;
    int widthStream() const;
    string vlEnumType() const;  // Return VerilatedVarType: VLVT_UINT32, etc
    string vlEnumPackedAgg() const;  // Return VLVF_PACKED_AGG etc flags, or empty
    static int uniqueNumInc() { return ++s_uniqueNum; }
    const char* charIQWN() const {
        return (isString() ? "N" : isWide() ? "W" : isDouble() ? "D" : isQuad() ? "Q" : "I");
    }
    string cType(const string& name, bool forFunc, bool isRef, bool packed = false) const;
    // Represents a C++ LiteralType? (can be constexpr)
    bool isLiteralType() const VL_MT_STABLE;
    // C++ type (as emitted by cType) is trivially default constructible and destructible?
    bool isTriviallyConstructible() const VL_MT_STABLE;
    virtual bool isDynamicallySized() const { return false; }

private:
    class CTypeRecursed;
    CTypeRecursed cTypeRecurse(bool compound, bool packed) const;
};
class AstNodeArrayDType VL_NOT_FINAL : public AstNodeDType {
    // Array data type, ie "some_dtype var_name [2:0]"
    // @astgen op1 := childDTypep : Optional[AstNodeDType] // moved to refDTypep() in V3Width
    // @astgen op2 := rangep : Optional[AstRange] // array bounds
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
    AstNode* rangenp() const { return reinterpret_cast<AstNode*>(rangep()); }

protected:
    AstNodeArrayDType(VNType t, FileLine* fl)
        : AstNodeDType{t, fl} {}

public:
    ASTGEN_MEMBERS_AstNodeArrayDType;
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
    void dumpSmall(std::ostream& str) const override;
    const char* broken() const override {
        BROKEN_RTN(!((m_refDTypep && !childDTypep()) || (!m_refDTypep && childDTypep())));
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override {
        const AstNodeArrayDType* const asamep = VN_DBG_AS(samep, NodeArrayDType);
        return hi() == asamep->hi() && rangenp()->sameTree(asamep->rangenp())
               && subDTypep() == asamep->subDTypep();
    }  // HashedDT doesn't recurse, so need to check children
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        const AstNodeArrayDType* const asamep = VN_DBG_AS(samep, NodeArrayDType);
        return elementsConst() == asamep->elementsConst()
               && subDTypep()->similarDType(asamep->subDTypep());
    }
    bool matchingDTypeNode(const AstNodeDType* samep) const override {
        const AstNodeArrayDType* const asamep = VN_DBG_AS(samep, NodeArrayDType);
        return left() == asamep->left() && right() == asamep->right()
               && subDTypep()->matchingDType(asamep->subDTypep());
    }
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE {
        return subDTypep()->basicp();
    }  // (Slow) recurse down to find basic data type
    int widthAlignBytes() const override { return subDTypep()->widthAlignBytes(); }
    int widthTotalBytes() const override {
        return elementsConst() * subDTypep()->widthTotalBytes();
    }
    inline int left() const VL_MT_STABLE;
    inline int right() const VL_MT_STABLE;
    inline int hi() const VL_MT_STABLE;
    inline int lo() const VL_MT_STABLE;
    inline int elementsConst() const VL_MT_STABLE;
    inline VNumRange declRange() const VL_MT_STABLE;
};
class AstNodeUOrStructDType VL_NOT_FINAL : public AstNodeDType {
    // A struct or union; common handling
    // @astgen op1 := membersp : List[AstMemberDType]
    //
    // @astgen ptr := m_classOrPackagep : Optional[AstNodeModule]  // Package emitted with
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Equivalent BasicDType if packed
    // @astgen ptr := m_originalDTypep : Optional[AstNodeUOrStructDType]  // Base DType from which
    //                                                                       this is derived
    string m_name;  // Name from upper typedef, if any
    string m_typedefName;  // Typedef's dtypeName() once moved off the typedef declaring it
    // Cached declScope(). Not copied, as a clone may be in another scope, nor in sameNode().
    mutable string m_declScope;
    const int m_uniqueNum;  // Unique ID distinguishing this dtype instance, for hashing/naming
    bool m_packed;  // Packed struct/union, else unpacked
    bool m_isFourstate = false;  // V3Width computes; true if any member is 4-state
    bool m_mimicsFourstate = false;  // Optimized to 2-state from an originally 4-state type
    bool m_constrainedRand = false;  // True if struct has constraint expression
    bool m_emitToString = false;  // Generate to_string() for this struct/union if set

protected:
    AstNodeUOrStructDType(VNType t, FileLine* fl, VSigning numericUnpack)
        : AstNodeDType{t, fl}
        , m_uniqueNum{uniqueNumInc()}
        , m_refDTypep{nullptr}
        , m_originalDTypep{nullptr} {
        // VSigning::NOSIGN overloaded to indicate not packed
        m_packed = (numericUnpack != VSigning::NOSIGN);
        numeric(VSigning::fromBool(numericUnpack.isSigned()));
    }
    AstNodeUOrStructDType(const AstNodeUOrStructDType& other)
        : AstNodeDType{other}
        , m_name{other.m_name}
        , m_typedefName{other.m_typedefName}
        , m_uniqueNum{uniqueNumInc()}
        , m_packed{other.m_packed}
        , m_isFourstate{other.m_isFourstate}
        , m_mimicsFourstate{other.m_mimicsFourstate}
        , m_refDTypep{other.m_refDTypep}
        , m_originalDTypep{nullptr} {}

public:
    ASTGEN_MEMBERS_AstNodeUOrStructDType;
    const char* broken() const override;
    inline int nMembers() const;
    int uniqueNum() const { return m_uniqueNum; }
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
    string prettyDTypeName(bool) const override;
    bool isCompound() const override { return !packed(); }
    AstBasicDType* basicp() const override VL_MT_STABLE { return VN_AS(m_refDTypep, BasicDType); }
    void refDTypep(AstNodeDType* const dtypep) {
        UASSERT_OBJ(packed(), this, "Only packed union/struct have their integral counterparts");
        m_refDTypep = dtypep;
    }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    AstNodeDType* virtRefDType2p() const override { return m_originalDTypep; }
    AstNodeDType* subDTypep() const override VL_MT_STABLE { return m_refDTypep; }
    // (Slow) recurses - Structure alignment 1,2,4 or 8 bytes (arrays affect this)
    int widthAlignBytes() const override;
    // (Slow) recurses - Width in bytes rounding up 1,2,4,8,12,...
    int widthTotalBytes() const override;
    bool similarDTypeNode(const AstNodeDType* samep) const override;
    string name() const override VL_MT_STABLE { return m_name; }
    void name(const string& flag) override { m_name = flag; }
    // Keep the name the typedef declaring it gives, as it moves off it to the type table
    void typedefName(const string& name) { m_typedefName = name; }
    void cacheDeclScope() const override {
        if (m_declScope.empty()) m_declScope = declScopeLoop();
    }
    const string& declScope() const {  // See declScopeLoop()
        cacheDeclScope();
        return m_declScope;
    }
    // Name of the C structure for DPI, empty if no typedef names it, so declared where used
    string dpiName() const;
    // C typedef of the unpacked structure for DPI (IEEE 1800-2023 H.7.3)
    string dpiTypedef() const;
    bool packed() const VL_MT_SAFE { return m_packed; }
    void packed(bool flag) { m_packed = flag; }
    // packed() but as don't support unpacked, presently all structs
    static bool packedUnsup() { return true; }
    void isFourstate(bool flag) { m_isFourstate = flag; }
    bool isFourstate() const override VL_MT_SAFE { return m_isFourstate; }
    void mimicsFourstate(bool flag) { m_mimicsFourstate = flag; }
    // Originally four-state, converted by V3Unknown to two-state domain
    bool mimicsFourstate() const override VL_MT_STABLE { return m_mimicsFourstate; }
    static int lo() VL_MT_STABLE { return 0; }
    int hi() const VL_MT_STABLE {
        return dtypep()->width() - 1;
    }  // Packed classes look like arrays
    VNumRange declRange() const VL_MT_STABLE { return VNumRange{hi(), lo()}; }
    AstNodeModule* classOrPackagep() const { return m_classOrPackagep; }
    void classOrPackagep(AstNodeModule* classpackagep) { m_classOrPackagep = classpackagep; }
    bool isConstrainedRand() const { return m_constrainedRand; }
    void markConstrainedRand(bool flag) { m_constrainedRand = flag; }
    bool emitToString() const { return m_emitToString; }
    void setEmitToString() { m_emitToString = true; }
    bool isAggregateType() const override { return !packed(); }
    AstNodeUOrStructDType* originalDTypep() const { return m_originalDTypep; }
    const AstNodeUOrStructDType* originalOrThisDTypep() const {
        return m_originalDTypep ? m_originalDTypep : this;
    }
    AstNodeUOrStructDType* originalOrThisDTypep() {
        return m_originalDTypep ? m_originalDTypep : this;
    }
    void originalDTypep(AstNodeUOrStructDType* const originalDTypep) {
        m_originalDTypep = originalDTypep;
    }
};

// === Concrete node types =====================================================

// === AstNode ===
class AstEnumItem final : public AstNode {
    // @astgen op1 := rangep : Optional[AstRange] // Range for name appending
    // @astgen op2 := valuep : Optional[AstNodeExpr]
    string m_name;  // Name of item

public:
    // Parents: ENUM
    AstEnumItem(FileLine* fl, const string& name, AstRange* rangep, AstNodeExpr* valuep)
        : ASTGEN_SUPER_EnumItem(fl)
        , m_name{name} {
        this->rangep(rangep);
        this->valuep(valuep);
    }
    ASTGEN_MEMBERS_AstEnumItem;
    string name() const override VL_MT_STABLE { return m_name; }
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    bool hasDType() const override VL_MT_SAFE { return true; }
    void name(const string& flag) override { m_name = flag; }
};

// === AstNodeDType ===
class AstAssocArrayDType final : public AstNodeDType {
    // Associative array data type, ie "[some_dtype]"
    // @astgen op1 := childDTypep : Optional[AstNodeDType] // moved to refDTypep() in V3Width
    // @astgen op2 := keyChildDTypep : Optional[AstNodeDType]
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
    // @astgen ptr := m_keyDTypep : Optional[AstNodeDType]  // Keys of this type (post-width)
public:
    AstAssocArrayDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp, AstNodeDType* keyDtp)
        : ASTGEN_SUPER_AssocArrayDType(fl) {
        childDTypep(dtp);  // Only for parser
        keyChildDTypep(keyDtp);  // Only for parser
        refDTypep(nullptr);
        keyDTypep(nullptr);
        dtypep(nullptr);  // V3Width will resolve
    }
    AstAssocArrayDType(FileLine* fl, AstNodeDType* dtp, AstNodeDType* keyDtp)
        : ASTGEN_SUPER_AssocArrayDType(fl) {
        refDTypep(dtp);
        keyDTypep(keyDtp);
        dtypep(dtp);
    }
    ASTGEN_MEMBERS_AstAssocArrayDType;
    const char* broken() const override {
        BROKEN_RTN(!((m_refDTypep && !childDTypep()) || (!m_refDTypep && childDTypep())));
        BROKEN_RTN(!((m_keyDTypep && !childDTypep()) || (!m_keyDTypep && childDTypep())));
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override {
        const AstAssocArrayDType* const asamep = VN_DBG_AS(samep, AssocArrayDType);
        if (!asamep->subDTypep()) return false;
        if (!asamep->keyDTypep()) return false;
        return (subDTypep() == asamep->subDTypep() && keyDTypep() == asamep->keyDTypep());
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        const AstAssocArrayDType* const asamep = VN_DBG_AS(samep, AssocArrayDType);
        return asamep->subDTypep() && subDTypep()->similarDType(asamep->subDTypep())
               && asamep->keyDTypep() && keyDTypep()->similarDType(asamep->keyDTypep());
    }
    bool matchingDTypeNode(const AstNodeDType* samep) const override {
        const AstAssocArrayDType* const asamep = VN_DBG_AS(samep, AssocArrayDType);
        return subDTypep()->matchingDType(asamep->subDTypep())
               && keyDTypep()->matchingDType(asamep->keyDTypep());
    }
    string prettyDTypeName(bool full) const override;
    void dumpSmall(std::ostream& str) const override;
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* getChild2DTypep() const override { return keyChildDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    AstNodeDType* subDType2p() const override VL_MT_STABLE {
        return m_keyDTypep ? m_keyDTypep : keyChildDTypep();
    }
    bool isAggregateType() const override { return true; }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    AstNodeDType* virtRefDType2p() const override { return m_keyDTypep; }
    void virtRefDType2p(AstNodeDType* nodep) override { keyDTypep(nodep); }
    //
    AstNodeDType* keyDTypep() const VL_MT_STABLE {
        return m_keyDTypep ? m_keyDTypep : keyChildDTypep();
    }
    void keyDTypep(AstNodeDType* nodep) { m_keyDTypep = nodep; }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return subDTypep()->widthAlignBytes(); }
    int widthTotalBytes() const override { return subDTypep()->widthTotalBytes(); }
    bool isCompound() const override { return true; }
    bool isDynamicallySized() const override { return true; }
};
class AstBasicDType final : public AstNodeDType {
    // Builtin atomic/vectored data type
    // @astgen op1 := rangep : Optional[AstRange] // Range of variable
    struct Members final {
        VBasicDTypeKwd m_keyword;  // (also in VBasicTypeKey) What keyword created basic type
        // dist-ast-dump-suppress  // Part of dumpSmall
        VNumRange m_nrange;  // (also in VBasicTypeKey) Numeric msb/lsb (if non-opaque keyword)
        bool operator==(const Members& rhs) const {
            return rhs.m_keyword == m_keyword && rhs.m_nrange == m_nrange;
        }
    } m;
    // See also in AstNodeDType: m_width, m_widthMin, m_numeric(issigned)
public:
    AstBasicDType(FileLine* fl, VBasicDTypeKwd kwd, const VSigning& signst = VSigning::NOSIGN)
        : ASTGEN_SUPER_BasicDType(fl) {
        init(kwd, signst, 0, -1, nullptr);
    }
    AstBasicDType(FileLine* fl, VFlagLogicPacked, int wantwidth)
        : ASTGEN_SUPER_BasicDType(fl) {
        init(VBasicDTypeKwd::LOGIC, VSigning::NOSIGN, wantwidth, -1, nullptr);
    }
    AstBasicDType(FileLine* fl, VFlagLogic2StatePacked, int wantwidth)
        : ASTGEN_SUPER_BasicDType(fl) {
        init(VBasicDTypeKwd::LOGIC2STATE, VSigning::NOSIGN, wantwidth, -1, nullptr);
    }
    AstBasicDType(FileLine* fl, VFlagBitPacked, int wantwidth)
        : ASTGEN_SUPER_BasicDType(fl) {
        init(VBasicDTypeKwd::BIT, VSigning::NOSIGN, wantwidth, -1, nullptr);
    }
    AstBasicDType(FileLine* fl, VBasicDTypeKwd kwd, VSigning numer, int wantwidth, int widthmin)
        : ASTGEN_SUPER_BasicDType(fl) {
        init(kwd, numer, wantwidth, widthmin, nullptr);
    }
    AstBasicDType(FileLine* fl, VBasicDTypeKwd kwd, VSigning numer, VNumRange range, int widthmin)
        : ASTGEN_SUPER_BasicDType(fl) {
        init(kwd, numer, range.elements(), widthmin, nullptr);
        m.m_nrange = range;  // as init() presumes lsb==0, but range.lsb() might not be
    }
    // See also addRange in verilog.y
private:
    void init(VBasicDTypeKwd kwd, VSigning numer, int wantwidth, int wantwidthmin,
              AstRange* rangep);

public:
    ASTGEN_MEMBERS_AstBasicDType;
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
    // width/widthMin/numeric compared elsewhere
    bool sameNode(const AstNode* samep) const override;
    bool similarDTypeNode(const AstNodeDType* samep) const override;
    bool matchingDTypeNode(const AstNodeDType* samep) const override;
    string name() const override VL_MT_STABLE { return m.m_keyword.typeName(); }
    string prettyDTypeName(bool full) const override;
    const char* broken() const override {
        BROKEN_RTN(dtypep() != this);
        BROKEN_RTN(v3Global.widthMinUsage() == VWidthMinUsage::VERILOG_WIDTH
                   && widthMin() > width());
        return nullptr;
    }
    void setSignedState(const VSigning& signst) {
        // Note NOSIGN does NOT change the state; this is required by the parser
        if (signst == VSigning::UNSIGNED) {
            numeric(signst);
        } else if (signst == VSigning::SIGNED) {
            numeric(signst);
        }
    }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return (AstBasicDType*)this; }
    // (Slow) recurses - Structure alignment 1,2,4 or 8 bytes (arrays affect this)
    int widthAlignBytes() const override;
    // (Slow) recurses - Width in bytes rounding up 1,2,4,8,12,...
    int widthTotalBytes() const override;
    bool isFourstate() const override { return keyword().isFourstate(); }
    // Originally four-state, converted by V3Unknown to two-state domain
    bool mimicsFourstate() const override VL_MT_STABLE { return keyword().mimicsFourstate(); }
    VBasicDTypeKwd keyword() const VL_MT_SAFE {  // Avoid using - use isSomething accessors instead
        return m.m_keyword;
    }
    bool isBitLogic() const { return keyword().isBitLogic(); }
    bool isBit() const { return keyword().isBit(); }
    bool isCHandle() const VL_MT_STABLE { return keyword().isCHandle(); }
    bool isDouble() const VL_MT_STABLE { return keyword().isDouble(); }
    bool isEvent() const VL_MT_STABLE { return keyword() == VBasicDTypeKwd::EVENT; }
    bool isForkSync() const VL_MT_SAFE { return keyword() == VBasicDTypeKwd::FORK_SYNC; }
    bool isProcessRef() const VL_MT_SAFE { return keyword() == VBasicDTypeKwd::PROCESS_REFERENCE; }
    bool isDelayScheduler() const VL_MT_SAFE {
        return keyword() == VBasicDTypeKwd::DELAY_SCHEDULER;
    }
    bool isTriggerScheduler() const VL_MT_SAFE {
        return keyword() == VBasicDTypeKwd::TRIGGER_SCHEDULER;
    }
    bool isDynamicTriggerScheduler() const VL_MT_SAFE {
        return keyword() == VBasicDTypeKwd::DYNAMIC_TRIGGER_SCHEDULER;
    }
    bool isNbaGenericQueue() const VL_MT_SAFE {
        return keyword() == VBasicDTypeKwd::NBA_GENERIC_QUEUE;
    }
    bool isRandomGenerator() const VL_MT_SAFE {
        return keyword() == VBasicDTypeKwd::RANDOM_GENERATOR;
    }
    bool isStdRandomGenerator() const VL_MT_SAFE {
        return keyword() == VBasicDTypeKwd::RANDOM_STDGENERATOR;
    }
    bool isCovergroupInstHandle() const VL_MT_SAFE {
        return keyword() == VBasicDTypeKwd::COVERGROUP_INSTHANDLE;
    }
    bool isOpaque() const VL_MT_SAFE { return keyword().isOpaque(); }
    bool isString() const VL_MT_STABLE { return keyword().isString(); }
    bool isZeroInit() const { return keyword().isZeroInit(); }
    bool isRanged() const { return rangep() || m.m_nrange.ranged(); }
    bool isDpiCLayout() const {
        return keyword().isDpiCLayout()
               || (keyword().isSameish(VBasicDTypeKwd::LOGIC) && !isRanged());
    }
    // Generally the lo/hi/left/right funcs should be used instead of nrange()
    const VNumRange& nrange() const { return m.m_nrange; }
    inline int hi() const;
    inline int lo() const;
    inline int elements() const;
    int left() const { return ascending() ? lo() : hi(); }  // How to show a declaration
    int right() const { return ascending() ? hi() : lo(); }
    inline bool ascending() const;
    bool implicit() const { return keyword() == VBasicDTypeKwd::LOGIC_IMPLICIT; }
    bool untyped() const { return keyword() == VBasicDTypeKwd::UNTYPED; }
    VNumRange declRange() const { return isRanged() ? VNumRange{left(), right()} : VNumRange{}; }
    void cvtRangeConst();  // Convert to smaller representation
    bool isCompound() const override { return isString(); }
    bool isDynamicallySized() const override { return isString(); }
    bool isIntegralOrPacked() const override { return keyword().isIntNumeric(); }
};
class AstBracketArrayDType final : public AstNodeDType {
    // Associative/Queue/Normal array data type, ie "[dtype_or_expr]"
    // only for early parsing then becomes another data type
    // @astgen op1 := childDTypep : Optional[AstNodeDType] // moved to refDTypep() in V3Width
    // @astgen op2 := elementsp : AstNode  // Number of elements in array
public:
    AstBracketArrayDType(FileLine* fl, VFlagChildDType, AstNodeDType* childDTypep,
                         AstNode* elementsp)
        : ASTGEN_SUPER_BracketArrayDType(fl) {
        this->childDTypep(childDTypep);
        this->elementsp(elementsp);
    }
    ASTGEN_MEMBERS_AstBracketArrayDType;
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    AstNodeDType* subDTypep() const override VL_MT_STABLE { return childDTypep(); }
    // METHODS
    // Will be removed in V3Width, which relies on this
    // being a child not a dtype pointed node
    bool maybePointedTo() const override VL_MT_SAFE { return false; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { V3ERROR_NA_RETURN(0); }
    int widthTotalBytes() const override { V3ERROR_NA_RETURN(0); }
    bool isCompound() const override { return true; }
};
class AstCDType final : public AstNodeDType {
    // Raw "C" data type passed directly to output
    string m_name;  // Name of data type, printed when do V3EmitC
public:
    AstCDType(FileLine* fl, const string& name)
        : ASTGEN_SUPER_CDType(fl)
        , m_name{name} {
        dtypep(this);
    }

    ASTGEN_MEMBERS_AstCDType;
    bool sameNode(const AstNode* samep) const override {
        const AstCDType* const asamep = VN_DBG_AS(samep, CDType);
        return m_name == asamep->m_name;
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override { return sameNode(samep); }
    string name() const override VL_MT_STABLE { return m_name; }
    string prettyDTypeName(bool) const override { return m_name; }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 8; }  // Assume
    int widthTotalBytes() const override { return 8; }  // Assume
    bool isCompound() const override { return true; }
    // Return the global runtime type storing the requested number of bits.
    static string typeToHold(int width) {
        if (width <= 8) return "::CData";
        if (width <= 16) return "::SData";
        if (width <= VL_IDATASIZE) return "::IData";
        if (width <= VL_QUADSIZE) return "::QData";

        return "::VlWide<" + std::to_string(VL_WORDS_I(width)) + ">";
    }
};
class AstClassRefDType final : public AstNodeDType {
    // Reference to a class
    // @astgen op1 := paramsp: List[AstPin]
    //
    // @astgen ptr := m_classp : Optional[AstClass]  // data type pointed to, BELOW the AstTypedef
    // @astgen ptr := m_classOrPackagep : Optional[AstNodeModule]  // Package hierarchy
    bool m_rawPointer = false;  // Emit as a non-owning C++ pointer rather than VlClassRef
public:
    AstClassRefDType(FileLine* fl, AstClass* classp, AstPin* paramsp)
        : ASTGEN_SUPER_ClassRefDType(fl)
        , m_classp{classp} {
        dtypep(this);
        addParamsp(paramsp);
    }
    ASTGEN_MEMBERS_AstClassRefDType;
    // METHODS
    bool sameNode(const AstNode* samep) const override {
        const AstClassRefDType* const asamep = VN_DBG_AS(samep, ClassRefDType);
        return (m_classp == asamep->m_classp && m_classOrPackagep == asamep->m_classOrPackagep
                && m_rawPointer == asamep->m_rawPointer);
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override;
    void dump(std::ostream& str = std::cout) const override;
    void dumpJson(std::ostream& str = std::cout) const override;
    void dumpSmall(std::ostream& str) const override;
    string prettyDTypeName(bool full) const override;
    string prettyNameMsg() const override;
    string name() const override VL_MT_STABLE;
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 0; }
    int widthTotalBytes() const override { return 0; }
    AstNodeDType* virtRefDTypep() const override { return nullptr; }
    void virtRefDTypep(AstNodeDType* nodep) override {}
    AstNodeDType* subDTypep() const override VL_MT_STABLE { return nullptr; }
    AstNodeModule* classOrPackagep() const { return m_classOrPackagep; }
    void classOrPackagep(AstNodeModule* nodep) { m_classOrPackagep = nodep; }
    AstClass* classp() const VL_MT_STABLE { return m_classp; }
    void classp(AstClass* nodep) { m_classp = nodep; }
    bool rawPointer() const { return m_rawPointer; }
    void rawPointer(bool flag) { m_rawPointer = flag; }
    static void selfTest();
    bool isCompound() const override { return true; }
};
class AstClosurePoolDType final : public AstNodeDType {
    // Run-time closure pool
    // @astgen ptr := m_subDTypep : AstStructDType  // Type of the closures
public:
    AstClosurePoolDType(FileLine* fl, AstStructDType* subDTypep)
        : ASTGEN_SUPER_ClosurePoolDType(fl)
        , m_subDTypep{subDTypep} {
        dtypep(this);
    }
    ASTGEN_MEMBERS_AstClosurePoolDType;
    const char* broken() const override;
    inline AstNodeDType* subDTypep() const override VL_MT_STABLE;
    bool sameNode(const AstNode* samep) const override {
        return m_subDTypep == VN_DBG_AS(samep, ClosurePoolDType)->m_subDTypep;
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 8; }
    int widthTotalBytes() const override { return 32; }
    bool isCompound() const override { return true; }
};
class AstConstDType final : public AstNodeDType {
    // const data type, ie "const some_dtype var_name [2:0]"
    // ConstDType are removed in V3LinkLValue and become AstVar::isConst.
    // When more generic types are supported AstConstDType will be propagated further.
    // @astgen op1 := childDTypep : Optional[AstNodeDType]
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Inherit from this base data type
public:
    AstConstDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp)
        : ASTGEN_SUPER_ConstDType(fl) {
        childDTypep(dtp);  // Only for parser
        refDTypep(nullptr);  // V3Width will resolve
        dtypep(nullptr);  // V3Width will resolve
        widthFromSub(subDTypep());
    }
    ASTGEN_MEMBERS_AstConstDType;
    const char* broken() const override {
        BROKEN_RTN(!((m_refDTypep && !childDTypep()) || (!m_refDTypep && childDTypep())));
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override {
        const AstConstDType* const sp = VN_DBG_AS(samep, ConstDType);
        return (m_refDTypep == sp->m_refDTypep);
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        return skipRefp()->similarDType(samep->skipRefp());
    }
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return subDTypep()->basicp(); }
    int widthAlignBytes() const override { return subDTypep()->widthAlignBytes(); }
    int widthTotalBytes() const override { return subDTypep()->widthTotalBytes(); }
    bool isCompound() const override {
        v3fatalSrc("call isCompound on subdata type, not reference");
        return false;
    }
};
class AstConstraintRefDType final : public AstNodeDType {
    // For e.g. a reference to constraint for constraint_mode
public:
    explicit AstConstraintRefDType(FileLine* fl)
        : ASTGEN_SUPER_ConstraintRefDType(fl) {
        dtypep(this);
    }
    ASTGEN_MEMBERS_AstConstraintRefDType;
    bool hasDType() const override VL_MT_SAFE { return true; }
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    bool undead() const override { return true; }
    AstNodeDType* subDTypep() const override VL_MT_STABLE { return nullptr; }
    AstNodeDType* virtRefDTypep() const override { return nullptr; }
    void virtRefDTypep(AstNodeDType* nodep) override {}
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 1; }
    int widthTotalBytes() const override { return 1; }
    bool isCompound() const override { return false; }
};
class AstCoverCrossDType final : public AstNodeDType {
    // Borrowed pointer to VlCoverCrossT<...> or construction-time VlCoverCrossDyn.
    const uint32_t m_dimensions;
    const uint32_t m_tuples;  // Fixed capacity number of cross tuples (VlCoverCrossT's Tuples)
    const uint32_t m_bins;  // Fixed capacity number of explicit bins (VlCoverCrossT's Bins)
    const uint32_t m_autoBins;  // Fixed capacity number of auto bins (VlCoverCrossT's AutoBins)
    const uint64_t m_binWords;  // Fixed capacity selection words (VlCoverCrossT's BinWords)
    const bool m_dynamic;  // Bin layout is determined at covergroup construction

public:
    AstCoverCrossDType(FileLine* fl, uint32_t dimensions, uint32_t tuples, uint32_t bins,
                       uint32_t autoBins, uint64_t binWords, bool dynamic = false)
        : ASTGEN_SUPER_CoverCrossDType(fl)
        , m_dimensions{dimensions}
        , m_tuples{tuples}
        , m_bins{bins}
        , m_autoBins{autoBins}
        , m_binWords{binWords}
        , m_dynamic{dynamic} {
        dtypep(this);
    }
    ASTGEN_MEMBERS_AstCoverCrossDType;
    const char* broken() const override {
        BROKEN_RTN(m_dimensions == 0);
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override {  // LCOV_EXCL_START
        const AstCoverCrossDType* const sp = VN_DBG_AS(samep, CoverCrossDType);
        return dimensions() == sp->dimensions() && tuples() == sp->tuples() && bins() == sp->bins()
               && autoBins() == sp->autoBins() && binWords() == sp->binWords()
               && isDynamic() == sp->isDynamic();
    }  // LCOV_EXCL_STOP
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
    void dumpSmall(std::ostream& str) const override;
    uint32_t dimensions() const { return m_dimensions; }
    uint32_t tuples() const { return m_tuples; }
    uint32_t bins() const { return m_bins; }
    uint32_t autoBins() const { return m_autoBins; }
    uint64_t binWords() const { return m_binWords; }
    bool isDynamic() const { return m_dynamic; }
    string cppTemplateArgs() const;
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return sizeof(void*); }
    int widthTotalBytes() const override { return sizeof(void*); }
    bool isCompound() const override { return true; }
};
class AstCoverpointDType final : public AstNodeDType {
    // Borrowed pointer to a covergroup coverpoint runtime, 'VlCoverpointT<hitBound>*'.
    // Follows pattern of AstQueueDType in capturing the compile-time max bin overlap
    // template argument.
    uint32_t m_hitBound;  // VlCoverpointT<> template argument; hit list size, >= 1
public:
    AstCoverpointDType(FileLine* fl, uint32_t hitBound)
        : ASTGEN_SUPER_CoverpointDType(fl)
        , m_hitBound{hitBound} {
        dtypep(this);
    }
    ASTGEN_MEMBERS_AstCoverpointDType;
    const char* broken() const override {
        BROKEN_RTN(m_hitBound < 1);
        return nullptr;
    }
    // V3Covergroup interns these one-per-hitBound into the type table, so identity is
    // equality; there is never a second node with the same bound to compare against.
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    void dumpSmall(std::ostream& str) const override;
    // ACCESSORS
    uint32_t hitBound() const { return m_hitBound; }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return sizeof(void*); }
    int widthTotalBytes() const override { return sizeof(void*); }
    bool isCompound() const override { return true; }
};
class AstDefImplicitDType final : public AstNodeDType {
    // For parsing enum/struct/unions that are declared with a variable rather than typedef
    // This allows "var enum {...} a,b" to share the enum definition for both variables
    // After link, these become typedefs
    // @astgen op1 := childDTypep : Optional[AstNodeDType]
    string m_name;  // Data type name
    const int m_uniqueNum;  // Unique ID distinguishing this dtype instance, for hashing/naming

public:
    AstDefImplicitDType(FileLine* fl, const string& name, VFlagChildDType, AstNodeDType* dtp)
        : ASTGEN_SUPER_DefImplicitDType(fl)
        , m_name{name}
        , m_uniqueNum{uniqueNumInc()} {
        childDTypep(dtp);  // Only for parser
        dtypep(nullptr);  // V3Width will resolve
    }
    AstDefImplicitDType(const AstDefImplicitDType& other)
        : AstNodeDType(other)
        , m_name{other.m_name}
        , m_uniqueNum{uniqueNumInc()} {}
    ASTGEN_MEMBERS_AstDefImplicitDType;
    int uniqueNum() const { return m_uniqueNum; }
    bool sameNode(const AstNode* samep) const override {
        const AstDefImplicitDType* const sp = VN_DBG_AS(samep, DefImplicitDType);
        return uniqueNum() == sp->uniqueNum();
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override { return sameNode(samep); }
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return dtypep() ? dtypep() : childDTypep();
    }
    // METHODS
    // op1 = Range of variable
    AstNodeDType* dtypeSkipRefp() const { return dtypep()->skipRefp(); }
    AstBasicDType* basicp() const override VL_MT_STABLE { return subDTypep()->basicp(); }
    int widthAlignBytes() const override { return dtypep()->widthAlignBytes(); }
    int widthTotalBytes() const override { return dtypep()->widthTotalBytes(); }
    string name() const override VL_MT_STABLE { return m_name; }
    void name(const string& flag) override { m_name = flag; }
    bool isCompound() const override { return false; }
};
class AstDynArrayDType final : public AstNodeDType {
    // Dynamic array data type, ie "[]"
    // @astgen op1 := childDTypep : Optional[AstNodeDType] // moved to refDTypep() in V3Width
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
public:
    AstDynArrayDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp)
        : ASTGEN_SUPER_DynArrayDType(fl) {
        childDTypep(dtp);  // Only for parser
        refDTypep(nullptr);
        dtypep(nullptr);  // V3Width will resolve
    }
    AstDynArrayDType(FileLine* fl, AstNodeDType* dtp)
        : ASTGEN_SUPER_DynArrayDType(fl) {
        refDTypep(dtp);
        dtypep(nullptr);  // V3Width will resolve
    }
    ASTGEN_MEMBERS_AstDynArrayDType;
    const char* broken() const override {
        BROKEN_RTN(!((m_refDTypep && !childDTypep()) || (!m_refDTypep && childDTypep())));
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override {
        const AstDynArrayDType* const asamep = VN_DBG_AS(samep, DynArrayDType);
        if (!asamep->subDTypep()) return false;
        return subDTypep() == asamep->subDTypep();
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        const AstDynArrayDType* const asamep = VN_DBG_AS(samep, DynArrayDType);
        return asamep->subDTypep() && subDTypep()->similarDType(asamep->subDTypep());
    }
    bool matchingDTypeNode(const AstNodeDType* samep) const override {
        const AstDynArrayDType* const asamep = VN_DBG_AS(samep, DynArrayDType);
        return subDTypep()->matchingDType(asamep->subDTypep());
    }
    string prettyDTypeName(bool full) const override;
    void dumpSmall(std::ostream& str) const override;
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    bool isAggregateType() const override { return true; }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return subDTypep()->widthAlignBytes(); }
    int widthTotalBytes() const override { return subDTypep()->widthTotalBytes(); }
    bool isCompound() const override { return true; }
    bool isDynamicallySized() const override { return true; }
};
class AstEmptyQueueDType final : public AstNodeDType {
    // For EmptyQueue
public:
    explicit AstEmptyQueueDType(FileLine* fl)
        : ASTGEN_SUPER_EmptyQueueDType(fl) {
        dtypep(this);
    }
    ASTGEN_MEMBERS_AstEmptyQueueDType;
    void dumpSmall(std::ostream& str) const override;
    bool hasDType() const override VL_MT_SAFE { return true; }
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    bool undead() const override { return true; }
    AstNodeDType* subDTypep() const override VL_MT_STABLE { return nullptr; }
    AstNodeDType* virtRefDTypep() const override { return nullptr; }
    void virtRefDTypep(AstNodeDType* nodep) override {}
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 1; }
    int widthTotalBytes() const override { return 1; }
    bool isCompound() const override { return false; }
    bool isIntegralOrPacked() const override { return false; }
};
class AstEnumDType final : public AstNodeDType {
    // Parents: TYPEDEF/MODULE
    // @astgen op1 := childDTypep : Optional[AstNodeDType]
    // @astgen op2 := itemsp : List[AstEnumItem]
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
    // @astgen ptr := m_originalDTypep : Optional[AstEnumDType]  // Base DType from which this is
    //                                                              derived
    string m_name;  // Name from upper typedef, if any
    string m_typedefName;  // Typedef's dtypeName() once moved off the typedef declaring it
    // Cached declScope(). Not copied, as a clone may be in another scope, nor in sameNode().
    mutable string m_declScope;
    const int m_uniqueNum;  // Unique ID distinguishing this dtype instance, for hashing/naming

public:
    AstEnumDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp, AstEnumItem* itemsp)
        : ASTGEN_SUPER_EnumDType(fl)
        , m_uniqueNum{uniqueNumInc()}
        , m_originalDTypep{nullptr} {
        childDTypep(dtp);  // Only for parser
        refDTypep(nullptr);
        addItemsp(itemsp);
        dtypep(nullptr);  // V3Width will resolve
        widthFromSub(subDTypep());
    }
    AstEnumDType(const AstEnumDType& other)
        : AstNodeDType{other}
        , m_name{other.m_name}
        , m_typedefName{other.m_typedefName}
        , m_uniqueNum{uniqueNumInc()}
        , m_refDTypep{other.m_refDTypep}
        , m_originalDTypep{nullptr} {}
    ASTGEN_MEMBERS_AstEnumDType;

    const char* broken() const override;
    int uniqueNum() const { return m_uniqueNum; }
    bool sameNode(const AstNode* samep) const override {
        const AstEnumDType* const sp = VN_DBG_AS(samep, EnumDType);
        return uniqueNum() == sp->uniqueNum();
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override { return sameNode(samep); }
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    AstNodeDType* virtRefDType2p() const override { return m_originalDTypep; }
    string name() const override VL_MT_STABLE { return m_name; }
    void name(const string& flag) override { m_name = flag; }
    // Keep the name the typedef declaring it gives, as it moves off it to the type table
    void typedefName(const string& name) { m_typedefName = name; }
    void cacheDeclScope() const override {
        if (m_declScope.empty()) m_declScope = declScopeLoop();
    }
    const string& declScope() const {  // See declScopeLoop()
        cacheDeclScope();
        return m_declScope;
    }
    void dump(std::ostream& str = std::cout) const override;
    void dumpJson(std::ostream& str = std::cout) const override;
    void dumpSmall(std::ostream& str) const override;
    string prettyDTypeName(bool full) const override;
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return subDTypep()->basicp(); }
    int widthAlignBytes() const override { return subDTypep()->widthAlignBytes(); }
    int widthTotalBytes() const override { return subDTypep()->widthTotalBytes(); }
    size_t itemCount() const { return itemspList().size(); }
    bool isCompound() const override { return false; }
    AstEnumDType* originalDTypep() const { return m_originalDTypep; }
    const AstEnumDType* originalOrThisDTypep() const {
        return m_originalDTypep ? m_originalDTypep : this;
    }
    AstEnumDType* originalOrThisDTypep() { return m_originalDTypep ? m_originalDTypep : this; }
    void originalDTypep(AstEnumDType* const originalDTypep) { m_originalDTypep = originalDTypep; }
};

class AstIfaceGenericDType final : public AstNodeDType {
    // Generic interface that will be replaced with AstIfaceRefDType
    FileLine* m_modportFileline;  // Where modport token was
    // dist-ast-dump-suppress  // Part of name()
    string m_modportName;  // "" = no modport
public:
    explicit AstIfaceGenericDType(FileLine* fl)
        : ASTGEN_SUPER_IfaceGenericDType(fl) {
        dtypep(this);
    }
    AstIfaceGenericDType(FileLine* fl, FileLine* modportFl, const string& modport)
        : ASTGEN_SUPER_IfaceGenericDType(fl)
        , m_modportFileline{modportFl}
        , m_modportName{modport} {
        dtypep(this);
    }
    ASTGEN_MEMBERS_AstIfaceGenericDType;
    void dumpSmall(std::ostream& str) const override;
    bool hasDType() const override VL_MT_SAFE { return true; }
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    bool undead() const override { return true; }
    AstNodeDType* subDTypep() const override VL_MT_STABLE { return nullptr; }
    AstNodeDType* virtRefDTypep() const override { return nullptr; }
    void virtRefDTypep(AstNodeDType* nodep) override {}
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 1; }
    int widthTotalBytes() const override { return 1; }
    string modportName() const { return m_modportName; }
    bool isModport() { return !m_modportName.empty(); }
    bool isCompound() const override { return true; }
    FileLine* modportFileline() const { return m_modportFileline; }
    string name() const override { return m_modportName; }
};

class AstIfaceRefDType final : public AstNodeDType {
    // Reference to an interface, either for a port, or inside parent cell
    // @astgen op1 := paramsp : List[AstPin]
    //
    // @astgen ptr := m_ifacep : Optional[AstIface]  // Interface; cellp() should override
    // @astgen ptr := m_cellp : Optional[AstCell]  // When exact parent cell known; not a guess
    // @astgen ptr := m_modportp : Optional[AstModport]  // nullptr = unlinked or no modport
    FileLine* m_modportFileline;  // Where modport token was
    string m_cellName;  // "" = no cell, such as when connects to 'input' iface
    string m_ifaceName;  // Interface name
    string m_modportName;  // "" = no modport
    bool m_virtual = false;  // True if virtual interface
public:
    AstIfaceRefDType(FileLine* fl, const string& cellName, const string& ifaceName)
        : ASTGEN_SUPER_IfaceRefDType(fl)
        , m_modportFileline{nullptr}
        , m_cellName{cellName}
        , m_ifaceName{ifaceName}
        , m_modportName{""} {}
    AstIfaceRefDType(FileLine* fl, FileLine* modportFl, const string& cellName,
                     const string& ifaceName, const string& modport)
        : ASTGEN_SUPER_IfaceRefDType(fl)
        , m_modportFileline{modportFl}
        , m_cellName{cellName}
        , m_ifaceName{ifaceName}
        , m_modportName{modport} {}
    AstIfaceRefDType(FileLine* fl, FileLine* modportFl, const string& cellName,
                     const string& ifaceName, const string& modport, AstPin* paramsp)
        : ASTGEN_SUPER_IfaceRefDType(fl)
        , m_modportFileline{modportFl}
        , m_cellName{cellName}
        , m_ifaceName{ifaceName}
        , m_modportName{modport} {
        addParamsp(paramsp);
    }
    ASTGEN_MEMBERS_AstIfaceRefDType;

    // METHODS
    void dump(std::ostream& str = std::cout) const override;
    void dumpJson(std::ostream& str = std::cout) const override;
    void dumpSmall(std::ostream& str) const override;
    string prettyDTypeName(bool full) const override;
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        // Each occurrence of a virtual interface type parses to its own node,
        // so pointer identity is insufficient; compare the referenced
        // interface instead, same equivalence as AstNode::computeCastable uses.
        const AstIfaceRefDType* const asamep = VN_DBG_AS(samep, IfaceRefDType);
        return ifaceViaCellp() && ifaceViaCellp() == asamep->ifaceViaCellp()
               && modportName() == asamep->modportName() && isVirtual() == asamep->isVirtual();
    }
    int widthAlignBytes() const override { return 0; }
    int widthTotalBytes() const override { return 0; }
    bool isVirtual() const { return m_virtual; }
    void isVirtual(bool flag) {
        m_virtual = flag;
        if (flag) v3Global.setHasVirtIfaces();
    }
    FileLine* modportFileline() const { return m_modportFileline; }
    void modportFileline(FileLine* const modportFileline) { m_modportFileline = modportFileline; }
    string cellName() const { return m_cellName; }
    void cellName(const string& name) { m_cellName = name; }
    string ifaceName() const { return m_ifaceName; }
    string ifaceNameQ() const { return "'" + prettyName(ifaceName()) + "'"; }
    void ifaceName(const string& name) { m_ifaceName = name; }
    void modportName(const string& modportName) { m_modportName = modportName; }
    string modportName() const { return m_modportName; }
    AstIface* ifaceViaCellp() const;  // Use cellp or ifacep
    AstIface* ifacep() const { return m_ifacep; }
    void ifacep(AstIface* nodep) { m_ifacep = nodep; }
    AstCell* cellp() const { return m_cellp; }
    void cellp(AstCell* nodep) { m_cellp = nodep; }
    AstModport* modportp() const { return m_modportp; }
    void modportp(AstModport* modportp) { m_modportp = modportp; }
    bool isModport() { return !m_modportName.empty(); }
    bool isCompound() const override { return true; }  // But not relevant
};
class AstMemberDType final : public AstNodeDType {
    // A member of a struct/union
    // PARENT: AstNodeUOrStructDType
    // @astgen op1 := childDTypep : Optional[AstNodeDType]
    // @astgen op3 := valuep : Optional[AstNode]
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
    // @astgen ptr := m_parentp : AstNodeUOrStructDType  // The struct/union this is a member of
    string m_name;  // Name of variable
    string m_tag;  // Holds the string of the verilator tag -- used in JSON output.
    const int m_index;  // Ordinal of this member in its struct/union
    int m_lsb = -1;  // Within this level's packed struct, the LSB of the first bit of the member
    mutable uint64_t m_firstGrain = std::numeric_limits<uint64_t>::max();  // Cached 'firstGrain()'
    bool m_constrainedRand = false;  // Member has a constraint expression
    VRandAttr m_rand;  // Randomizability of this member (rand, randc, etc)

public:
    AstMemberDType(FileLine* fl, AstNodeUOrStructDType* parentp, int index, const string& name,
                   VFlagChildDType, AstNodeDType* dtp, AstNode* valuep)
        : ASTGEN_SUPER_MemberDType(fl)
        , m_name{name}
        , m_index{index}
        , m_parentp{parentp} {
        childDTypep(dtp);  // Only for parser
        this->valuep(valuep);
        dtypep(nullptr);  // V3Width will resolve
    }
    AstMemberDType(FileLine* fl, AstNodeUOrStructDType* parentp, int index, const string& name,
                   AstNodeDType* dtp)
        : ASTGEN_SUPER_MemberDType(fl)
        , m_name{name}
        , m_index{index}
        , m_parentp{parentp} {
        UASSERT(dtp, "AstMember created with no dtype");
        refDTypep(dtp);
        dtypep(this);
        widthFromSub(subDTypep());
    }
    ASTGEN_MEMBERS_AstMemberDType;
    void dump(std::ostream& str = std::cout) const override;
    void dumpJson(std::ostream& str = std::cout) const override;
    void dumpSmall(std::ostream& str) const override;
    string prettyDTypeName(bool full) const override;
    string name() const override VL_MT_STABLE { return m_name; }  // * = Var name
    bool hasDType() const override VL_MT_SAFE { return true; }
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeUOrStructDType* getChildStructp();
    AstNodeUOrStructDType* parentp() const { return m_parentp; }
    int index() const { return m_index; }
    uint64_t firstGrain() const;
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    //
    // (Slow) recurse down to find basic data type (Note don't need virtual -
    // AstVar isn't a NodeDType)
    AstBasicDType* basicp() const override VL_MT_STABLE { return subDTypep()->basicp(); }
    // op1 = Range of variable (Note don't need virtual - AstVar isn't a NodeDType)
    AstNodeDType* dtypeSkipRefp() const { return subDTypep()->skipRefp(); }
    // (Slow) recurses - Structure alignment 1,2,4 or 8 bytes (arrays affect this)
    int widthAlignBytes() const override { return subDTypep()->widthAlignBytes(); }
    // (Slow) recurses - Width in bytes rounding up 1,2,4,8,12,...
    int widthTotalBytes() const override { return subDTypep()->widthTotalBytes(); }
    // METHODS
    void name(const string& name) override { m_name = name; }
    string tag() const override { return m_tag; }
    void tag(const string& text) override { m_tag = text; }
    int lsb() const { return m_lsb; }
    void lsb(int lsb) { m_lsb = lsb; }
    bool isCompound() const override {
        v3fatalSrc("call isCompound on subdata type, not reference");
        return false;
    }
    bool isConstrainedRand() const { return m_constrainedRand; }
    void markConstrainedRand(bool flag) { m_constrainedRand = flag; }
    VRandAttr rand() const { return m_rand; }
    void rand(const VRandAttr flag) { m_rand = flag; }
};
class AstParamTypeDType final : public AstNodeDType {
    // Parents: MODULE
    // A parameter type statement; much like a var or typedef
    // @astgen op1 := childDTypep : Optional[AstNodeDType]
    const VVarType m_varType;  // Type of variable (for localparam vs. param)
    const VFwdType m_fwdType;  // Forward type for lint check
    string m_name;  // Name of variable
    bool m_overriddenParam = false;  // Overridden parameter by #(...)
public:
    AstParamTypeDType(FileLine* fl, VVarType type, VFwdType fwdType, const string& name,
                      VFlagChildDType, AstNodeDType* dtp)
        : ASTGEN_SUPER_ParamTypeDType(fl)
        , m_varType{type}
        , m_fwdType{fwdType}
        , m_name{name} {
        childDTypep(dtp);  // Only for parser
        dtypep(nullptr);  // V3Width will resolve
    }
    ASTGEN_MEMBERS_AstParamTypeDType;
    void dump(std::ostream& str = std::cout) const override;
    void dumpJson(std::ostream& str = std::cout) const override;
    string prettyDTypeName(bool full) const override;
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return dtypep() ? dtypep() : childDTypep();
    }
    AstBasicDType* basicp() const override VL_MT_STABLE { return subDTypep()->basicp(); }
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        const AstParamTypeDType* const sp = VN_DBG_AS(samep, ParamTypeDType);
        return this->subDTypep()->similarDType(sp->subDTypep());
    }
    int widthAlignBytes() const override { return dtypep()->widthAlignBytes(); }
    int widthTotalBytes() const override { return dtypep()->widthTotalBytes(); }
    // METHODS
    string name() const override VL_MT_STABLE { return m_name; }
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    bool hasDType() const override VL_MT_SAFE { return true; }
    void name(const string& flag) override { m_name = flag; }
    VVarType varType() const { return m_varType; }  // * = Type of variable
    VFwdType fwdType() const { return m_fwdType; }
    bool isParam() const { return true; }
    bool isGParam() const { return (varType() == VVarType::GPARAM); }
    bool overriddenParam() const { return m_overriddenParam; }
    void overriddenParam(bool flag) { m_overriddenParam = flag; }
    bool isCompound() const override {
        v3fatalSrc("call isCompound on subdata type, not reference");
        return false;
    }
};
class AstParseTypeDType final : public AstNodeDType {
    // Parents: VAR
    // During parsing, this indicates the type of a parameter is a "parameter type"
    // e.g. the data type is a container of any data type
    const VFwdType m_fwdType;  // Forward type for lint check
public:
    explicit AstParseTypeDType(FileLine* fl, VFwdType fwdType = VFwdType::NONE)
        : ASTGEN_SUPER_ParseTypeDType(fl)
        , m_fwdType{fwdType} {}
    ASTGEN_MEMBERS_AstParseTypeDType;
    AstNodeDType* dtypep() const VL_MT_STABLE { return nullptr; }
    // METHODS
    void dump(std::ostream& str = std::cout) const override;
    void dumpJson(std::ostream& str = std::cout) const override;
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 0; }
    int widthTotalBytes() const override { return 0; }
    bool isCompound() const override {
        v3fatalSrc("call isCompound on subdata type, not reference");
        return false;
    }
    VFwdType fwdType() const { return m_fwdType; }
};
class AstQueueDType final : public AstNodeDType {
    // Queue array data type, ie "[ $ ]"
    // @astgen op1 := childDTypep : Optional[AstNodeDType] // moved to refDTypep() in V3Width
    // @astgen op2 := boundp : Optional[AstNodeExpr]
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
public:
    AstQueueDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp, AstNodeExpr* boundp)
        : ASTGEN_SUPER_QueueDType(fl) {
        childDTypep(dtp);
        this->boundp(boundp);
        refDTypep(nullptr);
        dtypep(nullptr);  // V3Width will resolve
    }
    AstQueueDType(FileLine* fl, AstNodeDType* dtp, AstNodeExpr* boundp)
        : ASTGEN_SUPER_QueueDType(fl) {
        this->boundp(boundp);
        refDTypep(dtp);
        dtypep(dtp);
    }
    ASTGEN_MEMBERS_AstQueueDType;
    const char* broken() const override {
        BROKEN_RTN(!((m_refDTypep && !childDTypep()) || (!m_refDTypep && childDTypep())));
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override {
        const AstQueueDType* const asamep = VN_DBG_AS(samep, QueueDType);
        if (!asamep->subDTypep()) return false;
        return (subDTypep() == asamep->subDTypep());
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        const AstQueueDType* const asamep = VN_DBG_AS(samep, QueueDType);
        return asamep->subDTypep() && subDTypep()->similarDType(asamep->subDTypep());
    }
    bool matchingDTypeNode(const AstNodeDType* samep) const override {
        const AstQueueDType* const asamep = VN_DBG_AS(samep, QueueDType);
        return subDTypep()->matchingDType(asamep->subDTypep());
    }
    void dumpSmall(std::ostream& str) const override;
    string prettyDTypeName(bool full) const override;
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    bool isAggregateType() const override { return true; }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    inline int boundConst() const VL_MT_STABLE;
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return subDTypep()->widthAlignBytes(); }
    int widthTotalBytes() const override { return subDTypep()->widthTotalBytes(); }
    bool isCompound() const override { return true; }
    bool isDynamicallySized() const override { return true; }
};
class AstRefDType final : public AstNodeDType {
    // @astgen op1 := typeofp : Optional[AstNode<AstNodeExpr|AstNodeDType>]
    // @astgen op2 := classOrPackageOpp : Optional[AstNodeExpr]
    // @astgen op3 := paramsp : List[AstPin]
    //
    // Pre-Width must reference the Typeref, not what it points to, as some child
    // types like AstBracketArrayType will disappear and can't lose the handle
    //
    // @astgen ptr := m_typedefp : Optional[AstTypedef]  // Referenced type
    // Post-width typedefs are removed and point to type directly
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Data type references
    // @astgen ptr := m_classOrPackagep : Optional[AstNodeModule]  // Class/package defined in
    string m_name;  // Name of an AstTypedef
    // Interface capture tag, owned by V3LinkDotIfaceCapture; cloning copies it
    const VIfaceCaptureTag* m_captureTagp = nullptr;

public:
    AstRefDType(FileLine* fl, const string& name)
        : ASTGEN_SUPER_RefDType(fl)
        , m_name{name} {}
    AstRefDType(FileLine* fl, const string& name, AstNodeExpr* classOrPackagep, AstPin* paramsp)
        : ASTGEN_SUPER_RefDType(fl)
        , m_name{name} {
        classOrPackageOpp(classOrPackagep);
        addParamsp(paramsp);
    }
    class FlagTypeOfExpr {};  // type(expr) for parser only
    AstRefDType(FileLine* fl, FlagTypeOfExpr, AstNode* typeofp)
        : ASTGEN_SUPER_RefDType(fl) {
        this->typeofp(typeofp);
        if (AstNodeDType* const dtp = VN_CAST(typeofp, NodeDType)) refDTypep(dtp);
    }
    ASTGEN_MEMBERS_AstRefDType;
    // METHODS
    bool sameNode(const AstNode* samep) const override {
        const AstRefDType* const asamep = VN_DBG_AS(samep, RefDType);
        return (m_typedefp == asamep->m_typedefp && m_refDTypep == asamep->m_refDTypep
                && m_name == asamep->m_name && m_classOrPackagep == asamep->m_classOrPackagep);
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        return subDTypep()->similarDType(samep->subDTypep());
    }
    const char* broken() const override;
    void dump(std::ostream& str = std::cout) const override;
    void dumpJson(std::ostream& str = std::cout) const override;
    void dumpSmall(std::ostream& str) const override;
    string name() const override VL_MT_STABLE { return m_name; }
    string prettyDTypeName(bool full) const override {
        return subDTypep() ? subDTypep()->prettyDTypeName(full) : prettyName();
    }
    AstBasicDType* basicp() const override VL_MT_STABLE {
        return subDTypep() ? subDTypep()->basicp() : nullptr;
    }
    AstNodeDType* subDTypep() const override VL_MT_STABLE;
    AstNodeDType* getChildDTypep() const override { return VN_CAST(typeofp(), NodeDType); }
    int widthAlignBytes() const override { return dtypeSkipRefp()->widthAlignBytes(); }
    int widthTotalBytes() const override { return dtypeSkipRefp()->widthTotalBytes(); }
    void name(const string& flag) override { m_name = flag; }
    AstNodeDType* dtypeSkipRefp() const { return subDTypep()->skipRefp(); }
    AstTypedef* typedefp() const VL_MT_SAFE { return m_typedefp; }
    void typedefp(AstTypedef* nodep) { m_typedefp = nodep; }
    AstNodeDType* refDTypep() const VL_MT_SAFE { return m_refDTypep; }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return refDTypep(); }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    AstNodeModule* classOrPackagep() const { return m_classOrPackagep; }
    void classOrPackagep(AstNodeModule* nodep) { m_classOrPackagep = nodep; }
    const VIfaceCaptureTag* captureTagp() const { return m_captureTagp; }
    void captureTagp(const VIfaceCaptureTag* tagp) { m_captureTagp = tagp; }
    bool isCompound() const override {
        v3fatalSrc("call isCompound on subdata type, not reference");
        return false;
    }
};
class AstRequireDType final : public AstNodeDType {
    // @astgen op1 := lhsp : Optional[AstNode<AstNodeExpr|AstNodeDType>]
    //
    // Require a generic node type (typically AstParseRef become a type.
public:
    AstRequireDType(FileLine* fl, AstNode* lhsp)
        : ASTGEN_SUPER_RequireDType(fl) {
        this->lhsp(lhsp);
    }
    ASTGEN_MEMBERS_AstRequireDType;
    // METHODS
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        const AstRequireDType* const asamep = VN_DBG_AS(samep, RequireDType);
        return subDTypep()->similarDType(asamep->subDTypep());
    }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        // Used for recursive definition checking
        if (AstNodeDType* const dtp = VN_CAST(lhsp(), NodeDType)) return dtp;

        return nullptr;
    }
    int widthAlignBytes() const override { V3ERROR_NA_RETURN(1); }
    int widthTotalBytes() const override { V3ERROR_NA_RETURN(1); }
    bool isCompound() const override { V3ERROR_NA_RETURN(false); }
};
class AstSampleQueueDType final : public AstNodeDType {
    // @astgen op1 := childDTypep : Optional[AstNodeDType] // moved to refDTypep() in V3Width
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
public:
    AstSampleQueueDType(FileLine* fl, AstNodeDType* dtp)
        : ASTGEN_SUPER_SampleQueueDType(fl) {
        refDTypep(dtp);
        dtypep(dtp);
    }
    ASTGEN_MEMBERS_AstSampleQueueDType;
    const char* broken() const override {
        BROKEN_RTN(!((m_refDTypep && !childDTypep()) || (!m_refDTypep && childDTypep())));
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override {
        const AstSampleQueueDType* const asamep = VN_DBG_AS(samep, SampleQueueDType);
        if (!asamep->subDTypep()) return false;
        return (subDTypep() == asamep->subDTypep());
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override {
        const AstSampleQueueDType* const asamep = VN_DBG_AS(samep, SampleQueueDType);
        return asamep->subDTypep() && subDTypep()->similarDType(asamep->subDTypep());
    }
    void dumpSmall(std::ostream& str) const override;
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    // op1 = Range of variable
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return subDTypep()->basicp(); }
    int widthAlignBytes() const override { return sizeof(std::map<std::string, std::string>); }
    int widthTotalBytes() const override { return sizeof(std::map<std::string, std::string>); }
    bool isCompound() const override { return true; }
};
class AstStreamDType final : public AstNodeDType {
    // Stream data type, used only as data type of stream operations
    // Should behave like AstPackArrayDType, but it doesn't have a size
public:
    explicit AstStreamDType(FileLine* fl)
        : ASTGEN_SUPER_StreamDType(fl) {
        dtypep(this);
    }
    ASTGEN_MEMBERS_AstStreamDType;
    void dumpSmall(std::ostream& str) const override;
    bool hasDType() const override VL_MT_SAFE { return true; }
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    bool undead() const override { return true; }
    AstNodeDType* subDTypep() const override VL_MT_STABLE { return nullptr; }
    AstNodeDType* virtRefDTypep() const override { return nullptr; }
    void virtRefDTypep(AstNodeDType* nodep) override {}
    bool similarDTypeNode(const AstNodeDType* samep) const override { return this == samep; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 1; }
    int widthTotalBytes() const override { return 1; }
    bool isCompound() const override { return false; }
};
class AstUnsizedArrayDType final : public AstNodeDType {
    // Unsized/open-range Array data type, ie "some_dtype var_name []", or if packed, as only in a
    // DPI import, "bit [] var_name"
    // @astgen op1 := childDTypep : Optional[AstNodeDType] // moved to refDTypep() in V3Width
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
    bool m_packed = false;  // Packed dimension, not unpacked
public:
    AstUnsizedArrayDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp)
        : ASTGEN_SUPER_UnsizedArrayDType(fl) {
        childDTypep(dtp);  // Only for parser
        refDTypep(nullptr);
        dtypep(nullptr);  // V3Width will resolve
    }
    AstUnsizedArrayDType(FileLine* fl, AstNodeDType* dtp)
        : ASTGEN_SUPER_UnsizedArrayDType(fl) {
        refDTypep(dtp);
        dtypep(nullptr);  // V3Width will resolve
    }
    ASTGEN_MEMBERS_AstUnsizedArrayDType;
    const char* broken() const override {
        BROKEN_RTN(!((m_refDTypep && !childDTypep()) || (!m_refDTypep && childDTypep())));
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override;
    bool similarDTypeNode(const AstNodeDType* samep) const override;
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
    void dumpSmall(std::ostream& str) const override;
    string prettyDTypeName(bool full) const override;
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    // METHODS
    bool packed() const { return m_packed; }
    void packed(bool flag) { m_packed = flag; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return subDTypep()->basicp(); }
    int widthAlignBytes() const override { return subDTypep()->widthAlignBytes(); }
    int widthTotalBytes() const override { return subDTypep()->widthTotalBytes(); }
    bool isCompound() const override { return true; }
};
class AstVoidDType final : public AstNodeDType {
    // For e.g. a function returning void
public:
    explicit AstVoidDType(FileLine* fl)
        : ASTGEN_SUPER_VoidDType(fl) {
        dtypep(this);
    }
    ASTGEN_MEMBERS_AstVoidDType;
    void dumpSmall(std::ostream& str) const override;
    bool hasDType() const override VL_MT_SAFE { return true; }
    bool maybePointedTo() const override VL_MT_SAFE { return true; }
    bool undead() const override { return true; }
    AstNodeDType* subDTypep() const override VL_MT_STABLE { return nullptr; }
    AstNodeDType* virtRefDTypep() const override { return nullptr; }
    void virtRefDTypep(AstNodeDType* nodep) override {}
    bool similarDTypeNode(const AstNodeDType* samep) const override { return true; }
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return 1; }
    int widthTotalBytes() const override { return 1; }
    bool isCompound() const override { return false; }
};
class AstWildcardArrayDType final : public AstNodeDType {
    // Wildcard index type associative array data type, ie "some_dtype var_name [*]"
    // @astgen op1 := childDTypep : Optional[AstNodeDType] // moved to refDTypep() in V3Width
    //
    // @astgen ptr := m_refDTypep : Optional[AstNodeDType]  // Elements of this type (post-width)
public:
    AstWildcardArrayDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp)
        : ASTGEN_SUPER_WildcardArrayDType(fl) {
        childDTypep(dtp);  // Only for parser
        refDTypep(nullptr);
        dtypep(nullptr);  // V3Width will resolve
    }
    ASTGEN_MEMBERS_AstWildcardArrayDType;
    const char* broken() const override {
        BROKEN_RTN(!((m_refDTypep && !childDTypep()) || (!m_refDTypep && childDTypep())));
        return nullptr;
    }
    bool sameNode(const AstNode* samep) const override;
    bool similarDTypeNode(const AstNodeDType* samep) const override;
    bool matchingDTypeNode(const AstNodeDType* samep) const override;
    void dumpSmall(std::ostream& str) const override;
    string prettyDTypeName(bool full) const override;
    AstNodeDType* getChildDTypep() const override { return childDTypep(); }
    AstNodeDType* subDTypep() const override VL_MT_STABLE {
        return m_refDTypep ? m_refDTypep : childDTypep();
    }
    void refDTypep(AstNodeDType* nodep) { m_refDTypep = nodep; }
    AstNodeDType* virtRefDTypep() const override { return m_refDTypep; }
    void virtRefDTypep(AstNodeDType* nodep) override { refDTypep(nodep); }
    // METHODS
    AstBasicDType* basicp() const override VL_MT_STABLE { return nullptr; }
    int widthAlignBytes() const override { return sizeof(std::map<std::string, std::string>); }
    int widthTotalBytes() const override { return sizeof(std::map<std::string, std::string>); }
    bool isCompound() const override { return true; }
    bool isDynamicallySized() const override { return true; }
};

// === AstNodeArrayDType ===
class AstPackArrayDType final : public AstNodeArrayDType {
    // Packed array data type, ie "some_dtype [2:0] var_name"
public:
    inline AstPackArrayDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp, AstRange* rangep);
    inline AstPackArrayDType(FileLine* fl, AstNodeDType* dtp, AstRange* rangep);
    ASTGEN_MEMBERS_AstPackArrayDType;
    string prettyDTypeName(bool full) const override;
    bool isCompound() const override { return false; }
};
class AstUnpackArrayDType final : public AstNodeArrayDType {
    // Array data type, ie "some_dtype var_name [2:0]"
    bool m_isCompound = false;  // Non-POD subDType, or parent requires compound
public:
    AstUnpackArrayDType(FileLine* fl, VFlagChildDType, AstNodeDType* dtp, AstRange* rangep)
        : ASTGEN_SUPER_UnpackArrayDType(fl) {
        childDTypep(dtp);  // Only for parser
        this->rangep(rangep);
        refDTypep(nullptr);
        dtypep(nullptr);  // V3Width will resolve
        // For backward compatibility AstNodeArrayDType and others inherit
        // width and signing from the subDType/base type
        widthFromSub(subDTypep());
    }
    AstUnpackArrayDType(FileLine* fl, AstNodeDType* dtp, AstRange* rangep)
        : ASTGEN_SUPER_UnpackArrayDType(fl) {
        this->rangep(rangep);
        refDTypep(dtp);
        dtypep(this);
        // For backward compatibility AstNodeArrayDType and others inherit
        // width and signing from the subDType/base type
        widthFromSub(subDTypep());
    }
    ASTGEN_MEMBERS_AstUnpackArrayDType;
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
    string prettyDTypeName(bool full) const override;
    bool sameNode(const AstNode* samep) const override {
        const AstUnpackArrayDType* const sp = VN_DBG_AS(samep, UnpackArrayDType);
        return m_isCompound == sp->m_isCompound;
    }
    bool similarDTypeNode(const AstNodeDType* samep) const override;
    bool isAggregateType() const override { return true; }
    // True iff 'otherp' is an array of the same shape, with
    // at least one dimension reversed ascending/descending.
    bool isReverseOf(const AstNodeDType* otherp) const;
    // Outer dimension comes first. The first element is this node.
    std::vector<AstUnpackArrayDType*> unpackDimensions();
    void isCompound(bool flag) { m_isCompound = flag; }
    bool isCompound() const override VL_MT_SAFE { return m_isCompound; }
    bool isIntegralOrPacked() const override { return false; }
};

// === AstNodeUOrStructDType ===
class AstStructDType final : public AstNodeUOrStructDType {
    bool m_isClosure = false;  // Is a closure, derived from VlClosure

public:
    // VSigning below is mispurposed to indicate if packed or not
    AstStructDType(FileLine* fl, VSigning numericUnpack)
        : ASTGEN_SUPER_StructDType(fl, numericUnpack) {}
    ASTGEN_MEMBERS_AstStructDType;
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
    string verilogKwd() const override { return "struct"; }
    bool isClosure() const { return m_isClosure; }
    void isClosure(bool flag) { m_isClosure = flag; }
};
class AstUnionDType final : public AstNodeUOrStructDType {
    bool m_isSoft;  // Is a "union soft"
    bool m_isTagged;  // Is a "union tagged"

public:
    // VSigning below is mispurposed to indicate if packed or not
    // isSoft implies packed
    AstUnionDType(FileLine* fl, bool isSoft, bool isTagged, VSigning numericUnpack)
        : ASTGEN_SUPER_UnionDType(fl, numericUnpack)
        , m_isSoft{isSoft}
        , m_isTagged{isTagged} {
        packed(packed() | m_isSoft);
    }
    ASTGEN_MEMBERS_AstUnionDType;
    string verilogKwd() const override { return "union"; }
    bool isSoft() const { return m_isSoft; }
    bool isTagged() const { return m_isTagged; }
    bool sameNode(const AstNode* samep) const override;
    void dump(std::ostream& str) const override;
    void dumpJson(std::ostream& str) const override;
};

#endif  // Guard
