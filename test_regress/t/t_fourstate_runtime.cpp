// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain, for
// any use, without warranty, 2026 by Antmicro.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

#include "verilated.h"
#include "verilated_covergroup.h"

#include "TestCheck.h"

int errors = 0;

static void testCovergroupStridedWide() {
    static constexpr uint32_t WORDS = 3;
    const EData loWords[WORDS] = {0xfffffffeU, 0x00000001U, 0x01234567U};
    const EData hiWords[WORDS] = {0x00000001U, 0x00000002U, 0x01234567U};

    VlWide<WORDS> boundsLo{};
    Vl4Wide<WORDS> boundsHi{};
    for (uint32_t i = 0; i < WORDS; ++i) {
        boundsLo[i] = loWords[i];
        boundsHi.aval_mut()[i] = hiWords[i];
        boundsHi.bval_mut()[i] = 0x5a5a5a5aU;
    }

    VlCoverpointT<1> point;
    point.init("point", 1, 0);
    point.valueType(95, false);
    const VlWide<WORDS>& constBoundsLo = boundsLo;
    point.sizedRangeW(constBoundsLo, boundsHi.aval());
    for (uint32_t i = 0; i < WORDS; ++i) {
        boundsLo[i] = 0U;
        boundsHi.aval_mut()[i] = 0U;
    }
    point.withBegin(VlCovBinGrouping::Fixed, 2);
    TEST_CHECK_NZ(point.withNext());

    Vl4Wide<WORDS> keptLo{};
    Vl4Wide<WORDS> keptHi{};
    for (uint32_t i = 0; i < WORDS; ++i) {
        keptLo.bval_mut()[i] = 0xccccccccU;
        keptHi.bval_mut()[i] = 0x33333333U;
    }
    point.withLoW(keptLo.aval_mut());
    point.withHiW(keptHi.aval_mut());
    for (uint32_t i = 0; i < WORDS; ++i) {
        TEST_CHECK_HEX_EQ(keptLo.aval()[i], loWords[i]);
        TEST_CHECK_HEX_EQ(keptHi.aval()[i], hiWords[i]);
    }
    TEST_CHECK_NZ(point.withRunW(WDataAnyOutP{keptLo.aval_mut()}, keptHi.aval()));
    for (uint32_t i = 0; i < WORDS; ++i) {
        TEST_CHECK_HEX_EQ(keptLo.bval()[i], 0xccccccccU);
        TEST_CHECK_HEX_EQ(keptHi.bval()[i], 0x33333333U);
        keptLo.aval_mut()[i] = 0U;
        keptHi.aval_mut()[i] = 0U;
    }
    TEST_CHECK_Z(point.withNext());
    point.withFinish(VlCovBinKind::KIND_NORMAL, 2, true, "bins", __FILE__, __LINE__, 0);
    point.valueFinalize();

    Vl4Wide<WORDS> sampleLo{};
    Vl4Wide<WORDS> sampleHi{};
    for (uint32_t i = 0; i < WORDS; ++i) {
        sampleLo.aval_mut()[i] = loWords[i];
        sampleHi.aval_mut()[i] = hiWords[i];
    }
    TEST_CHECK_NZ(point.sizedSampleW(0, sampleLo.aval(), true));
    double covered = 0;
    double total = 0;
    point.coverageParts(covered, total);
    TEST_CHECK_EQ(covered, 1.0);
    TEST_CHECK_EQ(total, 2.0);
    point.clearHitList();
    TEST_CHECK_NZ(point.sizedSampleW(0, sampleHi.aval(), true));
    point.coverageParts(covered, total);
    TEST_CHECK_EQ(covered, 2.0);
    TEST_CHECK_EQ(total, 2.0);

    VlCoverpointT<1> excluded;
    excluded.init("excluded", 1, 1);
    excluded.addSingleNamer(VlCovBinKind::KIND_IGNORE, "excluded", __FILE__, __LINE__, 0);
    excluded.valueType(95, false);
    excluded.valueRanges(
        {0, loWords[0], loWords[1], loWords[2], hiWords[0], hiWords[1], hiWords[2]});
    excluded.valueFinalize();
    TEST_CHECK_NZ(excluded.valueExcludedW(sampleLo.aval()));

    VlCoverpoint* points[] = {&point};
    VlCoverCrossDyn cross;
    cross.init("cross", 1, 1, points, __FILE__, __LINE__, 0);
    cross.selectDim(0, point.sizedFirst(0), point.sizedEnd(0), false, true);
    cross.selectRangeW(sampleLo.aval(), sampleLo.aval());
    cross.selectDimEnd();
    cross.withBegin({0}, 1, true, "selected", __FILE__, __LINE__);
    uint32_t filterCalls = 0;
    while (cross.withNext()) {
        Vl4Wide<WORDS> value{};
        for (uint32_t i = 0; i < WORDS; ++i) value.bval_mut()[i] = 0x96969696U;
        cross.withValueW(0, value.aval_mut());
        bool isLo = true;
        for (uint32_t i = 0; i < WORDS; ++i) {
            isLo &= value.aval()[i] == loWords[i];
            TEST_CHECK_HEX_EQ(value.bval()[i], 0x96969696U);
        }
        cross.withTest(isLo);
        ++filterCalls;
    }
    TEST_CHECK_EQ(filterCalls, 1U);
    cross.withEnd();
    cross.selectBin(VlCovBinKind::KIND_NORMAL, "selected", __FILE__, __LINE__, 0, 0);
    cross.finalizeBins();
    point.clearHitList();
    TEST_CHECK_NZ(point.sizedSampleW(0, sampleLo.aval(), true));
    cross.sample();
    cross.coverageParts(covered, total);
    TEST_CHECK_EQ(covered, 1.0);
    TEST_CHECK_EQ(total, 2.0);
}

static_assert(VlIsVlWide<VlWide<3>>::value, "VlWide uses contiguous word storage");
static_assert(!VlIsVlWide<Vl4Wide<3>>::value, "Vl4Wide uses interleaved four-state storage");
static_assert(!VlIsInputDataP<EData*>::value, "raw pointers are not wide input views");
static_assert(!std::is_constructible<WDataAnyOutP, WXDataInP<>>::value,
              "read-only handles are not wide outputs");

class StructuralWideInP final {
    const EData* m_datap;

public:
    explicit StructuralWideInP(const EData* datap)
        : m_datap{datap} {}
    const EData* datap() const { return m_datap; }
    size_t stride() const { return 1; }
    explicit operator bool() const { return m_datap; }
    const EData& operator[](size_t index) const { return m_datap[index]; }
    StructuralWideInP operator+(ptrdiff_t index) const {
        return StructuralWideInP{m_datap + index};
    }
};
static_assert(VlIsInputDataP<StructuralWideInP>::value,
              "structural wide input fulfils the input-view contract");

static void testWideSourceCompatibility() {
    constexpr int kWords = 3;
    const VlWide<kWords> lhs{{0xffffffffU, 1U, 2U}};
    Vl4Wide<kWords> rhs{};
    VlWide<kWords> sum{};
    for (size_t i = 0; i < kWords; ++i) {
        rhs.aval_mut()[i] = static_cast<EData>(i + 2U);
        rhs.bval_mut()[i] = 0xa5a5005aU ^ static_cast<EData>(i);
    }

    auto sumHandle = VL_ADD_W(kWords, sum, lhs, rhs.aval_mut());
    static_assert(std::is_same<decltype(sumHandle), WXDataOutP<>>::value,
                  "contiguous output keeps its handle type");
    TEST_CHECK_EQ(sumHandle.datap(), sum.data());
    TEST_CHECK_HEX_EQ(sum[0], 1U);
    TEST_CHECK_HEX_EQ(sum[1], 5U);
    TEST_CHECK_HEX_EQ(sum[2], 6U);

    VlWide<kWords> bracedSum{};
    VL_ADD_W(kWords, {bracedSum}, {lhs}, rhs.aval());
    TEST_CHECK_NZ(bracedSum == sum);
    const auto bracedHandle = bracedSum.aval_mut();
    VL_SUB_W(kWords, {bracedHandle}, {sumHandle}, rhs.aval());
    TEST_CHECK_NZ(bracedSum == lhs);

    Vl4Wide<kWords> chained{};
    for (size_t i = 0; i < kWords; ++i)
        chained.bval_mut()[i] = 0x5a5aa5a5U + static_cast<EData>(i);
    const WXDataOutP<> chainedInput = sumHandle;
#ifndef VL_NO_LEGACY
    static_assert(std::is_same<decltype(chainedInput), const WDataOutP>::value,
                  "legacy output handle aliases the contiguous handle");
#endif
    auto chainedHandle = VL_SUB_W(kWords, chained.aval_mut(), chainedInput, rhs.aval());
    static_assert(std::is_same<decltype(chainedHandle), WXDataOutP<2>>::value,
                  "strided output keeps its handle type");
    TEST_CHECK_EQ(chainedHandle.datap(), chained.aval_mut().datap());
    for (size_t i = 0; i < kWords; ++i) {
        TEST_CHECK_HEX_EQ(chained.aval()[i], lhs[i]);
        TEST_CHECK_HEX_EQ(chained.bval()[i], 0x5a5aa5a5U + static_cast<EData>(i));
        TEST_CHECK_HEX_EQ(rhs.bval()[i], 0xa5a5005aU ^ static_cast<EData>(i));
    }

    const StructuralWideInP structural{lhs.data()};
    VlWide<kWords> xored{};
    VL_XOR_W(kWords, xored, structural, VlWide<kWords>{{2U, 3U, 4U}});
    TEST_CHECK_HEX_EQ(xored[0], 0xfffffffdU);
    TEST_CHECK_HEX_EQ(xored[1], 2U);
    TEST_CHECK_HEX_EQ(xored[2], 6U);

    VlWide<kWords> anyValue{{3U, 1U, 0U}};
    const WDataAnyOutP anyOutput{anyValue};
    TEST_CHECK_EQ(VL_ITOR_D_W(72, anyOutput), 4294967299.0);
}

static EData strideBvalSentinel(size_t index) {
    return 0xa5a5005aU ^ (static_cast<EData>(index) * 0x01020304U);
}

static void strideMismatch(const char* name, int line, const char* part, size_t word = 0) {
    std::cout << "%Error: " << __FILE__ << ":" << line << ": " << name << " " << part;
    if (word) std::cout << "[" << word << "]";
    std::cout << " mismatch" << std::endl;
    ++errors;
}

template <typename T>
void checkStrideEqual(const char* name, int line, const T& got, const T& expected) {
    if (!(got == expected)) strideMismatch(name, line, "result");
}

template <size_t N_Words>
class StridePair final {
    VlWide<N_Words> m_wide{};
    Vl4Wide<N_Words> m_four{};

public:
    explicit StridePair(const VlWide<N_Words>& value = VlWide<N_Words>{}) { reset(value); }

    void reset(const VlWide<N_Words>& value) {
        m_wide = value;
        for (size_t i = 0; i < N_Words; ++i) {
            m_four.aval_mut()[i] = value.aval()[i];
            m_four.bval_mut()[i] = strideBvalSentinel(i);
        }
    }
    void resetOutput() {
        VlWide<N_Words> value{};
        for (size_t i = 0; i < N_Words; ++i)
            value.aval_mut()[i] = 0x31415926U ^ (static_cast<EData>(i) * 0x9e3779b9U);
        reset(value);
    }
    WXDataOutP<> wideOut() { return m_wide.aval_mut(); }
    WXDataOutP<2> fourOut() { return m_four.aval_mut(); }
    WXDataInP<> wideIn() const { return m_wide.aval(); }
    WXDataInP<2> fourIn() const { return m_four.aval(); }
    const VlWide<N_Words>& wideValue() const { return m_wide; }
    const Vl4Wide<N_Words>& fourValue() const { return m_four; }
    void check(const char* name, int line) const {
        for (size_t i = 0; i < N_Words; ++i) {
            if (m_four.aval()[i] != m_wide.aval()[i]) strideMismatch(name, line, "aval", i);
            if (m_four.bval()[i] != strideBvalSentinel(i)) strideMismatch(name, line, "bval", i);
        }
    }
};

template <typename... T_Pairs>
void checkStrideInputs(const char* name, int line, const T_Pairs&... pairs) {
    const int unused[] = {0, (pairs.check(name, line), 0)...};
    static_cast<void>(unused);
}

template <size_t N_Words, typename T_Op, typename... T_Pairs>
void strideApply(const char* name, int line, StridePair<N_Words>& out, const T_Op& op,
                 const T_Pairs&... inputs) {
    out.resetOutput();
    op(out.wideOut(), inputs.wideIn()...);
    op(out.fourOut(), inputs.fourIn()...);
    out.check(name, line);
    checkStrideInputs(name, line, inputs...);
}

template <typename T_Op, typename... T_Pairs>
void strideValue(const char* name, int line, const T_Op& op, const T_Pairs&... inputs) {
    const auto wideResult = op(inputs.wideIn()...);
    const auto fourResult = op(inputs.fourIn()...);
    checkStrideEqual(name, line, fourResult, wideResult);
    checkStrideInputs(name, line, inputs...);
}

template <typename T_Result, typename T_Op, typename... T_Pairs>
void strideStore(const char* name, int line, const T_Op& op, const T_Pairs&... inputs) {
    T_Result wideResult{};
    T_Result fourResult{};
    op(wideResult, inputs.wideIn()...);
    op(fourResult, inputs.fourIn()...);
    checkStrideEqual(name, line, fourResult, wideResult);
    checkStrideInputs(name, line, inputs...);
}

template <typename T_Result, typename T_Op, typename T_Pair>
void strideStoreSized(const char* name, int line, size_t size, const T_Op& op,
                      const T_Pair& input) {
    T_Result wideResult{};
    T_Result fourResult{};
    op(wideResult, input.wideIn());
    op(fourResult, input.fourIn());
    checkStrideEqual(name, line, fourResult, wideResult);
    if (wideResult.size() != size) strideMismatch(name, line, "size");
    input.check(name, line);
}

template <typename T_Op, typename T_Wide, typename T_Four>
void strideDualValue(const char* name, int line, const T_Op& op, const T_Wide& wide,
                     const T_Four& four) {
    checkStrideEqual(name, line, op(four), op(wide));
}

template <size_t N_Words, typename T_Op, typename T_Wide, typename T_Four>
void strideDualApply(const char* name, int line, StridePair<N_Words>& out, const T_Op& op,
                     const T_Wide& wide, const T_Four& four) {
    out.resetOutput();
    op(out.wideOut(), wide);
    op(out.fourOut(), four);
    out.check(name, line);
}

#define STRIDE_APPLY0(name, out, ...) \
    strideApply(#name, __LINE__, out, [&](auto o) { __VA_ARGS__; })
#define STRIDE_APPLY1(name, out, in, ...) \
    strideApply(#name, __LINE__, out, [&](auto o, auto a) { __VA_ARGS__; }, in)
#define STRIDE_APPLY2(name, out, in1, in2, ...) \
    strideApply(#name, __LINE__, out, [&](auto o, auto a, auto b) { __VA_ARGS__; }, in1, in2)
#define STRIDE_VALUE(name, in, ...) \
    strideValue(#name, __LINE__, [&](auto a) { return (__VA_ARGS__); }, in)
#define STRIDE_STORE(type, name, in, ...) \
    strideStore<type>(#name, __LINE__, [&](auto& v, auto a) { __VA_ARGS__; }, in)
#define STRIDE_STORE_SIZE(type, name, size, in, ...) \
    strideStoreSized<type>(#name, __LINE__, size, [&](auto& v, auto a) { __VA_ARGS__; }, in)
#define STRIDE_DUAL_VALUE(name, wide, four, ...) \
    strideDualValue(#name, __LINE__, [&](const auto& v) { return (__VA_ARGS__); }, wide, four)
#define STRIDE_DUAL_APPLY(name, out, wide, four, ...) \
    strideDualApply(#name, __LINE__, out, [&](auto o, const auto& v) { __VA_ARGS__; }, wide, four)

void testStrideArithmetic() {
    constexpr int kBits = 95;
    constexpr int kWords = 3;
    StridePair<kWords> lhs{VlWide<kWords>{{0x89abcdefU, 0x01234567U, 0x3456789aU}}};
    StridePair<kWords> rhs{VlWide<kWords>{{0xfedcba98U, 0x76543210U, 0x12345678U}}};
    StridePair<kWords> out;

    STRIDE_APPLY2(VL_AND_W, out, lhs, rhs, VL_AND_W(kWords, o, a, b));
    STRIDE_APPLY2(VL_OR_W, out, lhs, rhs, VL_OR_W(kWords, o, a, b));
    STRIDE_APPLY2(VL_XOR_W, out, lhs, rhs, VL_XOR_W(kWords, o, a, b));
    STRIDE_APPLY1(VL_NOT_W, out, lhs, VL_NOT_W(kWords, o, a));
    STRIDE_APPLY2(VL_ADD_W, out, lhs, rhs, VL_ADD_W(kWords, o, a, b));
    STRIDE_APPLY2(VL_SUB_W, out, lhs, rhs, VL_SUB_W(kWords, o, a, b));
    STRIDE_APPLY2(VL_MUL_W, out, lhs, rhs, VL_MUL_W(kWords, o, a, b));

    StridePair<kWords> negative{VlWide<kWords>{{0xffffff9cU, 0x89abcdefU, 0x456789abU}}};
    StridePair<kWords> positive{VlWide<kWords>{{7U, 0x12345678U, 0x12345678U}}};
    STRIDE_APPLY2(VL_MULS_WWW, out, negative, positive, VL_MULS_WWW(kBits, o, a, b));
    STRIDE_APPLY2(VL_MULS_WWW, out, positive, negative, VL_MULS_WWW(kBits, o, a, b));
#define CHECK_SIGNED_DIV(name) \
    STRIDE_APPLY2(name, out, negative, positive, name(kBits, o, a, b)); \
    STRIDE_APPLY2(name, out, positive, negative, name(kBits, o, a, b))
    CHECK_SIGNED_DIV(VL_DIVS_WWW);
    CHECK_SIGNED_DIV(VL_MODDIVS_WWW);
#undef CHECK_SIGNED_DIV

    StridePair<kWords> powerBase{VlWide<kWords>{{3U, 0U, 0U}}};
    StridePair<kWords> powerExponent{VlWide<kWords>{{5U, 0U, 0U}}};
    STRIDE_APPLY2(VL_POW_WWW, out, powerBase, powerExponent,
                  VL_POW_WWW(kBits, kBits, kBits, o, a, b));
    STRIDE_APPLY1(VL_POW_WWQ, out, powerBase, VL_POW_WWQ(kBits, kBits, 64, o, a, 5ULL));
    STRIDE_VALUE(VL_POW_QQW, powerExponent, VL_POW_QQW(63, 63, kBits, 3ULL, a));

    StridePair<kWords> signedBase{VlWide<kWords>{{0xffffffffU, 0xffffffffU, 0x7fffffffU}}};  // -1
    StridePair<kWords> signedExponent{
        VlWide<kWords>{{0xfffffffdU, 0xffffffffU, 0x7fffffffU}}};  // -3
    STRIDE_APPLY2(VL_POWSS_WWW, out, signedBase, signedExponent,
                  VL_POWSS_WWW(kBits, kBits, kBits, o, a, b, true, true));
    STRIDE_APPLY1(VL_POWSS_WWQ, out, signedBase,
                  VL_POWSS_WWQ(kBits, kBits, 7, o, a, 0x7dULL, true, true));
    STRIDE_VALUE(VL_POWSS_QQW, signedExponent,
                 VL_POWSS_QQW(63, 63, kBits, VL_MASK_Q(63), a, true, true));

    StridePair<kWords> shift{VlWide<kWords>{{37U, 0U, 0U}}};
    StridePair<kWords> smallShift{VlWide<kWords>{{5U, 0U, 0U}}};
#define CHECK_STRIDE_SHIFTS(name, source) \
    STRIDE_APPLY1(name##_WWI, out, source, name##_WWI(kBits, kBits, 32, o, a, 37U)); \
    STRIDE_APPLY2(name##_WWW, out, source, shift, name##_WWW(kBits, kBits, kBits, o, a, b)); \
    STRIDE_APPLY1(name##_WWQ, out, source, name##_WWQ(kBits, kBits, 64, o, a, 37ULL)); \
    STRIDE_VALUE(name##_IIW, smallShift, name##_IIW(31, 31, kBits, 0x71234567U, a)); \
    STRIDE_VALUE(name##_QQW, smallShift, name##_QQW(63, 63, kBits, 0x6123456789abcdefULL, a))
    CHECK_STRIDE_SHIFTS(VL_SHIFTL, lhs);
    CHECK_STRIDE_SHIFTS(VL_SHIFTR, lhs);
    CHECK_STRIDE_SHIFTS(VL_SHIFTRS, negative);
#undef CHECK_STRIDE_SHIFTS
}

void testStrideDataMovement() {
    constexpr int kBits = 95;
    constexpr int kWords = 3;
    StridePair<kWords> lhs{VlWide<kWords>{{0x89abcdefU, 0x01234567U, 0x3456789aU}}};
    StridePair<kWords> wide65{VlWide<kWords>{{0x76543210U, 0x1234U, 1U}}};
    StridePair<kWords> wide65b{VlWide<kWords>{{0x13579bdfU, 0x5678U, 1U}}};
    StridePair<kWords> out;
    StridePair<5> wideOut;

    STRIDE_APPLY0(VL_REPLICATE_WII, out, VL_REPLICATE_WII(17, o, 0x15555U, 5U));
    STRIDE_APPLY0(VL_REPLICATE_WQI, out, VL_REPLICATE_WQI(41, o, 0x1abcdef0123ULL, 2U));
    STRIDE_APPLY1(VL_REPLICATE_WWI, wideOut, wide65, VL_REPLICATE_WWI(65, o, a, 2U));
    STRIDE_APPLY0(VL_CONCAT_WII, out, VL_CONCAT_WII(62, 31, 31, o, 0x456789abU, 0x12345678U));
    STRIDE_APPLY1(VL_CONCAT_WWI, out, wide65, VL_CONCAT_WWI(82, 65, 17, o, a, 0x15555U));
    STRIDE_APPLY1(VL_CONCAT_WIW, out, wide65, VL_CONCAT_WIW(82, 17, 65, o, 0x15555U, a));
    STRIDE_APPLY0(VL_CONCAT_WIQ, out,
                  VL_CONCAT_WIQ(95, 31, 64, o, 0x456789abU, 0x123456789abcdef0ULL));
    STRIDE_APPLY0(VL_CONCAT_WQI, out,
                  VL_CONCAT_WQI(95, 64, 31, o, 0x123456789abcdef0ULL, 0x456789abU));
    STRIDE_APPLY0(VL_CONCAT_WQQ, out,
                  VL_CONCAT_WQQ(95, 31, 64, o, 0x456789abULL, 0x123456789abcdef0ULL));
    STRIDE_APPLY1(VL_CONCAT_WWQ, out, wide65,
                  VL_CONCAT_WWQ(95, 31, 64, o, a, 0x123456789abcdef0ULL));
    STRIDE_APPLY1(VL_CONCAT_WQW, out, wide65,
                  VL_CONCAT_WQW(95, 64, 31, o, 0x123456789abcdef0ULL, a));
    STRIDE_APPLY2(VL_CONCAT_WWW, wideOut, wide65, wide65b, VL_CONCAT_WWW(130, 65, 65, o, a, b));

    STRIDE_VALUE(VL_SEL_IWII, lhs, VL_SEL_IWII(kBits, a, 29U, 32U));
    STRIDE_VALUE(VL_SEL_QWII, lhs, VL_SEL_QWII(kBits, a, 17U, 64U));
    STRIDE_APPLY1(VL_SEL_WWII, out, lhs, VL_SEL_WWII(65, kBits, o, a, 15U, 65U));
    STRIDE_VALUE(VL_BITSEL_IWII, lhs, VL_BITSEL_IWII(kBits, a, 53U));
    STRIDE_APPLY0(VL_ASSIGNBIT_WI, out, VL_ASSIGNBIT_WI(36, o, 0U));
    STRIDE_APPLY0(VL_ASSIGNBIT_WO, out, VL_ASSIGNBIT_WO(37, o));
    STRIDE_APPLY0(VL_ASSIGNSEL_WI, out, VL_ASSIGNSEL_WI(kBits, 25, 29, o, 0x01abcdeU));
    STRIDE_APPLY0(VL_ASSIGNSEL_WQ, out, VL_ASSIGNSEL_WQ(kBits, 57, 17, o, 0x0123456789abcdefULL));
    STRIDE_APPLY1(VL_ASSIGNSEL_WW, out, lhs, VL_ASSIGNSEL_WW(kBits, 65, 13, o, a));

    STRIDE_STORE(CData, VL_SELASSIGN_IW, lhs, v = 0xa5U; VL_SELASSIGN_IW(8, 7, v, a, 29));
    STRIDE_STORE(SData, VL_SELASSIGN_IW, lhs, v = 0xa55aU; VL_SELASSIGN_IW(16, 13, v, a, 27));
    STRIDE_STORE(IData, VL_SELASSIGN_IW, lhs, v = 0xa55aa55aU; VL_SELASSIGN_IW(32, 27, v, a, 31));
    STRIDE_STORE(QData, VL_SELASSIGN_QW, lhs, v = 0xa55aa55a5aa55aa5ULL;
                 VL_SELASSIGN_QW(64, 57, v, a, 19));
    STRIDE_APPLY1(VL_SELASSIGN_WW, out, lhs, VL_SELASSIGN_WW(kBits, 70, o, a, 17));

    constexpr int kStreamBits = 96;
    StridePair<3> stream{VlWide<3>{{0x89abcdefU, 0x01234567U, 0xc56789abU}}};
    STRIDE_APPLY1(VL_STREAML_WWI, out, stream, VL_STREAML_WWI(kStreamBits, o, a, 7U));
    STRIDE_STORE_SIZE(VlQueue<CData>, VL_STREAMR_RWI, 12, stream,
                      VL_STREAMR_RWI(kStreamBits, 8, v, a, 0U));
    STRIDE_STORE_SIZE(VlQueue<IData>, VL_STREAMR_RWI, 3, stream,
                      VL_STREAMR_RWI(kStreamBits, 32, v, a, 0U));
    STRIDE_STORE_SIZE(VlQueue<QData>, VL_STREAMR_RWI, 2, stream,
                      VL_STREAMR_RWI(kStreamBits, 64, v, a, 0U));
    STRIDE_STORE_SIZE(VlQueue<VlWide<3>>, VL_STREAMR_RWI, 1, stream,
                      VL_STREAMR_RWI(kStreamBits, 96, v, a, 0U));
    STRIDE_STORE_SIZE(VlQueue<SData>, VL_STREAML_RWI, 6, stream,
                      VL_STREAML_RWI(kStreamBits, 16, v, a, 7U));
    STRIDE_STORE_SIZE(VlQueue<IData>, VL_STREAML_RWI, 3, stream,
                      VL_STREAML_RWI(kStreamBits, 32, v, a, 7U));
    STRIDE_STORE(VlQueue<QData>, VL_STREAML_RWI, stream,
                 VL_STREAML_RWI(kStreamBits, 64, v, a, 7U));
    StridePair<4> stream128{VlWide<4>{{0x89abcdefU, 0x01234567U, 0xc56789abU, 0x76543210U}}};
    STRIDE_STORE_SIZE(VlQueue<QData>, VL_STREAML_RWI, 2, stream128,
                      VL_STREAML_RWI(128, 64, v, a, 7U));
    STRIDE_STORE_SIZE(VlQueue<VlWide<3>>, VL_STREAML_RWI, 1, stream,
                      VL_STREAML_RWI(kStreamBits, 96, v, a, 7U));

    VlQueue<IData> queueI;
    VlQueue<QData> queueQ;
    for (IData i = 0; i < 6; ++i) queueI.push_back(0x101U + i * 0x31U);
    for (QData i = 0; i < 3; ++i) queueQ.push_back(0x123456789aULL + i * 0x1111111111ULL);
    VlUnpacked<CData, 12> unpackedC{};
    VlUnpacked<SData, 6> unpackedS{};
    VlUnpacked<IData, 3> unpackedI{};
    VlUnpacked<QData, 2> unpackedQ{};
    for (size_t i = 0; i < unpackedC.size(); ++i) unpackedC[i] = 3U + i * 7U;
    for (size_t i = 0; i < unpackedS.size(); ++i) unpackedS[i] = 0x101U + i * 0x111U;
    for (size_t i = 0; i < unpackedI.size(); ++i) unpackedI[i] = 0x123456U + i * 0x111111U;
    for (size_t i = 0; i < unpackedQ.size(); ++i)
        unpackedQ[i] = 0x123456789abULL + i * 0x11111111111ULL;

    STRIDE_APPLY0(VL_PACK_W_RI, out, VL_PACK_W_RI(kBits, 17, o, queueI));
    STRIDE_APPLY0(VL_PACK_W_UI, out, VL_PACK_W_UI(84, 7, o, unpackedC));
    STRIDE_APPLY0(VL_PACK_W_UI, out, VL_PACK_W_UI(90, 15, o, unpackedS));
    STRIDE_APPLY0(VL_PACK_W_UI, out, VL_PACK_W_UI(93, 31, o, unpackedI));
    STRIDE_APPLY0(VL_PACK_W_RQ, out, VL_PACK_W_RQ(kBits, 41, o, queueQ));
    STRIDE_APPLY0(VL_PACK_W_UQ, out, VL_PACK_W_UQ(94, 47, o, unpackedQ));

    VlQueue<VlWide<3>> queueWide;
    VlQueue<Vl4Wide<3>> queueFour;
    queueWide.push_back(wide65.wideValue());
    queueWide.push_back(wide65b.wideValue());
    queueFour.push_back(wide65.fourValue());
    queueFour.push_back(wide65b.fourValue());
    VlUnpacked<VlWide<3>, 2> unpackedWide{};
    VlUnpacked<Vl4Wide<3>, 2> unpackedFour{};
    unpackedWide[0] = wide65.wideValue();
    unpackedWide[1] = wide65b.wideValue();
    unpackedFour[0] = wide65.fourValue();
    unpackedFour[1] = wide65b.fourValue();
    STRIDE_DUAL_VALUE(VL_PACK_I_RW, queueWide, queueFour, VL_PACK_I_RW(31, 65, v));
    STRIDE_DUAL_VALUE(VL_PACK_Q_RW, queueWide, queueFour, VL_PACK_Q_RW(63, 65, v));
    STRIDE_DUAL_APPLY(VL_PACK_W_RW, out, queueWide, queueFour, VL_PACK_W_RW(95, 65, o, v));
    STRIDE_DUAL_APPLY(VL_PACK_W_UW, wideOut, unpackedWide, unpackedFour,
                      VL_PACK_W_UW(130, 65, o, v));
    wide65.check("VL_PACK_*_RW/UW", __LINE__);
    wide65b.check("VL_PACK_*_RW/UW", __LINE__);

#define CHECK_UNPACK(type, name, ...) STRIDE_STORE(type, name, lhs, __VA_ARGS__)
    CHECK_UNPACK(VlQueue<CData>, VL_UNPACK_RI_W, VL_UNPACK_RI_W(7, kBits, v, a));
    CHECK_UNPACK(VlQueue<SData>, VL_UNPACK_RI_W, VL_UNPACK_RI_W(15, kBits, v, a));
    CHECK_UNPACK(VlQueue<IData>, VL_UNPACK_RI_W, VL_UNPACK_RI_W(31, kBits, v, a));
    CHECK_UNPACK(VlQueue<QData>, VL_UNPACK_RQ_W, VL_UNPACK_RQ_W(47, kBits, v, a));
    CHECK_UNPACK(VlQueue<VlWide<2>>, VL_UNPACK_RW_W, VL_UNPACK_RW_W(47, kBits, v, a));
    using UC = VlUnpacked<CData, 12>;
    using US = VlUnpacked<SData, 6>;
    using UI = VlUnpacked<IData, 3>;
    using UQ = VlUnpacked<QData, 2>;
    using UW = VlUnpacked<VlWide<2>, 2>;
    using UUC = VlUnpacked<VlUnpacked<CData, 2>, 3>;
    using UUQ = VlUnpacked<VlUnpacked<QData, 2>, 2>;
    using UUW = VlUnpacked<VlUnpacked<VlWide<2>, 1>, 2>;
    CHECK_UNPACK(UC, VL_UNPACK_UI_W, VL_UNPACK_UI_W(7, 84, v, a));
    CHECK_UNPACK(US, VL_UNPACK_UI_W, VL_UNPACK_UI_W(15, 90, v, a));
    CHECK_UNPACK(UI, VL_UNPACK_UI_W, VL_UNPACK_UI_W(31, 93, v, a));
    CHECK_UNPACK(UQ, VL_UNPACK_UQ_W, VL_UNPACK_UQ_W(47, 94, v, a));
    CHECK_UNPACK(UW, VL_UNPACK_UW_W, VL_UNPACK_UW_W(47, 94, v, a));
    CHECK_UNPACK(UUC, VL_UNPACK_UI_W, VL_UNPACK_UI_W(7, 42, v, a));
    CHECK_UNPACK(UUQ, VL_UNPACK_UQ_W, VL_UNPACK_UQ_W(15, 60, v, a));
    CHECK_UNPACK(UUW, VL_UNPACK_UW_W, VL_UNPACK_UW_W(47, 94, v, a));
#undef CHECK_UNPACK

    STRIDE_APPLY0(VL_EXTEND_WI, out, VL_EXTEND_WI(kBits, 29, o, 0x1234567U));
    STRIDE_APPLY0(VL_EXTEND_WQ, out, VL_EXTEND_WQ(kBits, 61, o, 0x123456789abcdefULL));
    STRIDE_APPLY1(VL_EXTEND_WW, out, wide65, VL_EXTEND_WW(kBits, 65, o, a));
    STRIDE_APPLY0(VL_EXTENDS_WI, out, VL_EXTENDS_WI(kBits, 29, o, 0x1fffffedU));
    STRIDE_APPLY0(VL_EXTENDS_WQ, out, VL_EXTENDS_WQ(kBits, 61, o, 0x1fffffffffffffedULL));
    StridePair<kWords> negative65{VlWide<kWords>{{0xffffffedU, 0xffffffffU, 1U}}};
    STRIDE_APPLY1(VL_EXTENDS_WW, out, negative65, VL_EXTENDS_WW(kBits, 65, o, a));
}

void testStrideConstants() {
    constexpr int kWords = 10;
    constexpr int kBits = kWords * VL_EDATASIZE;
    StridePair<kWords> out;
#define CHECK_STRIDE_CONST(name, ...) STRIDE_APPLY0(name, out, name(kBits, o, __VA_ARGS__))
    CHECK_STRIDE_CONST(VL_CONST_W_1X, 0U);
    CHECK_STRIDE_CONST(VL_CONST_W_2X, 1U, 0U);
    CHECK_STRIDE_CONST(VL_CONST_W_3X, 2U, 1U, 0U);
    CHECK_STRIDE_CONST(VL_CONST_W_4X, 3U, 2U, 1U, 0U);
    CHECK_STRIDE_CONST(VL_CONST_W_5X, 4U, 3U, 2U, 1U, 0U);
    CHECK_STRIDE_CONST(VL_CONST_W_6X, 5U, 4U, 3U, 2U, 1U, 0U);
    CHECK_STRIDE_CONST(VL_CONST_W_7X, 6U, 5U, 4U, 3U, 2U, 1U, 0U);
    CHECK_STRIDE_CONST(VL_CONST_W_8X, 7U, 6U, 5U, 4U, 3U, 2U, 1U, 0U);
#undef CHECK_STRIDE_CONST
#define CHECK_STRIDE_CONSTHI(name, ...) STRIDE_APPLY0(name, out, name(kBits, 64, o, __VA_ARGS__))
    CHECK_STRIDE_CONSTHI(VL_CONSTHI_W_1X, 0U);
    CHECK_STRIDE_CONSTHI(VL_CONSTHI_W_2X, 1U, 0U);
    CHECK_STRIDE_CONSTHI(VL_CONSTHI_W_3X, 2U, 1U, 0U);
    CHECK_STRIDE_CONSTHI(VL_CONSTHI_W_4X, 3U, 2U, 1U, 0U);
    CHECK_STRIDE_CONSTHI(VL_CONSTHI_W_5X, 4U, 3U, 2U, 1U, 0U);
    CHECK_STRIDE_CONSTHI(VL_CONSTHI_W_6X, 5U, 4U, 3U, 2U, 1U, 0U);
    CHECK_STRIDE_CONSTHI(VL_CONSTHI_W_7X, 6U, 5U, 4U, 3U, 2U, 1U, 0U);
    CHECK_STRIDE_CONSTHI(VL_CONSTHI_W_8X, 7U, 6U, 5U, 4U, 3U, 2U, 1U, 0U);
#undef CHECK_STRIDE_CONSTHI
    STRIDE_APPLY0(VL_CONSTLO_W_8X, out, VL_CONSTLO_W_8X(64, o, 7U, 6U, 5U, 4U, 3U, 2U, 1U, 0U));
}

#undef STRIDE_APPLY0
#undef STRIDE_APPLY1
#undef STRIDE_APPLY2
#undef STRIDE_VALUE
#undef STRIDE_STORE
#undef STRIDE_STORE_SIZE
#undef STRIDE_DUAL_VALUE
#undef STRIDE_DUAL_APPLY

int main(int argc, char** argv) {
    VerilatedContext context;
    context.commandArgs(argc, argv);

    testCovergroupStridedWide();

    {
        alignas(EData) unsigned char buffer[9];
        for (auto& byte : buffer) byte = 0xa5U;
        const IData fd = VL_FOPEN_NN("t/t_sys_file_basic_input.dat", "r");
        TEST_CHECK_NZ(fd);
        const IData got = VL_FGETS_IXI(37, static_cast<void*>(buffer + 1), fd);
        VL_FCLOSE_I(fd);
        TEST_CHECK_HEX_EQ(got, 3U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[0]), 0xa5U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[1]), 0x0aU);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[2]), 0x69U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[3]), 0x68U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[4]), 0U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[5]), 0U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[6]), 0xa5U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[7]), 0xa5U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[8]), 0xa5U);
    }

    {
        Vl4Wide<3> wide{};
        wide.aval_mut()[0] = 0x12345678U;
        wide.aval_mut()[1] = 0x9abcdef0U;
        wide.aval_mut()[2] = 0x13579bdfU;
        for (size_t i = 0; i < 3; ++i) wide.bval_mut()[i] = 0xffffffffU;
        const IData fd = VL_FOPEN_NN(VL_STRINGIFY(TEST_OBJ_DIR) "/wide.txt", "r");
        TEST_CHECK_NZ(fd);
        const IData got = VL_FGETS_IXI(72, wide, fd);
        VL_FCLOSE_I(fd);
        TEST_CHECK_EQ(got, 5U);
        TEST_CHECK_HEX_EQ(wide.aval()[0], 0x6964650aU);
        TEST_CHECK_HEX_EQ(wide.aval()[1], 0x77U);
        TEST_CHECK_HEX_EQ(wide.aval()[2], 0U);
        for (size_t i = 0; i < 3; ++i) TEST_CHECK_HEX_EQ(wide.bval()[i], 0U);
        TEST_CHECK_EQ(VL_TO_STRING_W(3, wide.aval()), "'h776964650a");

        const IData eofFd = VL_FOPEN_NN(VL_STRINGIFY(TEST_OBJ_DIR) "/wide.txt", "r");
        TEST_CHECK_NZ(eofFd);
        VL_FGETS_IXI(72, wide, eofFd);
        for (size_t i = 0; i < 3; ++i) {
            wide.aval_mut()[i] = 0x10203040U + static_cast<EData>(i);
            wide.bval_mut()[i] = 0x50607080U + static_cast<EData>(i);
        }
        const Vl4Wide<3> beforeEof = wide;
        const IData eofGot = VL_FGETS_IXI(72, wide, eofFd);
        TEST_CHECK_EQ(eofGot, 0U);
        VL_FCLOSE_I(eofFd);
        for (size_t i = 0; i < 3; ++i) {
            TEST_CHECK_HEX_EQ(wide.aval()[i], beforeEof.aval()[i]);
            TEST_CHECK_HEX_EQ(wide.bval()[i], beforeEof.bval()[i]);
        }
    }

    {
        Vl4Wide<3> lhs{};
        Vl4Wide<3> rhs{};
        Vl4Wide<3> quotient{};
        quotient.aval_mut()[0] = 0x01234567U;
        quotient.aval_mut()[1] = 0x89abcdefU;
        quotient.aval_mut()[2] = 0xfedcba98U;
        quotient.bval_mut()[0] = 0x13579bdfU;
        quotient.bval_mut()[1] = 0x2468ace0U;
        quotient.bval_mut()[2] = 0xaaaaaaaaU;
        lhs.aval_mut()[0] = 100U;
        rhs.aval_mut()[0] = 3U;
        VL_DIV_WWW(72, quotient.aval_mut(), lhs.aval(), rhs.aval());
        TEST_CHECK_HEX_EQ(quotient.aval()[0], 33U);
        TEST_CHECK_HEX_EQ(quotient.aval()[1], 0U);
        TEST_CHECK_HEX_EQ(quotient.aval()[2], 0U);
        TEST_CHECK_EQ(VL_ITOR_D_W(72, quotient.aval()), 33.0);
        TEST_CHECK_HEX_EQ(quotient.bval()[0], 0x13579bdfU);
        TEST_CHECK_HEX_EQ(quotient.bval()[1], 0x2468ace0U);
        TEST_CHECK_HEX_EQ(quotient.bval()[2], 0xaaaaaaaaU);

        Vl4Wide<3> unsignedValue{};
        unsignedValue.aval_mut()[0] = 3U;
        unsignedValue.aval_mut()[1] = 1U;
        unsignedValue.bval_mut()[0] = 0x01234567U;
        unsignedValue.bval_mut()[1] = 0x89abcdefU;
        unsignedValue.bval_mut()[2] = 0xfedcba98U;
        TEST_CHECK_EQ(VL_ITOR_D_W(72, unsignedValue.aval()), 4294967299.0);
        TEST_CHECK_HEX_EQ(unsignedValue.bval()[0], 0x01234567U);
        TEST_CHECK_HEX_EQ(unsignedValue.bval()[1], 0x89abcdefU);
        TEST_CHECK_HEX_EQ(unsignedValue.bval()[2], 0xfedcba98U);

        Vl4Wide<3> signedValue{};
        signedValue.aval_mut()[0] = 0U;
        signedValue.aval_mut()[1] = 0xffffffffU;
        signedValue.aval_mut()[2] = 0xffU;
        signedValue.bval_mut()[0] = 0x13579bdfU;
        signedValue.bval_mut()[1] = 0x2468ace0U;
        signedValue.bval_mut()[2] = 0xaaaaaaaaU;
        TEST_CHECK_EQ(VL_ISTOR_D_W(72, signedValue.aval()), -4294967296.0);
        TEST_CHECK_HEX_EQ(signedValue.bval()[0], 0x13579bdfU);
        TEST_CHECK_HEX_EQ(signedValue.bval()[1], 0x2468ace0U);
        TEST_CHECK_HEX_EQ(signedValue.bval()[2], 0xaaaaaaaaU);
    }

    {
        TEST_CHECK_EQ(VL_TO_STRING(C4Data{0xfU, 0xfU}), "'hx");
        TEST_CHECK_EQ(VL_TO_STRING(S4Data{0U, 0xfU}), "'hz");
        TEST_CHECK_EQ(VL_TO_STRING(I4Data{1U, 1U}), "'hX");
        TEST_CHECK_EQ(VL_TO_STRING(Q4Data{9U, 6U}), "'hZ");
        TEST_CHECK_EQ(VL_TO_STRING(E4Data{5U, 0xfU}), "'hX");
        TEST_CHECK_EQ(VL_TO_STRING(C4Data{0xaU, 0U}), "'ha");
        TEST_CHECK_EQ(VL_TO_STRING(C4Data{0U, 0U}), "'h0");

        const I4Data scalar{0xdf0519U, 0x0fff16U};
        TEST_CHECK_EQ(VL_TO_STRING(scalar), "'hdxzXXZ");
        Vl4Wide<3> wide{};
        wide.aval_mut()[0] = scalar.aval();
        wide.bval_mut()[0] = scalar.bval();
        TEST_CHECK_EQ(VL_TO_STRING(wide), VL_TO_STRING(scalar));

        Vl4Wide<3> queuedWide{};
        queuedWide.aval_mut()[0] = 1U;
        queuedWide.bval_mut()[0] = 0xf0U;
        queuedWide.aval_mut()[1] = 0xfU;
        queuedWide.bval_mut()[1] = 0xfU;
        TEST_CHECK_EQ(VL_TO_STRING(queuedWide), "'hx000000z1");

        VlQueue<Vl4Wide<3>> queue;
        queue.push_back(queuedWide);
        TEST_CHECK_EQ(VL_TO_STRING(queue), "'{'hx000000z1}");
    }

    {
        Vl4Wide<3> wide{};
        wide.aval_mut()[0] = 0U;
        wide.aval_mut()[1] = 0U;
        wide.aval_mut()[2] = 1U;
        wide.bval_mut()[0] = 0x12345678U;
        wide.bval_mut()[1] = 0x9abcdef0U;
        wide.bval_mut()[2] = 0x13579bdfU;
        TEST_CHECK_EQ(VL_CLOG2_W(3, vl_wide_input(wide)), 64U);
        TEST_CHECK_EQ(VL_CLOG2_W(3, vl_wide_input(wide.aval())), 64U);
        TEST_CHECK_EQ(VL_CLOG2_W(3, vl_wide_input(wide.aval_mut())), 64U);
        TEST_CHECK_HEX_EQ(wide.bval()[0], 0x12345678U);
        TEST_CHECK_HEX_EQ(wide.bval()[1], 0x9abcdef0U);
        TEST_CHECK_HEX_EQ(wide.bval()[2], 0x13579bdfU);
    }

    {
        const char* argsp[] = {"+ONE=5"};
        context.commandArgsAdd(1, argsp);
        EData words[2] = {0U, 0xdecafbadU};
        const IData got = VL_VALUEPLUSARGS_INW(8, "ONE=%d", WXDataOutP<>::external(words));
        TEST_CHECK_EQ(got, 1U);
        TEST_CHECK_EQ(words[0], 5U);
        TEST_CHECK_HEX_EQ(words[1], 0xdecafbadU);

        Vl4Wide<4> wide{};
        for (size_t i = 0; i < 4; ++i) {
            wide.aval_mut()[i] = 0x10203040U + static_cast<EData>(i);
            wide.bval_mut()[i] = 0x50607080U + static_cast<EData>(i);
        }
        const IData wideGot = VL_VALUEPLUSARGS_INW(72, "ONE=%d", wide);
        TEST_CHECK_EQ(wideGot, 1U);
        TEST_CHECK_EQ(wide.aval()[0], 5U);
        TEST_CHECK_EQ(wide.aval()[1], 0U);
        TEST_CHECK_EQ(wide.aval()[2], 0U);
        TEST_CHECK_EQ(wide.aval()[3], 0x10203043U);
        for (size_t i = 0; i < 3; ++i) TEST_CHECK_EQ(wide.bval()[i], 0U);
        TEST_CHECK_EQ(wide.bval()[3], 0x50607083U);

        for (size_t i = 0; i < 4; ++i) {
            wide.aval_mut()[i] = 0x90a0b0c0U + static_cast<EData>(i);
            wide.bval_mut()[i] = 0xd0e0f000U + static_cast<EData>(i);
        }
        const Vl4Wide<4> beforeNoMatch = wide;
        const IData noMatchGot = VL_VALUEPLUSARGS_INW(72, "MISSING=%d", wide);
        TEST_CHECK_EQ(noMatchGot, 0U);
        for (size_t i = 0; i < 4; ++i) {
            TEST_CHECK_EQ(wide.aval()[i], beforeNoMatch.aval()[i]);
            TEST_CHECK_EQ(wide.bval()[i], beforeNoMatch.bval()[i]);
        }
    }

    testWideSourceCompatibility();
    testStrideArithmetic();
    testStrideDataMovement();
    testStrideConstants();

    if (errors != 0) return 10;
    VL_PRINTF("*-* All Finished *-*\n");
    return 0;
}
