// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
//
// Code available from: https://verilator.org
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
///
/// \file
/// \brief Verilated common data type containers
///
/// verilated.h should be included instead of this file.
///
/// Those macro/function/variable starting or ending in _ are internal,
/// however many of the other function/macros here are also internal.
///
//*************************************************************************

#ifndef VERILATOR_VERILATED_TYPES_H_
#define VERILATOR_VERILATED_TYPES_H_

#ifndef VERILATOR_VERILATED_H_INTERNAL_
#error "verilated_types.h should only be included by verilated.h"
#endif

#include <algorithm>
#include <array>
#include <atomic>
#include <deque>
#include <functional>
#include <initializer_list>
#include <map>
#include <memory>
#include <new>
#include <set>
#include <string>
#include <type_traits>
#include <utility>

class VlClass;
template <typename T_Class>
class VlClassRef;
class VlProcess;
template <typename T_Value, std::size_t N_Depth>
class VlUnpacked;
template <typename T_Value, std::size_t N_Depth>
class VlUnpackedSliceRef;
template <std::size_t N_Words>
struct VlWide;

//=========================================================================
// Debug functions

#ifdef VL_DEBUG
/// Evaluate statement if VL_DEBUG defined
#define VL_DEBUG_IFDEF(stmt) \
    do { stmt } while (false)
/// Evaluate statement if VL_DEBUG defined and Verilated::debug() enabled
#define VL_DEBUG_IF(stmt) \
    do { \
        if (VL_UNLIKELY(Verilated::debug())) { stmt } \
    } while (false)
#else
// We intentionally do not compile the stmt to improve compile speed
#define VL_DEBUG_IFDEF(stmt) \
    do { \
    } while (false)
#define VL_DEBUG_IF(stmt) \
    do { \
    } while (false)
#endif

//===================================================================
/// Verilog four-state packed bit containers.

#define _FOURSTATE_DATA_IMPL(T) \
    using stored_type = T; \
    stored_type m_aval; /* aval of four-state value */ \
    stored_type m_bval; /* bval of four-state value */ \
    const stored_type& aval() const VL_MT_SAFE { return m_aval; } \
    const stored_type& bval() const VL_MT_SAFE { return m_bval; } \
    stored_type& aval_mut() VL_MT_SAFE { return m_aval; } \
    stored_type& bval_mut() VL_MT_SAFE { return m_bval; }

struct C4Data final {
    _FOURSTATE_DATA_IMPL(CData)
};
static_assert(sizeof(C4Data) == sizeof(CData) * 2,
              "One four-state bit is stored in two two-state bits");
struct S4Data final {
    _FOURSTATE_DATA_IMPL(SData)
};
static_assert(sizeof(S4Data) == sizeof(SData) * 2,
              "One four-state bit is stored in two two-state bits");
struct I4Data final {
    _FOURSTATE_DATA_IMPL(IData)
};
static_assert(sizeof(I4Data) == sizeof(IData) * 2,
              "One four-state bit is stored in two two-state bits");
struct Q4Data final {
    _FOURSTATE_DATA_IMPL(QData)
};
static_assert(sizeof(Q4Data) == sizeof(QData) * 2,
              "One four-state bit is stored in two two-state bits");
struct E4Data final {
    _FOURSTATE_DATA_IMPL(EData)
    void operator=(const I4Data other) {
        m_aval = static_cast<stored_type>(other.m_aval);
        m_bval = static_cast<stored_type>(other.m_bval);
    }
    operator I4Data() const { return I4Data{m_aval, m_bval}; }
};
static_assert(sizeof(E4Data) == sizeof(EData) * 2,
              "One four-state bit is stored in two two-state bits");
#undef _FOURSTATE_DATA_IMPL

template <typename>
struct VlIsFourstate : public std::false_type {};
template <>
struct VlIsFourstate<C4Data> : public std::true_type {};
template <>
struct VlIsFourstate<S4Data> : public std::true_type {};
template <>
struct VlIsFourstate<I4Data> : public std::true_type {};
template <>
struct VlIsFourstate<Q4Data> : public std::true_type {};
template <>
struct VlIsFourstate<E4Data> : public std::true_type {};

//===================================================================
/// Verilog wide packed bit container.
/// Similar to std::array<EData, N>, but lighter weight, only methods needed
/// by Verilator, to help compile time.
///
/// A 'struct' as we want this to be an aggregate type that allows
/// static aggregate initialization. Consider data members private.
///
/// For example a Verilog "bit [94:0]" will become a VlWide<3> because 3*32
/// bits are needed to hold the 95 bits. The MSB (bit 96) must always be
/// zero in memory, but during intermediate operations in the Verilated
/// internals is unpredictable.

// Read-Write VlWide handle
template <std::size_t N_Stride = 1>
class WXDataOutP final {
    EData* m_datap;  // The backing store - non const as the handle is assignable

    // Use WXDataInP::external() to create a handle from a raw pointer
    explicit WXDataOutP(EData* datap) VL_PURE : m_datap{datap} {}

public:
    static constexpr size_t values_stride = N_Stride;

    // FACTORY METHODS
    // Create a handle from a raw pointer - only to be used in verilated*.h
    static WXDataOutP external(EData* datap) VL_PURE { return WXDataOutP{datap}; }

    // CONSTRUCTORS
    template <std::size_t N_Words, std::size_t N_StrideCtor = N_Stride,
              typename std::enable_if<N_StrideCtor == 1, int>::type = 0>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WXDataOutP(VlWide<N_Words>& vlWide) VL_PURE : m_datap{vlWide.data()} {}
    WXDataOutP(const WXDataOutP<N_Stride>& other) VL_PURE = default;
    WXDataOutP(WXDataOutP<N_Stride>&& other) VL_PURE = default;
    WXDataOutP& operator=(const WXDataOutP<N_Stride>& other) VL_PURE = default;

    // METHODS
    EData* datap() const VL_PURE { return m_datap; }
    operator bool() const VL_PURE { return m_datap; }
    EData& operator[](size_t index) const VL_PURE { return m_datap[index * N_Stride]; }
    WXDataOutP operator+(size_t index) const VL_PURE {
        return WXDataOutP(m_datap + index * N_Stride);
    }
    WXDataOutP operator+(int index) const VL_PURE {
        return WXDataOutP(m_datap + index * N_Stride);
    }
};
static_assert(sizeof(WXDataOutP<>) == sizeof(EData*), "WXDataOutP should be a single pointer");

// Read-Only VlWide handle
template <std::size_t N_Stride = 1>
class WXDataInP final {
    const EData* m_datap;  // The backing store - non const as the handle is assignable

    // Use WXDataInP::external() to create a handle from a raw pointer
    explicit WXDataInP(const EData* datap) VL_PURE : m_datap{datap} {}

public:
    static constexpr size_t values_stride = N_Stride;

    // FACTORY METHODS
    // Create a handle from a raw pointer - only to be used in verilated*.h
    static WXDataInP external(const EData* datap) VL_PURE { return WXDataInP{datap}; }

    // Initialize with 'nullptr'
    explicit WXDataInP(std::nullptr_t) VL_PURE : m_datap{nullptr} {}
    template <std::size_t N_Words, std::size_t N_StrideCtor = N_Stride,
              typename std::enable_if<N_StrideCtor == 1, int>::type = 0>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WXDataInP(const VlWide<N_Words>& vlWide) VL_PURE : m_datap{vlWide.data()} {}
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WXDataInP(WXDataOutP<N_Stride> other) VL_PURE : m_datap{other.datap()} {}
    WXDataInP(const WXDataInP& other) VL_PURE = default;
    WXDataInP(WXDataInP&& other) VL_PURE = default;
    WXDataInP& operator=(const WXDataInP& other) VL_PURE = default;
    template <std::size_t N_Words>
    WXDataInP& operator=(const VlWide<N_Words>& vlWide) VL_PURE {
        static_assert(N_Stride == 1, "VlWide uses contiguous word storage");
        m_datap = vlWide.data();
        return *this;
    }
    WXDataInP& operator=(WXDataOutP<N_Stride> other) VL_PURE {
        m_datap = other.datap();
        return *this;
    }

    // METHODS
    const EData* datap() const VL_PURE { return m_datap; }
    operator bool() const VL_PURE { return m_datap; }
    const EData& operator[](size_t index) const VL_PURE { return m_datap[index * N_Stride]; }
    WXDataInP operator+(size_t index) const VL_PURE {
        return WXDataInP(m_datap + index * N_Stride);
    }
    WXDataInP operator+(int index) const VL_PURE { return WXDataInP(m_datap + index * N_Stride); }
};
static_assert(sizeof(WXDataInP<>) == sizeof(EData*), "WXDataInP should be a single pointer");

class WDataOutPAny final {
    EData* const m_datap;  // The backing store
    const std::size_t m_stride;  // Stride to a next word

public:
    WDataOutPAny(const WDataOutPAny& other) VL_PURE = default;
    template <std::size_t N_Stride>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataOutPAny(WXDataOutP<N_Stride> data) VL_PURE : m_datap{data.datap()},
                                                                     m_stride{N_Stride} {}
    template <std::size_t N_Words>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataOutPAny(VlWide<N_Words>& data) VL_PURE : m_datap{data.data()},
                                                                 m_stride{1} {}

    EData* datap() const VL_PURE { return m_datap; }
    std::size_t stride() const VL_PURE { return m_stride; }
    EData& operator[](size_t index) const VL_PURE { return m_datap[index * m_stride]; }
};

class WDataInPAny final {
    const EData* const m_datap;  // The backing store
    const std::size_t m_stride;  // Stride to a next word

public:
    /* implicit */ WDataInPAny(const WDataInPAny& other) VL_PURE : m_datap{other.m_datap},
                                                                   m_stride{other.m_stride} {}
    explicit WDataInPAny(std::nullptr_t) VL_PURE : m_datap{nullptr}, m_stride{1} {}
    template <std::size_t N_Words>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInPAny(const VlWide<N_Words>& data) VL_PURE : m_datap{data.data()},
                                                                      m_stride{1} {}
    template <std::size_t N_Stride>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInPAny(WXDataInP<N_Stride> data) VL_PURE : m_datap{data.datap()},
                                                                   m_stride{N_Stride} {}
    template <std::size_t N_Stride>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInPAny(WXDataOutP<N_Stride> data) VL_PURE : m_datap{data.datap()},
                                                                    m_stride{N_Stride} {}

    const EData* datap() const VL_PURE { return m_datap; }
    std::size_t stride() const VL_PURE { return m_stride; }
    operator bool() const VL_PURE { return m_datap; }
    const EData& operator[](size_t index) const VL_PURE { return m_datap[index * m_stride]; }
};

#ifndef VL_NO_LEGACY

// Read-Write VlWide handle
class WDataOutP final {
    EData* m_datap;  // The backing store - non const as the handle is assignable

    // Use WDataOutP::external() to create a handle from a raw pointer
    explicit WDataOutP(EData* datap) VL_PURE : m_datap{datap} {}

public:
    // FACTORY METHODS
    // Create a handle from a raw pointer - only to be used in verilated*.h
    static WDataOutP external(EData* datap) VL_PURE { return WDataOutP{datap}; }

    // CONSTRUCTORS
    // Implicit conversion from 'VlWide'
    template <std::size_t N_Words>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataOutP(VlWide<N_Words>& vlWide) VL_PURE : m_datap{vlWide.data()} {}
    // From newer types
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataOutP(WXDataOutP<1> other) VL_PURE : m_datap{other.datap()} {}
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataOutP(WDataOutPAny other) VL_PURE : m_datap{other.datap()} {
        VL_DEBUG_IFDEF(assert(other.stride() == 1););
    }
    WDataOutP(const WDataOutP& other) VL_PURE = default;
    WDataOutP(WDataOutP&& other) VL_PURE = default;
    WDataOutP& operator=(const WDataOutP& other) VL_PURE = default;

    // METHODS
    EData* datap() const VL_PURE { return m_datap; }
    operator bool() const VL_PURE { return m_datap; }
    operator WXDataOutP<1>() const VL_PURE { return WXDataOutP<1>::external(m_datap); }
    operator WDataOutPAny() const VL_PURE { return WXDataOutP<1>::external(m_datap); }
    operator WDataInPAny() const VL_PURE { return WXDataInP<1>::external(m_datap); }
    EData& operator[](size_t index) const VL_PURE { return m_datap[index]; }
    WDataOutP operator+(size_t index) const VL_PURE { return WDataOutP(m_datap + index); }
    WDataOutP operator+(int index) const VL_PURE { return WDataOutP(m_datap + index); }
};
static_assert(sizeof(WDataOutP) == sizeof(EData*), "WDataOutP should be a single pointer");

// Read-Only VlWide handle
class WDataInP final {
    const EData* m_datap;  // The backing store - non const as the handle is assignable

    // Use WDataInP::external() to create a handle from a raw pointer
    explicit WDataInP(const EData* datap) VL_PURE : m_datap{datap} {}

public:
    // FACTORY METHODS
    // Create a handle from a raw pointer - only to be used in verilated*.h
    static WDataInP external(const EData* datap) VL_PURE { return WDataInP{datap}; }

    // CONSTRUCTORS
    // Implicit conversion from 'VlWide'
    template <std::size_t N_Words>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInP(VlWide<N_Words>& vlWide) VL_PURE : m_datap{vlWide.data()} {}
    // Implicit conversion from 'const VlWide'
    template <std::size_t N_Words>
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInP(const VlWide<N_Words>& vlWide) VL_PURE : m_datap{vlWide.data()} {}
    // Implicit conversion from 'WDataOutP'
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInP(const WDataOutP& owp) VL_PURE : m_datap{owp.datap()} {}
    // From newer types
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInP(WXDataInP<1> other) VL_PURE : m_datap{other.datap()} {}
    // Implicit conversion from 'WXDataOutP'
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInP(WXDataOutP<1> owp) VL_PURE : m_datap{owp.datap()} {}
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInP(WDataOutPAny owp) VL_PURE : m_datap{owp.datap()} {
        assert(owp.stride() == 1);
    }
    // cppcheck-suppress noExplicitConstructor
    /* implicit */ WDataInP(WDataInPAny other) VL_PURE : m_datap{other.datap()} {
        assert(other.stride() == 1);
    }
    // Initialize with 'nullptr'
    explicit WDataInP(std::nullptr_t) VL_PURE : m_datap{nullptr} {}
    WDataInP(const WDataInP& other) VL_PURE = default;
    WDataInP(WDataInP&& other) VL_PURE = default;
    WDataInP& operator=(const WDataInP& other) VL_PURE = default;

    // METHODS
    const EData* datap() const VL_PURE { return m_datap; }
    operator bool() const VL_PURE { return m_datap; }
    operator WXDataInP<1>() const VL_PURE { return WXDataInP<1>::external(m_datap); }
    operator WDataInPAny() const VL_PURE { return WXDataInP<1>::external(m_datap); }
    const EData& operator[](size_t index) const VL_PURE { return m_datap[index]; }
    WDataInP operator+(size_t index) const VL_PURE { return WDataInP(m_datap + index); }
    WDataInP operator+(int index) const VL_PURE { return WDataInP(m_datap + index); }
};
static_assert(sizeof(WDataInP) == sizeof(EData*), "WDataInP should be a single pointer");

inline int _vl_cmp_w(int words, WDataInP const lwp, WDataInP const rwp) VL_PURE;

#endif

template <std::size_t N_Words>
struct VlWide final {
    static constexpr size_t Words = N_Words;

    // MEMBERS
    // This should be the only data member, otherwise generated static initializers need updating
    EData m_storage[N_Words];  // Contents of the packed array

    // CONSTRUCTORS
    // Default constructors and destructor are used. Note however that C++20 requires that
    // aggregate types do not have a user declared constructor, not even an explicitly defaulted
    // one.

    // OPERATOR METHODS
    bool operator==(const VlWide<N_Words>& that) const VL_PURE {
        return std::memcmp(m_storage, that.m_storage, N_Words * sizeof(EData)) == 0;
    }
    bool operator!=(const VlWide<N_Words>& that) const VL_PURE { return !(*this == that); }
    EData& operator[](size_t index) VL_MT_SAFE { return m_storage[index]; }
    const EData& operator[](size_t index) const VL_MT_SAFE { return m_storage[index]; }
    VlWide<N_Words>& operator&=(const VlWide& rhs) {
        VL_AND_W(N_Words, aval_mut(), aval(), rhs.aval());
        return *this;
    }
    VlWide<N_Words>& operator|=(const VlWide& rhs) {
        VL_OR_W(N_Words, aval_mut(), aval(), rhs.aval());
        return *this;
    }
    VlWide<N_Words>& operator^=(const VlWide& rhs) {
        VL_XOR_W(N_Words, aval_mut(), aval(), rhs.aval());
        return *this;
    }
    VlWide<N_Words>& operator+=(const VlWide& rhs) {
        VL_ADD_W(N_Words, aval_mut(), aval(), rhs.aval());
        return *this;
    }
    VlWide<N_Words>& operator*=(const VlWide& rhs) {
        VlWide<N_Words> out{};
        VL_MUL_W(N_Words, out.aval_mut(), aval(), rhs.aval());
        for (size_t i = 0; i < N_Words; ++i) m_storage[i] = out.m_storage[i];
        return *this;
    }

    // METHODS
    EData& at(size_t index) VL_MT_SAFE { return m_storage[index]; }
    const EData& at(size_t index) const VL_MT_SAFE { return m_storage[index]; }
    size_t size() const VL_PURE { return N_Words; }
    EData* data() VL_MT_SAFE { return &m_storage[0]; }
    const EData* data() const VL_MT_SAFE { return &m_storage[0]; }
    inline bool operator<(const VlWide<N_Words>& rhs) const VL_PURE;

    WXDataInP<> aval() const VL_PURE { return WXDataInP<>::external(data()); }
    WXDataOutP<> aval_mut() VL_PURE { return WXDataOutP<>::external(data()); }
};

// Type trait to check if a type is VlWide
template <typename>
struct VlIsVlWide : public std::false_type {};
template <std::size_t N_Words>
struct VlIsVlWide<VlWide<N_Words>> : public std::true_type {};

// Opaque handles to backing store of a VlWide, These are used to pass the
// backing store to runtime functions without having to template all the
// runtime functions on the VlWide template patameters. They created via
// implicit constructors from any VlWide, so a VlWide can be passed directly
// to functions that take one of these handles. The handles are 'opaque' in
// the sense that they are not primitive C++ types. They have necessary
// operators defined to allow them to behave like pointers to the extent
// it is necessary to implement the runtime functions. They are still only
// a single pointer underneath, so they will be passed in registers.

template <std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline int _vl_cmp_w(int words, WXDataInP<N_StrideLeft> lwp, WXDataInP<N_StrideRight> rwp) VL_PURE;

template <std::size_t N_Words>
bool VlWide<N_Words>::operator<(const VlWide<N_Words>& rhs) const VL_PURE {
    return _vl_cmp_w(N_Words, aval(), rhs.aval()) < 0;
}

template <std::size_t N_Words>
struct Vl4Wide final {
    static constexpr size_t Words = N_Words;
    static constexpr size_t TotalWords = N_Words * 2;

    // MEMBERS
    // This should be the only data member, otherwise generated static initializers need updating
    E4Data m_storage[Words];  // Contents of the packed array

    // CONSTRUCTORS
    // Default constructors and destructor are used. Note however that C++20 requires that
    // aggregate types do not have a user declared constructor, not even an explicitly defaulted
    // one.

    // OPERATOR METHODS
    bool operator==(const Vl4Wide<N_Words>& that) const VL_PURE {
        static_assert(sizeof(E4Data) % 8 == 0, "m_storage must be packed so memcmp works");
        return std::memcmp(m_storage, that.m_storage, N_Words * sizeof(E4Data)) == 0;
    }
    bool operator!=(const Vl4Wide<N_Words>& that) const VL_PURE { return !(*this == that); }
    E4Data& operator[](size_t index) VL_MT_SAFE { return m_storage[index]; }
    const E4Data& operator[](size_t index) const VL_MT_SAFE { return m_storage[index]; }

    // METHODS
    E4Data& at(size_t index) VL_MT_SAFE { return m_storage[index]; }
    const E4Data& at(size_t index) const VL_MT_SAFE { return m_storage[index]; }
    size_t size() const VL_PURE { return N_Words; }
    E4Data* data() VL_MT_SAFE { return &m_storage[0]; }
    const E4Data* data() const VL_MT_SAFE { return &m_storage[0]; }
    inline bool operator<(const Vl4Wide<N_Words>& rhs) const VL_PURE;

    WXDataInP<2> aval() const VL_PURE { return WXDataInP<2>::external(&m_storage[0].m_aval); }
    WXDataInP<2> bval() const VL_PURE { return WXDataInP<2>::external(&m_storage[0].m_bval); }
    WXDataOutP<2> aval_mut() VL_PURE { return WXDataOutP<2>::external(&m_storage[0].m_aval); }
    WXDataOutP<2> bval_mut() VL_PURE { return WXDataOutP<2>::external(&m_storage[0].m_bval); }
};

template <std::size_t N_Words>
struct VlIsFourstate<Vl4Wide<N_Words>> : public std::true_type {};

template <std::size_t N_Words>
bool Vl4Wide<N_Words>::operator<(const Vl4Wide<N_Words>& rhs) const VL_PURE {
    // sort first by aval() since usually there will be a difference (if so, we will be able to
    // omit bval() traversal) and operator<() is only used for ordering in std::map
    const int avalCmp = _vl_cmp_w(N_Words, aval(), rhs.aval());
    return avalCmp < 0 || (avalCmp == 0 && _vl_cmp_w(N_Words, bval(), rhs.bval()) < 0);
}

template <typename T>
inline auto VL_PURE vl_wide_input(const T& value) -> decltype(value.aval()) {
    return value.aval();
}
template <std::size_t N_Stride>
inline WXDataInP<N_Stride> vl_wide_input(WXDataInP<N_Stride> value) VL_PURE {
    return value;
}
template <std::size_t N_Stride>
inline WXDataInP<N_Stride> vl_wide_input(WXDataOutP<N_Stride> value) VL_PURE {
    return WXDataInP<N_Stride>{value};
}
template <std::size_t N_Words>
inline WXDataInP<> vl_wide_input(const EData (&words)[N_Words]) VL_PURE {
    return WXDataInP<>::external(words);
}

//===================================================================
// String formatters (required by below containers)

extern std::string VL_TO_STRING_W(int words, WDataInPAny obj);
extern std::string VL_TO_STRING_W(int words, WDataInPAny aval, WDataInPAny bval);

extern std::string VL_TO_STRING(CData lhs);
extern std::string VL_TO_STRING(SData lhs);
extern std::string VL_TO_STRING(IData lhs);
extern std::string VL_TO_STRING(QData lhs);
extern std::string VL_TO_STRING(C4Data lhs);
extern std::string VL_TO_STRING(S4Data lhs);
extern std::string VL_TO_STRING(I4Data lhs);
extern std::string VL_TO_STRING(Q4Data lhs);
extern std::string VL_TO_STRING(E4Data lhs);
extern std::string VL_TO_STRING(double lhs);
extern std::string VL_TO_STRING(const std::string& obj) VL_PURE;
template <std::size_t N_Words>
inline std::string VL_TO_STRING(const VlWide<N_Words>& obj) {
    return VL_TO_STRING_W(N_Words, obj.aval());
}
template <std::size_t N_Words>
inline std::string VL_TO_STRING(const Vl4Wide<N_Words>& obj) {
    return VL_TO_STRING_W(N_Words, obj.aval(), obj.bval());
}

//=========================================================================
// Declare net data types

#ifndef VL_NO_LEGACY
#define VL_SIG8(name, msb, lsb) CData name  ///< Declare signal, 1-8 bits
#define VL_SIG16(name, msb, lsb) SData name  ///< Declare signal, 9-16 bits
#define VL_SIG64(name, msb, lsb) QData name  ///< Declare signal, 33-64 bits
#define VL_SIG(name, msb, lsb) IData name  ///< Declare signal, 17-32 bits
#define VL_SIGW(name, msb, lsb, words) VlWide<words> name  ///< Declare signal, 65+ bits
#endif

#define VL_IN8(name, msb, lsb) CData name  ///< Declare input signal, 1-8 bits
#define VL_IN16(name, msb, lsb) SData name  ///< Declare input signal, 9-16 bits
#define VL_IN64(name, msb, lsb) QData name  ///< Declare input signal, 33-64 bits
#define VL_IN(name, msb, lsb) IData name  ///< Declare input signal, 17-32 bits
#define VL_INW(name, msb, lsb, words) VlWide<words> name  ///< Declare input signal, 65+ bits
#define VL_INOUT8(name, msb, lsb) CData name  ///< Declare bidir signal, 1-8 bits
#define VL_INOUT16(name, msb, lsb) SData name  ///< Declare bidir signal, 9-16 bits
#define VL_INOUT64(name, msb, lsb) QData name  ///< Declare bidir signal, 33-64 bits
#define VL_INOUT(name, msb, lsb) IData name  ///< Declare bidir signal, 17-32 bits
#define VL_INOUTW(name, msb, lsb, words) VlWide<words> name  ///< Declare bidir signal, 65+ bits
#define VL_OUT8(name, msb, lsb) CData name  ///< Declare output signal, 1-8 bits
#define VL_OUT16(name, msb, lsb) SData name  ///< Declare output signal, 9-16 bits
#define VL_OUT64(name, msb, lsb) QData name  ///< Declare output signal, 33-64 bits
#define VL_OUT(name, msb, lsb) IData name  ///< Declare output signal, 17-32 bits
#define VL_OUTW(name, msb, lsb, words) VlWide<words> name  ///< Declare output signal, 65+ bits

//===================================================================
// Functions needed here

constexpr IData VL_CLOG2_CE_Q(QData lhs) VL_PURE {
    // constexpr usage only! Recuses to meet C++11 constexpr func limitations
    return lhs <= 1 ? 0 : VL_CLOG2_CE_Q((lhs + 1) >> 1ULL) + 1;
}

//===================================================================
// Random

// Random Number Generator with internal state
class VlRNG VL_NOT_FINAL {
    std::array<uint64_t, 2> m_state;

public:
    // The default constructor simply sets state, to avoid vl_rand64()
    // having to check for construction at each call
    // Alternative: seed with zero and check on rand64() call
    VlRNG() VL_MT_SAFE;
    explicit VlRNG(uint64_t seed) VL_PURE;
    void srandom(uint64_t n) VL_MT_UNSAFE;
    std::string get_randstate() const VL_MT_UNSAFE;
    void set_randstate(const std::string& state) VL_MT_UNSAFE;
    uint64_t rand64() VL_MT_UNSAFE;
    // Threadsafe, but requires use on vl_thread_rng or vl_current_rng
    static uint64_t vl_thread_rng_rand64() VL_MT_SAFE;
    static uint64_t vl_current_rng_rand64() VL_MT_SAFE;
    static VlRNG& vl_thread_rng() VL_MT_SAFE;
};

// VlRNG that also counts how often it was reseeded, for randomize() to notice.
class VlRNGReseeds final : public VlRNG {
    uint64_t m_reseeds = 0;  // Times the state was set from outside

public:
    void srandom(uint64_t n) VL_MT_UNSAFE {
        VlRNG::srandom(n);
        ++m_reseeds;
    }
    void set_randstate(const std::string& state) VL_MT_UNSAFE {
        VlRNG::set_randstate(state);
        ++m_reseeds;
    }
    uint64_t reseeds() const VL_MT_UNSAFE { return m_reseeds; }
};

//===================================================================
// Metadata of processes
using VlProcessRef = std::shared_ptr<VlProcess>;
class VlForkSync;
class VlForkSyncState;

class VlProcess final {
    // MEMBERS
    int m_state;  // Current state of the process
    VlProcessRef m_parentp = nullptr;  // Parent process, if exists
    std::set<VlProcess*> m_children;  // Active child processes
    std::shared_ptr<VlForkSyncState> m_forkSyncOnKillp
        = nullptr;  // Optional fork..join counter to decrement on kill
    bool m_forkSyncOnKillDone = false;  // Ensure on-kill callback fires only once
    VlRNG m_rng;  // Per-process RNG (IEEE 1800-2023 18.14)

    // Thread-local current process pointer for hierarchical object seeding
    static thread_local VlProcess* t_currentp;

public:
    // std::process object of this process, not owned. Cleared by its destructor.
    VlClass* m_selfp = nullptr;

    // TYPES
    enum : int {  // Type int for compatibility with $c
        FINISHED = 0,
        RUNNING = 1,
        WAITING = 2,
        SUSPENDED = 3,
        KILLED = 4,
    };

    // CONSTRUCTORS
    // Construct independent process
    VlProcess()
        : m_state{RUNNING} {}
    // Construct child process of parent
    explicit VlProcess(VlProcessRef parentp)
        : m_state{RUNNING}
        , m_parentp{parentp} {
        m_parentp->attach(this);
    }

    ~VlProcess() {
        if (m_parentp) m_parentp->detach(this);
        if (t_currentp == this) t_currentp = m_parentp.get();
    }

    void attach(VlProcess* childp) { m_children.insert(childp); }
    void detach(VlProcess* childp) { m_children.erase(childp); }

    int state() const { return m_state; }
    void state(int s);
    // IEEE 1800-2023 9.7: killing a completed process still terminates its live
    // descendants, but leaves the process state unchanged
    void disable() {
        if (completed()) {
            disableFork();
            return;
        }
        state(KILLED);
        disableFork();
        m_forkSyncOnKillp = nullptr;
    }
    void disableFork() {
        // childp->disable() may resume coroutines and mutate m_children
        const std::set<VlProcess*> children = m_children;
        for (VlProcess* childp : children) childp->disable();
    }
    void forkSyncOnKill(std::shared_ptr<VlForkSyncState> forkSyncp);
    void forkSyncOnKillClear(VlForkSyncState* forkSyncp);
    bool completed() const { return state() == FINISHED || state() == KILLED; }
    bool completedFork() const {
        for (const VlProcess* const childp : m_children)
            if (!childp->completed()) return false;
        return true;
    }
    // Implements std::process::self(): set 'selfRef' to the std::process object of 'processp',
    // creating it if needed.
    template <typename T_Class, typename T_Syms>
    static void self(VlClassRef<T_Class>& selfRef, const VlProcessRef& processp, T_Syms* symsp) {
        // std::process with 0 references may be waiting in VlDeleter, so don't assign it to avoid
        // use-after-free. This can happen if self() gets called after the current std::process
        // loses all references to it and gets queued for deletion.
        T_Class* const selfp = dynamic_cast<T_Class*>(processp->m_selfp);
        if (selfp && selfp->refCount() != 0) {
            selfRef = VlClassRef<T_Class>{selfp};
            return;
        }
        // As VL_NEW, but process::new() takes the process first
        selfRef = VlClassRef<T_Class>{symsp->__Vm_deleter, processp, symsp};
        processp->m_selfp = &*selfRef;
    }
    bool isKilled() const { return state() == KILLED; }

    // Random state (IEEE 1800-2023 9.7, 18.14)
    void srandom(uint64_t seed) VL_MT_UNSAFE { m_rng.srandom(seed); }
    std::string randstate() const VL_MT_UNSAFE;
    void randstate(const std::string& state) VL_MT_UNSAFE;

    // Current process tracking for hierarchical object seeding
    static VlProcess* currentp() VL_MT_UNSAFE { return t_currentp; }
    static void currentp(VlProcess* processp) VL_MT_UNSAFE { t_currentp = processp; }
    // Return process RNG if in a process, else thread RNG
    static VlRNG& currentRng() VL_MT_SAFE;
};

inline std::string VL_TO_STRING(const VlProcessRef&) { return std::string("process"); }

// Use process RNG if in a process, else thread RNG (IEEE 1800-2023 18.14)
inline uint64_t vl_rand64() VL_MT_SAFE { return VlRNG::vl_current_rng_rand64(); }

//===================================================================
// SystemVerilog event type

class VlEventBase VL_NOT_FINAL {
public:
    virtual ~VlEventBase() = default;

    virtual void fire(uint64_t seqnum) = 0;
    virtual bool firedSince(uint64_t seqnum) const = 0;
    virtual bool isTriggered() const = 0;
    virtual void clearTriggered() = 0;
};

class VlEvent final : public VlEventBase {
    // MEMBERS
    bool m_triggered = false;  // Triggered state of event persisting until next time step
    uint64_t m_lastFired = 0;  // Sequence number of the last fire

public:
    // CONSTRUCTOR
    VlEvent() = default;
    ~VlEvent() override = default;

    friend std::string VL_TO_STRING(const VlEvent& e);
    friend class VlAssignableEvent;
    // METHODS
    // Fire with the model's next sequence number
    void fire(uint64_t seqnum) override {
        m_triggered = true;
        m_lastFired = seqnum;
    }
    // Whether fired after the given sequence number
    bool firedSince(uint64_t seqnum) const override { return m_lastFired > seqnum; }
    bool isTriggered() const override { return m_triggered; }
    void clearTriggered() override { m_triggered = false; }
};

class VlAssignableEvent final : public std::shared_ptr<VlEvent>, public VlEventBase {
public:
    // Constructor
    VlAssignableEvent()
        : std::shared_ptr<VlEvent>(new VlEvent) {}
    ~VlAssignableEvent() override = default;

    // METHODS
    void fire(uint64_t seqnum) override {
        (*this)->m_triggered = true;
        (*this)->m_lastFired = seqnum;
    }
    bool firedSince(uint64_t seqnum) const override { return (*this)->m_lastFired > seqnum; }
    bool isTriggered() const override { return (*this)->m_triggered; }
    void clearTriggered() override { (*this)->m_triggered = false; }
};

// Type trait: whether T is an event, or an unpacked array of events
template <typename T_Element>
struct VlIsEvent final : std::is_base_of<VlEventBase, T_Element> {};
template <typename T_Element, std::size_t N_Depth>
struct VlIsEvent<VlUnpacked<T_Element, N_Depth>> final
    : std::integral_constant<bool, VlIsEvent<T_Element>::value> {};

inline std::string VL_TO_STRING(const VlEventBase& e);

inline std::string VL_TO_STRING(const VlEvent& e) {
    return "triggered="s + (e.isTriggered() ? "true" : "false");
}

inline std::string VL_TO_STRING(const VlAssignableEvent& e) {
    return "&{ " + VL_TO_STRING(*e) + " }";
}

inline std::string VL_TO_STRING(const VlEventBase& e) {
    if (const VlAssignableEvent& assignable = dynamic_cast<const VlAssignableEvent&>(e)) {
        return VL_TO_STRING(assignable);
    }
    return "triggered="s + (e.isTriggered() ? "true" : "false");
}

// RNG for shuffle()
class VlURNG final {
public:
    using result_type = size_t;
    static constexpr size_t min() { return 0; }
    static constexpr size_t max() { return 1ULL << 31; }
    size_t operator()() { return VL_MASK_I(31) & vl_rand64(); }
};

template <typename T_Value, uint64_t N_NumValues>
class VlRandC final {
    T_Value m_remaining = 0;  // Number of values to pull before re-randomize
    T_Value m_lfsr = 1;  // LFSR state

public:
    // CONSTRUCTORS
    VlRandC() {
        static_assert(N_NumValues >= 1, "");
        static_assert(sizeof(T_Value) == 8 || (N_NumValues < (1ULL << (8 * sizeof(T_Value)))), "");
    }
    // METHODS
    T_Value randomize(VlRNG& rngr) {
        if (VL_UNLIKELY(!m_remaining)) reseed(rngr);
        // Polynomials are first listed at https://users.ece.cmu.edu/~koopman/lfsr/
        static constexpr uint64_t s_polynomials[] = {
            0x0ULL,  // 0 never used (constant, no randomization)
            0x0ULL,  // 1
            0x3ULL,        0x5ULL,       0x9ULL,        0x12ULL,       0x21ULL,
            0x41ULL,       0x8eULL,      0x108ULL,      0x204ULL,      0x402ULL,
            0x829ULL,      0x100dULL,    0x2015ULL,     0x4001ULL,
            0x8016ULL,  // 16
            0x10004ULL,    0x20040ULL,   0x40013ULL,    0x80004ULL,    0x100002ULL,
            0x200001ULL,   0x400010ULL,  0x80000dULL,   0x1000004ULL,  0x2000023ULL,
            0x4000013ULL,  0x8000004ULL, 0x10000002ULL, 0x20000029ULL, 0x40000004ULL,
            0x80000057ULL,  // 32
            0x100000029ULL  // 33
        };
        constexpr uint32_t clogWidth = VL_CLOG2_CE_Q(N_NumValues) + 1;
        constexpr uint32_t lfsrWidth = (clogWidth < 2) ? 2 : clogWidth;
        constexpr T_Value polynomial = static_cast<T_Value>(s_polynomials[lfsrWidth]);
        // printf("  numV=%ld w=%d poly=%x\n", N_NumValues, lfsrWidth, polynomial);
        //  Loop until get reasonable value. Because we picked a LFSR of at most one
        //  extra bit in width, this will only require at most on average 1.5 loops
        do {
            m_lfsr = (m_lfsr & 1ULL) ? ((m_lfsr >> 1ULL) ^ polynomial) : (m_lfsr >> 1ULL);
        } while (m_lfsr > N_NumValues);  // Note if == then output value 0
        --m_remaining;
        T_Value result = (m_lfsr == N_NumValues) ? 0 : m_lfsr;
        // printf("    result=%x  (numv=%ld, rem=%d)\n", result, N_NumValues, m_remaining);
        return result;
    }
    void reseed(VlRNG& rngr) {
        constexpr uint32_t lfsrWidth = VL_CLOG2_CE_Q(N_NumValues) + 1;
        m_remaining = N_NumValues;
        do {
            m_lfsr = rngr.rand64() & VL_MASK_Q(lfsrWidth);
            // printf("    lfsr.reseed=%x\n", m_lfsr);
        } while (!m_lfsr);  // 0 not a legal seed
    }
};

// These require the class object to have the thread safety lock
inline IData VL_RANDOM_RNG_I(VlRNG& rngr) VL_MT_UNSAFE { return rngr.rand64(); }
inline QData VL_RANDOM_RNG_Q(VlRNG& rngr) VL_MT_UNSAFE { return rngr.rand64(); }
extern double VL_RANDOM_RNG_D(VlRNG& rngr) VL_MT_UNSAFE;
extern WXDataOutP<> VL_RANDOM_RNG_W(VlRNG& rngr, int obits, WXDataOutP<> outwp) VL_MT_UNSAFE;

//===================================================================
// Readmem/Writemem operation classes

class VlReadMem final {
    const bool m_hex;  // Hex format
    const int m_bits;  // Bit width of values
    const std::string& m_filename;  // Filename
    const QData m_start;  // Start address (as specified by user)
    const QData m_end;  // End address (as specified by user), or ~0 when not specified
    const bool m_descending;  // Start address is above end, so addresses decrement
    FILE* m_fp = nullptr;  // File handle for filename
    QData m_addr = 0;  // Next address to read
    int m_linenum = 0;  // Line number last read from file
    bool m_anyAddr = false;  // Had address directive in the file
    bool checkRange(QData addr) const;

public:
    VlReadMem(bool hex, int bits, const std::string& filename, QData start, QData end);
    ~VlReadMem();
    bool isOpen() const { return m_fp != nullptr; }
    int linenum() const { return m_linenum; }
    bool get(QData& addrr, std::string& valuer);
    void setData(void* valuep, const std::string& rhs);
};

class VlWriteMem final {
    const bool m_hex;  // Hex format
    const int m_bits;  // Bit width of values
    const bool m_descending;  // Start address is above end, so addresses decrement
    FILE* m_fp = nullptr;  // File handle for filename
    QData m_addr = 0;  // Next address to write
public:
    VlWriteMem(bool hex, int bits, const std::string& filename, QData start, QData end);
    ~VlWriteMem();
    bool isOpen() const { return m_fp != nullptr; }
    void print(QData addr, bool addrstamp, const void* valuep);
};

template <typename T_Class>
class VlClassRef;

// Type-erased backing storage for VlDeque
class VlDequeImpl final {
public:
    using size_type = std::size_t;
    using difference_type = std::ptrdiff_t;
    struct Ops final {
        void (*construct)(void*);
        void (*copyConstruct)(void*, const void*);
        void (*moveConstruct)(void*, void*);
        void (*copyAssign)(void*, const void*);
        void (*moveAssign)(void*, void*);
        void (*destroy)(void*);
    };

private:
    struct VlBlock final {
        const size_type m_elementSize;  // Element size in bytes
        const size_type m_capacity;  // Elements per block
        unsigned char* const m_storagep;  // Aligned elements storage

        static VlBlock* construct(size_type elementSize, size_type elementAlignment,
                                  size_type capacity);
        static void destroy(VlBlock* blockp);

    private:
        VlBlock(size_type elementSize, size_type capacity, unsigned char* storagep);
        VlBlock(const VlBlock&) = delete;
        ~VlBlock() = default;
    };

public:
    class iterator final {
        friend class VlDequeImpl;
        VlBlock* const* m_blockpp = nullptr;  // Current block
        unsigned char* m_currentp = nullptr;  // Current element address
        iterator(VlBlock* const* blockpp, unsigned char* currentp)
            : m_blockpp{blockpp}
            , m_currentp{currentp} {}

    public:
        iterator() = default;
        void* datap() const VL_PURE { return m_currentp; }
        iterator& operator++();
        iterator& operator--();
        iterator& operator+=(difference_type offset);
        difference_type operator-(const iterator& rhs) const;
        bool operator==(const iterator& rhs) const {
            return m_blockpp == rhs.m_blockpp && m_currentp == rhs.m_currentp;
        }
    };

private:
    static constexpr size_type INITIAL_MAP_CAPACITY = 8;
    static constexpr size_type BLOCK_BYTES = 512;
    size_type m_elementSize;  // Element size in bytes
    size_type m_elementAlignment;  // Element alignment in bytes
    size_type m_blockSizeLog2;  // Log2 of the number of elements per block
    const Ops* m_opsp;  // Element operations
    VlBlock** m_blocksp = nullptr;  // Array of blocks
    size_type m_mapCapacity = 0;  // Size of m_blocksp
    size_type m_allocatedBlocks = 0;  // Allocated blocks
    size_type m_firstBlock = 0;  // First allocated and used block
    size_type m_frontOffset = 0;  // Offset of the first used slot in its block
    size_type m_size = 0;  // Used slots

    size_type blockSize() const { return size_type{1} << m_blockSizeLog2; }
    size_type blockIndex(size_type slot) const { return m_firstBlock + (slot >> m_blockSizeLog2); }
    unsigned char* slotp(size_type index) const;
    void reserveMap(bool atFront, size_type blocks = 1);
    void ensureBackSlot(size_type slots = 1);
    void ensureFrontSlot();
    void swap(VlDequeImpl& rhs) noexcept;

public:
    VlDequeImpl(size_type elementSize, size_type elementAlignment, const Ops& ops);
    VlDequeImpl(const VlDequeImpl& rhs);
    VlDequeImpl(VlDequeImpl&& rhs) noexcept;
    ~VlDequeImpl();
    template <typename T_Value, typename T_Iterator>
    void assign(T_Iterator begin_it, T_Iterator end_it) {
        const size_type new_size = std::distance(begin_it, end_it);
        clear(new_size);
        ensureBackSlot(new_size);
        for (; begin_it != end_it; ++begin_it) {
            new (slotp(m_size)) T_Value(*begin_it);
            ++m_size;
        }
    }
    VlDequeImpl& operator=(const VlDequeImpl& rhs);
    VlDequeImpl& operator=(VlDequeImpl&& rhs) noexcept;
    size_type size() const { return m_size; }
    bool empty() const { return !m_size; }
    void clear(size_type keep_slots = 1);
    void* at(size_type index) { return slotp(index); }
    const void* at(size_type index) const { return slotp(index); }
    void push_front(const void* valuep);
    void push_front_move(void* valuep);
    void push_back(const void* valuep);
    void push_back_move(void* valuep);
    void pop_front();
    void pop_back();
    void resize(size_type size);
    void resize(size_type size, const void* valuep);
    iterator insert(iterator position, const void* valuep);
    iterator erase(iterator position);
    iterator begin() const;
    iterator end() const;
};

template <typename T_Value>
class VlDeque final {
    VlDequeImpl m_deque;  // Type-erased backing storage
    static const VlDequeImpl::Ops& ops() {
        static const VlDequeImpl::Ops s_ops{
            [](void* p) { new (p) T_Value{}; },
            [](void* p, const void* valuep) {
                new (p) T_Value{*static_cast<const T_Value*>(valuep)};
            },
            [](void* p, void* valuep) {
                new (p) T_Value{std::move(*static_cast<T_Value*>(valuep))};
            },
            [](void* p, const void* valuep) {
                *static_cast<T_Value*>(p) = *static_cast<const T_Value*>(valuep);
            },
            [](void* p, void* valuep) {
                *static_cast<T_Value*>(p) = std::move(*static_cast<T_Value*>(valuep));
            },
            [](void* p) { static_cast<T_Value*>(p)->~T_Value(); }};
        return s_ops;
    }

public:
    using value_type = T_Value;
    using size_type = std::size_t;
    using difference_type = std::ptrdiff_t;
    template <bool N_Const>
    class Iterator final {
        friend class VlDeque;
        template <bool>
        friend class Iterator;
        VlDequeImpl::iterator m_iterator;  // Type-erased iterator
        explicit Iterator(VlDequeImpl::iterator iterator)
            : m_iterator{iterator} {}

    public:
        using iterator_category = std::random_access_iterator_tag;
        using value_type = T_Value;
        using difference_type = std::ptrdiff_t;
        using pointer = typename std::conditional<N_Const, const T_Value*, T_Value*>::type;
        using reference = typename std::conditional<N_Const, const T_Value&, T_Value&>::type;
        Iterator() = default;
        template <bool M_Const, typename std::enable_if<N_Const && !M_Const, int>::type = 0>
        Iterator(const Iterator<M_Const>& rhs)
            : m_iterator{rhs.m_iterator} {}
        reference operator*() const VL_PURE { return *static_cast<pointer>(m_iterator.datap()); }
        pointer operator->() const { return static_cast<pointer>(m_iterator.datap()); }
        reference operator[](difference_type offset) const { return *(*this + offset); }
        Iterator& operator++() {
            ++m_iterator;
            return *this;
        }
        Iterator& operator--() {
            --m_iterator;
            return *this;
        }
        Iterator operator++(int) {
            Iterator old = *this;
            ++*this;
            return old;
        }
        Iterator operator--(int) {
            Iterator old = *this;
            --*this;
            return old;
        }
        Iterator& operator+=(difference_type offset) {
            m_iterator += offset;
            return *this;
        }
        Iterator& operator-=(difference_type offset) { return *this += -offset; }
        Iterator operator+(difference_type offset) const {
            Iterator out = *this;
            return out += offset;
        }
        Iterator operator-(difference_type offset) const {
            Iterator out = *this;
            return out -= offset;
        }
        friend Iterator operator+(difference_type offset, Iterator rhs) { return rhs += offset; }
        template <bool M_Const>
        difference_type operator-(const Iterator<M_Const>& rhs) const {
            return m_iterator - rhs.m_iterator;
        }
        template <bool M_Const>
        bool operator==(const Iterator<M_Const>& rhs) const {
            return m_iterator == rhs.m_iterator;
        }
        template <bool M_Const>
        bool operator!=(const Iterator<M_Const>& rhs) const {
            return !(*this == rhs);
        }
        template <bool M_Const>
        bool operator<(const Iterator<M_Const>& rhs) const {
            return (*this - rhs) < 0;
        }
        template <bool M_Const>
        bool operator<=(const Iterator<M_Const>& rhs) const {
            return (*this - rhs) <= 0;
        }
        template <bool M_Const>
        bool operator>(const Iterator<M_Const>& rhs) const {
            return (*this - rhs) > 0;
        }
        template <bool M_Const>
        bool operator>=(const Iterator<M_Const>& rhs) const {
            return (*this - rhs) >= 0;
        }
    };
    using iterator = Iterator<false>;
    using const_iterator = Iterator<true>;

    VlDeque()
        : m_deque{sizeof(T_Value), alignof(T_Value), ops()} {}
    template <typename T_Iterator>
    VlDeque(T_Iterator begin_it, T_Iterator end_it)
        : VlDeque{} {
        assign(begin_it, end_it);
    }
    template <typename T_Iterator>
    void assign(T_Iterator begin_it, T_Iterator end_it) {
        m_deque.assign<T_Value>(begin_it, end_it);
    }
    size_type size() const { return m_deque.size(); }
    bool empty() const { return m_deque.empty(); }
    void clear() { m_deque.clear(); }
    T_Value& operator[](size_type index) { return *static_cast<T_Value*>(m_deque.at(index)); }
    const T_Value& operator[](size_type index) const {
        return *static_cast<const T_Value*>(m_deque.at(index));
    }
    T_Value& front() { return (*this)[0]; }
    const T_Value& front() const { return (*this)[0]; }
    T_Value& back() { return (*this)[size() - 1]; }
    const T_Value& back() const { return (*this)[size() - 1]; }
    void push_front(const T_Value& value) { m_deque.push_front(std::addressof(value)); }
    void push_front(T_Value&& value) { m_deque.push_front_move(std::addressof(value)); }
    void push_back(const T_Value& value) { m_deque.push_back(std::addressof(value)); }
    void push_back(T_Value&& value) { m_deque.push_back_move(std::addressof(value)); }
    void pop_front() { m_deque.pop_front(); }
    void pop_back() { m_deque.pop_back(); }
    void resize(size_type size) { m_deque.resize(size); }
    void resize(size_type size, const T_Value& value) {
        m_deque.resize(size, std::addressof(value));
    }
    iterator insert(iterator position, const T_Value& value) {
        if (position != begin() && position != end()) {
            const T_Value copy{value};
            return iterator{m_deque.insert(position.m_iterator, std::addressof(copy))};
        }
        return iterator{m_deque.insert(position.m_iterator, std::addressof(value))};
    }
    iterator erase(iterator position) { return iterator{m_deque.erase(position.m_iterator)}; }
    iterator begin() { return iterator{m_deque.begin()}; }
    iterator end() { return iterator{m_deque.end()}; }
    const_iterator begin() const { return const_iterator{m_deque.begin()}; }
    const_iterator end() const { return const_iterator{m_deque.end()}; }
    const_iterator cbegin() const { return begin(); }
    const_iterator cend() const { return end(); }
    bool operator==(const VlDeque& rhs) const {
        return size() == rhs.size() && std::equal(begin(), end(), rhs.begin());
    }
    bool operator!=(const VlDeque& rhs) const { return !(*this == rhs); }
};

//===================================================================
// Verilog queue and dynamic array container
// There are no multithreaded locks on this; the base variable must
// be protected by other means
//
// Bound here is the maximum size() allowed, e.g. 1 + SystemVerilog bound
// For dynamic arrays it is always zero
template <typename T_Value, size_t N_MaxSize = 0>
class VlQueue;

template <typename T_Value>
class VlQueue<T_Value, 0> VL_NOT_FINAL {
public:
    using Deque = VlDeque<T_Value>;
    using const_iterator = typename Deque::const_iterator;
    template <typename T_Func>
    using WithFuncReturnType = decltype(std::declval<T_Func>()(0, std::declval<T_Value>()));

protected:
    // MEMBERS
    Deque m_deque;  // State of the assoc array
    T_Value m_defaultValue{};  // Default value

    // METHODS
    // Discard elements beyond the bound, with the warning IEEE 1800-2023 7.10.5 requires
    VL_ATTR_NOINLINE void applyBound(size_t maxSize) {
        if (VL_UNLIKELY(maxSize && maxSize < m_deque.size())) {
            Verilated::queueBoundError(maxSize, m_deque.size());
            m_deque.resize(maxSize);
        }
    }
    VL_ATTR_NOINLINE void sliceInto(VlQueue& out, int32_t lsb, int32_t msb, size_t maxSize) const {
        if (VL_UNLIKELY(lsb < 0)) lsb = 0;
        if (VL_UNLIKELY(msb >= static_cast<int32_t>(m_deque.size()))) msb = m_deque.size() - 1;
        for (int32_t i = lsb; i <= msb; ++i) out.push_back(m_deque[i], maxSize);
    }
    // Helpers for the variadic constructor, which applies the bound once all are appended
    void append(const T_Value& value) { m_deque.push_back(value); }
    template <size_t N_RhsMaxSize>
    void append(const VlQueue<T_Value, N_RhsMaxSize>& rhs) {
        for (const T_Value& value : rhs) m_deque.push_back(value);
    }
    template <std::size_t N_Depth>
    void append(const VlUnpacked<T_Value, N_Depth>& rhs) {
        for (std::size_t i = 0; i < N_Depth; ++i) m_deque.push_back(rhs[i]);
    }
    template <typename T_Subclass, size_t N_RhsMaxSize,
              typename = typename std::enable_if<
                  std::is_convertible<VlClassRef<T_Subclass>, T_Value>::value>::type>
    void append(const VlQueue<VlClassRef<T_Subclass>, N_RhsMaxSize>& rhs) {
        for (const VlClassRef<T_Subclass>& value : rhs) m_deque.push_back(value);
    }
    template <typename T_Subclass, std::size_t N_Depth,
              typename = typename std::enable_if<
                  std::is_convertible<VlClassRef<T_Subclass>, T_Value>::value>::type>
    void append(const VlUnpacked<VlClassRef<T_Subclass>, N_Depth>& rhs) {
        for (std::size_t i = 0; i < N_Depth; ++i) m_deque.push_back(rhs[i]);
    }
    // An element given as another kind of array, e.g. a fixed-size array in a queue of queues
    template <typename T_Arg,
              typename
              = typename std::enable_if<!std::is_convertible<T_Arg, T_Value>::value>::type>
    void append(const T_Arg& value) {
        m_deque.push_back(T_Value{value});
    }
    void appendAll() {}
    template <typename T_Arg, typename... T_Args>
    void appendAll(const T_Arg& arg, const T_Args&... args) {
        append(arg);
        appendAll(args...);
    }

public:
    // CONSTRUCTORS
    VL_ATTR_NOINLINE VlQueue() = default;
    VL_ATTR_NOINLINE ~VlQueue() = default;
    VL_ATTR_NOINLINE VlQueue(const VlQueue&) = default;
    VL_ATTR_NOINLINE VlQueue(VlQueue&&) = default;
    VL_ATTR_NOINLINE VlQueue& operator=(const VlQueue&) = default;
    VL_ATTR_NOINLINE VlQueue& operator=(VlQueue&&) = default;

    // Template constuctors that construct from containers holding sub-classes
    template <typename T_Subclass>
    VL_ATTR_NOINLINE VlQueue(const VlQueue<VlClassRef<T_Subclass>, 0>&);
    template <typename T_Subclass>
    VL_ATTR_NOINLINE VlQueue(VlQueue<VlClassRef<T_Subclass>, 0>&&);

    // Verilog: '{a, b} or {a, q}
    template <typename... T_Args>
    explicit VlQueue(const T_Args&... args) {
        appendAll(args...);
    }
    // Verilog: '{index: value, default: value}, sized by new[size], else by the largest index
    explicit VlQueue(size_t size, const T_Value& defaultValue,
                     std::initializer_list<std::pair<QData, T_Value>> items) {
        m_deque.resize(size, defaultValue);
        for (const auto& item : items) {
            if (item.first < size) m_deque[item.first] = item.second;
        }
    }
    // Verilog: '{index: value}, sized by new[size], else by the largest index
    explicit VlQueue(size_t size, std::initializer_list<std::pair<QData, T_Value>> items) {
        resize(size);
        for (const auto& item : items) {
            if (item.first < size) m_deque[item.first] = item.second;
        }
    }

    template <typename T_Rhs, size_t N_RhsMaxSize>
    bool operator==(const VlQueue<T_Rhs, N_RhsMaxSize>& rhs) const {
        return std::equal(begin(), end(), rhs.begin(), rhs.end());
    }
    template <typename T_Rhs, size_t N_RhsMaxSize>
    bool operator!=(const VlQueue<T_Rhs, N_RhsMaxSize>& rhs) const {
        return !(*this == rhs);
    }
    bool operator<(const VlQueue& rhs) const {
        for (int index = 0; index < m_deque.size(); ++index) {
            if (m_deque[index] < rhs.m_deque[index]) return true;
        }
        return false;
    }

    // METHODS
    T_Value& atDefault() { return m_defaultValue; }
    const T_Value& atDefault() const { return m_defaultValue; }

    // Size. Verilog: function int size(), or int num()
    int size() const { return m_deque.size(); }
    bool empty() const { return m_deque.empty(); }
    // Clear array. Verilog: function void delete([input index])
    VL_ATTR_NOINLINE void clear() { m_deque.clear(); }

    VL_ATTR_NOINLINE void erase(int32_t index) {
        if (VL_LIKELY(index >= 0 && index < m_deque.size()))
            m_deque.erase(m_deque.begin() + index);
    }

    // Dynamic array new[] becomes a renew()
    VL_ATTR_NOINLINE void renew(size_t size) {
        clear();
        resize(size);
    }

    // Dynamic array new[]() becomes a renew_copy()
    VL_ATTR_NOINLINE void renew_copy(size_t size, const VlQueue& rhs) {
        if (size == 0) {
            clear();
        } else {
            *this = rhs;
            resize(size);
        }
    }
    // Unpacked array new[]() becomes a renew_copy()
    template <typename T_UnpackedValue, std::size_t N_UnpackedDepth>
    VL_ATTR_NOINLINE void renew_copy(size_t size,
                                     const VlUnpacked<T_UnpackedValue, N_UnpackedDepth>& rhs);

    VL_ATTR_NOINLINE void resize(size_t size) {
        if (VlIsEvent<T_Value>::value) {
            m_deque.resize(size);
        } else {
            m_deque.resize(size, atDefault());
        }
    }
    // Assign the elements of a range, as DPI does from a C layout copy
    template <typename T_Iterator>
    void assign(const T_Iterator& first, const T_Iterator& last) {
        m_deque.assign(first, last);
    }

    // function void q.push_front(value)
    VL_ATTR_NOINLINE void push_front(const T_Value& value, size_t maxSize = 0) {
        m_deque.push_front(value);
        applyBound(maxSize);
    }
    // function void q.push_back(value)
    VL_ATTR_NOINLINE void push_back(const T_Value& value, size_t maxSize = 0) {
        m_deque.push_back(value);
        applyBound(maxSize);
    }

    // function value_t q.pop_front();
    VL_ATTR_NOINLINE T_Value pop_front() {
        if (m_deque.empty()) return m_defaultValue;
        T_Value v = std::move(m_deque.front());
        m_deque.pop_front();
        return v;
    }
    // function value_t q.pop_back();
    VL_ATTR_NOINLINE T_Value pop_back() {
        if (m_deque.empty()) return m_defaultValue;
        T_Value v = std::move(m_deque.back());
        m_deque.pop_back();
        return v;
    }

    // Setting. Verilog: assoc[index] = v (should only be used by dynamic arrays)
    VL_ATTR_NOINLINE T_Value& atWrite(int32_t index) {
        // cppcheck-suppress variableScope
        static thread_local T_Value t_throwAway;
        // Needs to work for dynamic arrays, so does not use N_MaxSize
        if (VL_UNLIKELY(index < 0 || index >= m_deque.size())) {
            t_throwAway = atDefault();
            return t_throwAway;
        }
        return m_deque[index];
    }
    // Setting. Verilog: assoc[index] = v (should only be used by queues)
    VL_ATTR_NOINLINE T_Value& atWriteAppend(int32_t index, size_t maxSize = 0) {
        // cppcheck-suppress variableScope
        static thread_local T_Value t_throwAway;
        if (index == m_deque.size()) {
            resize(m_deque.size() + 1);
            applyBound(maxSize);
        }
        if (VL_UNLIKELY(index < 0 || index >= m_deque.size())) {
            t_throwAway = atDefault();
            return t_throwAway;
        }
        return m_deque[index];
    }
    // Accessing. Verilog: v = assoc[index]
    const T_Value& at(int32_t index) const {
        // Needs to work for dynamic arrays, so does not use N_MaxSize
        if (VL_UNLIKELY(index < 0 || index >= m_deque.size())) return atDefault();
        return m_deque[index];
    }
    // Access with an index counted from end (e.g. q[$])
    T_Value& atWriteAppendBack(int32_t index, size_t maxSize = 0) {
        return atWriteAppend(m_deque.size() - 1 - index, maxSize);
    }
    const T_Value& atBack(int32_t index) const { return at(m_deque.size() - 1 - index); }

    // function void q.insert(index, value);
    VL_ATTR_NOINLINE void insert(int32_t index, const T_Value& value, size_t maxSize = 0) {
        if (VL_UNLIKELY(index < 0 || index > m_deque.size())) return;
        m_deque.insert(m_deque.begin() + index, value);
        applyBound(maxSize);
    }

    // inside (set membership operator)
    bool inside(const T_Value& value) const {
        return std::find(m_deque.cbegin(), m_deque.cend(), value) != m_deque.cend();
    }

    // Index of $, signed so $-relative indices do not wrap
    int32_t lastIndex() const { return static_cast<int32_t>(m_deque.size()) - 1; }
    // Return slice q[lsb:msb]
    VL_ATTR_NOINLINE VlQueue slice(int32_t lsb, int32_t msb, size_t maxSize = 0) const {
        VlQueue out;
        sliceInto(out, lsb, msb, maxSize);
        return out;
    }
    VlQueue sliceFrontBack(int32_t lsb, int32_t msb, size_t maxSize = 0) const {
        return slice(lsb, lastIndex() - msb, maxSize);
    }
    VlQueue sliceBackBack(int32_t lsb, int32_t msb, size_t maxSize = 0) const {
        return slice(lastIndex() - lsb, lastIndex() - msb, maxSize);
    }
    // Assign src elements to q[lsb:msb]
    VL_ATTR_NOINLINE void sliceAssign(int32_t lsb, int32_t msb, const VlQueue& src) {
        const int32_t sz = static_cast<int32_t>(m_deque.size());
        const int32_t srcSz = static_cast<int32_t>(src.m_deque.size());
        if (VL_UNLIKELY(sz <= 0 || srcSz <= 0)) return;
        if (VL_UNLIKELY(lsb < 0)) lsb = 0;
        if (VL_UNLIKELY(msb >= sz)) msb = sz - 1;
        const int32_t count = std::min(msb - lsb + 1, srcSz);
        if (VL_UNLIKELY(count <= 0)) return;
        std::copy_n(src.begin(), count, begin() + lsb);
    }
    void sliceAssignFrontBack(int32_t lsb, int32_t msb, const VlQueue& src) {
        sliceAssign(lsb, lastIndex() - msb, src);
    }
    void sliceAssignBackBack(int32_t lsb, int32_t msb, const VlQueue& src) {
        sliceAssign(lastIndex() - lsb, lastIndex() - msb, src);
    }

    // For save/restore and range iteration
    typename Deque::iterator begin() { return m_deque.begin(); }
    const_iterator begin() const { return m_deque.begin(); }
    typename Deque::iterator end() { return m_deque.end(); }
    const_iterator end() const { return m_deque.end(); }

    // Methods
    VL_ATTR_NOINLINE void sort() { std::sort(m_deque.begin(), m_deque.end()); }

    template <typename T_Func>
    void sort(T_Func with_func) {
        // with_func returns arbitrary type to use for the sort comparison
        std::sort(m_deque.begin(), m_deque.end(), [=](const T_Value& a, const T_Value& b) {
            // index number is meaningless with sort, as it changes
            return with_func(0, a) < with_func(0, b);
        });
    }

    VL_ATTR_NOINLINE void rsort() {
        std::sort(m_deque.begin(), m_deque.end(),
                  [](const T_Value& a, const T_Value& b) { return b < a; });
    }

    template <typename T_Func>
    void rsort(T_Func with_func) {
        // with_func returns arbitrary type to use for the sort comparison
        std::sort(m_deque.begin(), m_deque.end(), [=](const T_Value& a, const T_Value& b) {
            // index number is meaningless with sort, as it changes
            return with_func(0, b) < with_func(0, a);
        });
    }

    VL_ATTR_NOINLINE void reverse() { std::reverse(m_deque.begin(), m_deque.end()); }
    VL_ATTR_NOINLINE void shuffle() { std::shuffle(m_deque.begin(), m_deque.end(), VlURNG{}); }
    VL_ATTR_NOINLINE VlQueue<T_Value, 0> unique() const {
        VlQueue out;
        std::set<T_Value> saw;
        for (const auto& i : m_deque) {
            const auto it = saw.find(i);
            if (it == saw.end()) {
                saw.insert(it, i);
                out.push_back(i);
            }
        }
        return out;
    }
    template <typename T_Func>
    VlQueue unique(T_Func with_func) const {
        VlQueue out;
        std::set<decltype(with_func(0, m_deque[0]))> saw;
        for (const auto& i : m_deque) {
            const auto i_mapped = with_func(0, i);
            const auto it = saw.find(i_mapped);
            if (it == saw.end()) {
                saw.insert(it, i_mapped);
                out.push_back(i);
            }
        }
        return out;
    }
    VL_ATTR_NOINLINE VlQueue<IData, 0> unique_index() const {
        VlQueue<IData, 0> out;
        IData index = 0;
        std::set<T_Value> saw;
        for (const auto& i : m_deque) {
            const auto it = saw.find(i);
            if (it == saw.end()) {
                saw.insert(it, i);
                out.push_back(index);
            }
            ++index;
        }
        return out;
    }

    template <typename T_Func>
    VlQueue<IData, 0> unique_index(T_Func with_func) const {
        VlQueue<IData, 0> out;
        IData index = 0;
        std::set<decltype(with_func(0, m_deque[0]))> saw;
        for (const auto& i : m_deque) {
            const auto i_mapped = with_func(index, i);
            auto it = saw.find(i_mapped);
            if (it == saw.end()) {
                saw.insert(it, i_mapped);
                out.push_back(index);
            }
            ++index;
        }
        return out;
    }
    template <typename T_Func>
    VlQueue find(T_Func with_func) const {
        VlQueue out;
        IData index = 0;
        for (const auto& i : m_deque) {
            if (with_func(index, i)) out.push_back(i);
            ++index;
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<IData, 0> find_index(T_Func with_func) const {
        VlQueue<IData, 0> out;
        IData index = 0;
        for (const auto& i : m_deque) {
            if (with_func(index, i)) out.push_back(index);
            ++index;
        }
        return out;
    }
    template <typename T_Func>
    VlQueue find_first(T_Func with_func) const {
        // Can't use std::find_if as need index number
        IData index = 0;
        for (const auto& i : m_deque) {
            if (with_func(index, i)) return VlQueue{i};
            ++index;
        }
        return VlQueue{};
    }
    template <typename T_Func>
    VlQueue<IData, 0> find_first_index(T_Func with_func) const {
        IData index = 0;
        for (const auto& i : m_deque) {
            if (with_func(index, i)) return VlQueue<IData, 0>{index};
            ++index;
        }
        return VlQueue<IData, 0>{};
    }
    template <typename T_Func>
    VlQueue find_last(T_Func with_func) const {
        for (IData index = m_deque.size(); index > 0;) {
            --index;
            const auto& item = m_deque[index];
            if (with_func(index, item)) return VlQueue{item};
        }
        return VlQueue{};
    }
    template <typename T_Func>
    VlQueue<IData, 0> find_last_index(T_Func with_func) const {
        for (IData index = m_deque.size(); index > 0;) {
            --index;
            const auto& item = m_deque[index];
            if (with_func(index, item)) return VlQueue<IData, 0>{index};
        }
        return VlQueue<IData, 0>{};
    }
    // Map method (IEEE 1800-2023 7.12.5)
    template <typename T_Func>
    VlQueue<WithFuncReturnType<T_Func>, 0> map(T_Func with_func) const {
        VlQueue<WithFuncReturnType<T_Func>, 0> out;
        IData index = 0;
        for (const auto& i : m_deque) {
            out.push_back(with_func(index, i));
            ++index;
        }
        return out;
    }

    // Reduction operators
    VL_ATTR_NOINLINE VlQueue<T_Value, 0> min() const {
        if (m_deque.empty()) return VlQueue{};
        const auto it = std::min_element(m_deque.cbegin(), m_deque.cend());
        return VlQueue{*it};
    }
    template <typename T_Func>
    VlQueue min(T_Func with_func) const {
        if (m_deque.empty()) return VlQueue{};
        const auto it = std::min_element(m_deque.cbegin(), m_deque.cend(),
                                         [&with_func](const T_Value& a, const T_Value& b) {
                                             return with_func(0, a) < with_func(0, b);
                                         });
        return VlQueue{*it};
    }

    VL_ATTR_NOINLINE VlQueue<T_Value, 0> max() const {
        if (m_deque.empty()) return VlQueue{};
        const auto it = std::max_element(m_deque.cbegin(), m_deque.cend());
        return VlQueue{*it};
    }
    template <typename T_Func>
    VlQueue max(T_Func with_func) const {
        if (m_deque.empty()) return VlQueue{};
        const auto it = std::max_element(m_deque.cbegin(), m_deque.cend(),
                                         [&with_func](const T_Value& a, const T_Value& b) {
                                             return with_func(0, a) < with_func(0, b);
                                         });
        return VlQueue{*it};
    }

    T_Value r_sum() const {
        T_Value out(0);  // Type must have assignment operator
        for (const auto& i : m_deque) out += i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_sum(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(0);
        IData index = 0;
        for (const auto& i : m_deque) out += with_func(index++, i);
        return out;
    }
    T_Value r_product() const {
        if (m_deque.empty()) return T_Value(0);  // The big three do it this way
        T_Value out = T_Value(1);
        for (const auto& i : m_deque) out *= i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_product(T_Func with_func) const {
        if (m_deque.empty()) return WithFuncReturnType<T_Func>(0);  // The big three do it this way
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(1);
        IData index = 0;
        for (const auto& i : m_deque) out *= with_func(index++, i);
        return out;
    }
    T_Value r_and() const {
        if (m_deque.empty()) return T_Value(0);  // The big three do it this way
        T_Value out = ~T_Value(0);
        for (const auto& i : m_deque) out &= i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_and(T_Func with_func) const {
        if (m_deque.empty()) return WithFuncReturnType<T_Func>(0);  // The big three do it this way
        IData index = 0;
        WithFuncReturnType<T_Func> out = ~WithFuncReturnType<T_Func>(0);
        for (const auto& i : m_deque) out &= with_func(index++, i);
        return out;
    }
    T_Value r_or() const {
        T_Value out = T_Value(0);
        for (const auto& i : m_deque) out |= i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_or(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(0);
        IData index = 0;
        for (const auto& i : m_deque) out |= with_func(index++, i);
        return out;
    }
    T_Value r_xor() const {
#ifdef VERILATOR_BIG3_NULLARY_ARITHMETICS_QUIRKS
        if (m_deque.empty()) return T_Value(0);
#endif
        T_Value out = T_Value(0);
        for (const auto& i : m_deque) out ^= i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_xor(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(0);
        IData index = 0;
        for (const auto& i : m_deque) out ^= with_func(index++, i);
        return out;
    }

    // Dumping. Verilog: str = $sformatf("%p", assoc)
    VL_ATTR_NOINLINE std::string to_string() const {
        if (m_deque.empty()) return "'{}";  // No trailing space
        std::string out = "'{";
        std::string comma;
        for (const auto& i : m_deque) {
            out += comma + VL_TO_STRING(i);
            comma = ", ";
        }
        return out + "}";
    }
};

template <typename T_Value, size_t N_MaxSize>
class VlQueue final : public VlQueue<T_Value, 0> {
private:
    using Base = VlQueue<T_Value, 0>;

public:
    // CONSTRUCTORS
    VL_ATTR_ALWINLINE VlQueue() = default;
    VL_ATTR_ALWINLINE ~VlQueue() = default;
    VL_ATTR_ALWINLINE VlQueue(const VlQueue&) = default;
    VL_ATTR_ALWINLINE VlQueue(VlQueue&&) = default;
    VL_ATTR_ALWINLINE VlQueue& operator=(const VlQueue&) = default;
    VL_ATTR_ALWINLINE VlQueue& operator=(VlQueue&&) = default;
    VL_ATTR_ALWINLINE VlQueue& operator=(const Base& rhs) {
        Base::operator=(rhs);
        this->applyBound(N_MaxSize);
        return *this;
    }

    template <typename T_Subclass, size_t N_RhsMaxSize>
    VL_ATTR_ALWINLINE VlQueue&
    operator=(const VlQueue<VlClassRef<T_Subclass>, N_RhsMaxSize>& rhs) {
        Base::operator=(rhs);
        this->applyBound(N_MaxSize);
        return *this;
    }

    // Template constructors that construct from containers holding sub-classes
    template <typename T_Subclass>
    VL_ATTR_ALWINLINE VlQueue(const VlQueue<VlClassRef<T_Subclass>, 0>& that)
        : Base{that} {
        this->applyBound(N_MaxSize);
    }
    template <typename T_Subclass>
    VL_ATTR_ALWINLINE VlQueue(VlQueue<VlClassRef<T_Subclass>, 0>&& that)
        : Base{std::move(that)} {
        this->applyBound(N_MaxSize);
    }

    // Verilog: '{a, b} or {a, q}
    template <typename... T_Args>
    explicit VlQueue(const T_Args&... args)
        : Base{args...} {
        this->applyBound(N_MaxSize);
    }
    // Verilog: '{index: value, default: value}, sized by new[size], else by the largest index
    explicit VlQueue(size_t size, const T_Value& defaultValue,
                     std::initializer_list<std::pair<QData, T_Value>> items)
        : Base{size, defaultValue, items} {
        this->applyBound(N_MaxSize);
    }
    // Verilog: '{index: value}, sized by new[size], else by the largest index
    explicit VlQueue(size_t size, std::initializer_list<std::pair<QData, T_Value>> items)
        : VlQueue{size, T_Value{}, items} {
        this->applyBound(N_MaxSize);
    }

    // METHODS
    template <typename T_Iterator>
    void assign(const T_Iterator& first, const T_Iterator& last) {
        Base::assign(first, last);
        this->applyBound(N_MaxSize);
    }
    VL_ATTR_ALWINLINE void push_front(const T_Value& value) { Base::push_front(value, N_MaxSize); }
    VL_ATTR_ALWINLINE void push_back(const T_Value& value) { Base::push_back(value, N_MaxSize); }
    VL_ATTR_ALWINLINE void insert(int32_t index, const T_Value& value) {
        Base::insert(index, value, N_MaxSize);
    }
    VL_ATTR_ALWINLINE T_Value& atWriteAppend(int32_t index) {
        return Base::atWriteAppend(index, N_MaxSize);
    }
    VL_ATTR_ALWINLINE T_Value& atWriteAppendBack(int32_t index) {
        return Base::atWriteAppendBack(index, N_MaxSize);
    }
    VL_ATTR_ALWINLINE VlQueue slice(int32_t lsb, int32_t msb) const {
        VlQueue out;
        this->sliceInto(out, lsb, msb, N_MaxSize);
        return out;
    }
    VL_ATTR_ALWINLINE VlQueue sliceFrontBack(int32_t lsb, int32_t msb) const {
        return slice(lsb, this->lastIndex() - msb);
    }
    VL_ATTR_ALWINLINE VlQueue sliceBackBack(int32_t lsb, int32_t msb) const {
        return slice(this->lastIndex() - lsb, this->lastIndex() - msb);
    }
};

template <typename T_Value, size_t N_MaxSize>
std::string VL_TO_STRING(const VlQueue<T_Value, N_MaxSize>& obj) {
    return obj.to_string();
}

template <typename T_Value, size_t N_MaxSize>
struct VlContainsCustomStruct<VlQueue<T_Value, N_MaxSize>> : VlContainsCustomStruct<T_Value> {};

//===================================================================
// Verilog associative array container
// There are no multithreaded locks on this; the base variable must
// be protected by other means
//
template <typename T_Key, typename T_Value>
class VlAssocArray final {
private:
    // TYPES
    using Map = std::map<T_Key, T_Value>;

public:
    using const_iterator = typename Map::const_iterator;
    template <typename T_Func>
    using WithFuncReturnType
        = decltype(std::declval<T_Func>()(std::declval<T_Key>(), std::declval<T_Value>()));

private:
    // MEMBERS
    Map m_map;  // State of the assoc array
    T_Value m_defaultValue;  // Default value
    bool m_hasExplicitDefault = false;  // m_defaultValue is given by the user, e.g. '{default: x}

public:
    // CONSTRUCTORS
    VlAssocArray()
        : m_map{}
        , m_defaultValue{} {}
    // Construct with the given entries
    explicit VlAssocArray(std::initializer_list<std::pair<const T_Key, T_Value>> init)
        : m_map{init}
        , m_defaultValue{} {}
    // Construct with the given default value and entries
    explicit VlAssocArray(const T_Value& defaultValue,
                          std::initializer_list<std::pair<const T_Key, T_Value>> init)
        : m_map{init}
        , m_defaultValue{defaultValue}
        , m_hasExplicitDefault{true} {}
    ~VlAssocArray() = default;
    VlAssocArray(const VlAssocArray&) = default;
    VlAssocArray(VlAssocArray&&) = default;
    VlAssocArray& operator=(const VlAssocArray&) = default;
    VlAssocArray& operator=(VlAssocArray&&) = default;
    bool operator==(const VlAssocArray& rhs) const { return m_map == rhs.m_map; }
    bool operator!=(const VlAssocArray& rhs) const { return m_map != rhs.m_map; }
    bool operator<(const VlAssocArray& rhs) const { return m_map < rhs.m_map; }
    // METHODS
    T_Value& atDefault() { return m_defaultValue; }
    const T_Value& atDefault() const { return m_defaultValue; }

    // Size of array. Verilog: function int size(), or int num()
    int size() const { return m_map.size(); }
    bool empty() const { return m_map.empty(); }
    // Clear array. Verilog: function void delete([input index])
    void clear() { m_map.clear(); }
    void erase(const T_Key& index) { m_map.erase(index); }
    // Return 0/1 if element exists. Verilog: function int exists(input index)
    int exists(const T_Key& index) const { return m_map.find(index) != m_map.end(); }
    // inside (set membership operator)
    bool inside(const T_Value& value) const {
        return std::any_of(m_map.cbegin(), m_map.cend(),
                           [&](const auto& pair) { return pair.second == value; });
    }
    // Return first element.  Verilog: function int first(ref index);
    int first(T_Key& indexr) const {
        const auto it = m_map.cbegin();
        if (it == m_map.end()) return 0;
        indexr = it->first;
        return 1;
    }
    // Return last element.  Verilog: function int last(ref index)
    int last(T_Key& indexr) const {
        const auto it = m_map.crbegin();
        if (it == m_map.crend()) return 0;
        indexr = it->first;
        return 1;
    }
    // Return next element. Verilog: function int next(ref index)
    int next(T_Key& indexr) const {
        auto it = m_map.find(indexr);
        if (VL_UNLIKELY(it == m_map.end())) return 0;
        ++it;
        if (VL_UNLIKELY(it == m_map.end())) return 0;
        indexr = it->first;
        return 1;
    }
    // Return prev element. Verilog: function int prev(ref index)
    int prev(T_Key& indexr) const {
        auto it = m_map.find(indexr);
        if (VL_UNLIKELY(it == m_map.end())) return 0;
        if (VL_UNLIKELY(it == m_map.begin())) return 0;
        --it;
        indexr = it->first;
        return 1;
    }
    // Setting. Verilog: assoc[index] = v
    T_Value& atWrite(const T_Key& index) {
        const auto it = m_map.find(index);
        if (it == m_map.end()) {
            // Copies of the implicit default would share its events; an explicit one is merged
            if (VlIsEvent<T_Value>::value && !m_hasExplicitDefault) return m_map[index];
            std::pair<typename Map::iterator, bool> pit = m_map.emplace(index, m_defaultValue);
            return pit.first->second;
        }
        return it->second;
    }
    // Accessing. Verilog: v = assoc[index]
    const T_Value& at(const T_Key& index) const {
        const auto it = m_map.find(index);
        if (it == m_map.end()) return m_defaultValue;
        return it->second;
    }

    // For save/restore
    const_iterator begin() const { return m_map.begin(); }
    const_iterator end() const { return m_map.end(); }

    // Methods
    VlQueue<T_Value> unique() const {
        VlQueue<T_Value> out;
        std::set<T_Value> saw;
        for (const auto& i : m_map) {
            auto it = saw.find(i.second);
            if (it == saw.end()) {
                saw.insert(it, i.second);
                out.push_back(i.second);
            }
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Value> unique(T_Func with_func) const {
        VlQueue<T_Value> out;
        T_Key default_key;
        using WithType = decltype(with_func(m_map.begin()->first, m_map.begin()->second));
        std::set<WithType> saw;
        for (const auto& i : m_map) {
            const auto i_mapped = with_func(default_key, i.second);
            const auto it = saw.find(i_mapped);
            if (it == saw.end()) {
                saw.insert(it, i_mapped);
                out.push_back(i.second);
            }
        }
        return out;
    }
    VlQueue<T_Key> unique_index() const {
        VlQueue<T_Key> out;
        std::set<T_Value> saw;
        for (const auto& i : m_map) {
            auto it = saw.find(i.second);
            if (it == saw.end()) {
                saw.insert(it, i.second);
                out.push_back(i.first);
            }
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Key> unique_index(T_Func with_func) const {
        VlQueue<T_Key> out;
        using WithType = decltype(with_func(m_map.begin()->first, m_map.begin()->second));
        std::set<WithType> saw;
        for (const auto& i : m_map) {
            const auto i_mapped = with_func(i.first, i.second);
            auto it = saw.find(i_mapped);
            if (it == saw.end()) {
                saw.insert(it, i_mapped);
                out.push_back(i.first);
            }
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Value> find(T_Func with_func) const {
        VlQueue<T_Value> out;
        for (const auto& i : m_map)
            if (with_func(i.first, i.second)) out.push_back(i.second);
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Key> find_index(T_Func with_func) const {
        VlQueue<T_Key> out;
        for (const auto& i : m_map)
            if (with_func(i.first, i.second)) out.push_back(i.first);
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Value> find_first(T_Func with_func) const {
        const auto it
            = std::find_if(m_map.cbegin(), m_map.cend(), [=](const std::pair<T_Key, T_Value>& i) {
                  return with_func(i.first, i.second);
              });
        if (it == m_map.end()) return VlQueue<T_Value>{};
        return VlQueue<T_Value>{it->second};
    }
    template <typename T_Func>
    VlQueue<T_Key> find_first_index(T_Func with_func) const {
        const auto it
            = std::find_if(m_map.cbegin(), m_map.cend(), [=](const std::pair<T_Key, T_Value>& i) {
                  return with_func(i.first, i.second);
              });
        if (it == m_map.end()) return VlQueue<T_Key>{};
        return VlQueue<T_Key>{it->first};
    }
    template <typename T_Func>
    VlQueue<T_Value> find_last(T_Func with_func) const {
        const auto it = std::find_if(
            m_map.crbegin(), m_map.crend(),
            [=](const std::pair<T_Key, T_Value>& i) { return with_func(i.first, i.second); });
        if (it == m_map.rend()) return VlQueue<T_Value>{};
        return VlQueue<T_Value>{it->second};
    }
    template <typename T_Func>
    VlQueue<T_Key> find_last_index(T_Func with_func) const {
        const auto it = std::find_if(
            m_map.crbegin(), m_map.crend(),
            [=](const std::pair<T_Key, T_Value>& i) { return with_func(i.first, i.second); });
        if (it == m_map.rend()) return VlQueue<T_Key>{};
        return VlQueue<T_Key>{it->first};
    }
    // Map method (IEEE 1800-2023 7.12.5)
    template <typename T_Func>
    VlQueue<WithFuncReturnType<T_Func>> map(T_Func with_func) const {
        VlQueue<WithFuncReturnType<T_Func>> out;
        for (const auto& i : m_map) out.push_back(with_func(i.first, i.second));
        return out;
    }

    // Reduction operators
    VlQueue<T_Value> min() const {
        if (m_map.empty()) return VlQueue<T_Value>();
        const auto it = std::min_element(
            m_map.cbegin(), m_map.cend(),
            [](const std::pair<T_Key, T_Value>& a, const std::pair<T_Key, T_Value>& b) {
                return a.second < b.second;
            });
        return VlQueue<T_Value>{it->second};
    }
    template <typename T_Func>
    VlQueue<T_Value> min(T_Func with_func) const {
        if (m_map.empty()) return VlQueue<T_Value>();
        const auto it = std::min_element(
            m_map.cbegin(), m_map.cend(),
            [&with_func](const std::pair<T_Key, T_Value>& a, const std::pair<T_Key, T_Value>& b) {
                return with_func(a.first, a.second) < with_func(b.first, b.second);
            });
        return VlQueue<T_Value>{it->second};
    }
    VlQueue<T_Value> max() const {
        if (m_map.empty()) return VlQueue<T_Value>();
        const auto it = std::max_element(
            m_map.cbegin(), m_map.cend(),
            [](const std::pair<T_Key, T_Value>& a, const std::pair<T_Key, T_Value>& b) {
                return a.second < b.second;
            });
        return VlQueue<T_Value>{it->second};
    }
    template <typename T_Func>
    VlQueue<T_Value> max(T_Func with_func) const {
        if (m_map.empty()) return VlQueue<T_Value>();
        const auto it = std::max_element(
            m_map.cbegin(), m_map.cend(),
            [&with_func](const std::pair<T_Key, T_Value>& a, const std::pair<T_Key, T_Value>& b) {
                return with_func(a.first, a.second) < with_func(b.first, b.second);
            });
        return VlQueue<T_Value>{it->second};
    }

    T_Value r_sum() const {
        T_Value out = T_Value{};
        for (const auto& i : m_map) out += i.second;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_sum(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(0);
        for (const auto& i : m_map) out += with_func(i.first, i.second);
        return out;
    }
    T_Value r_product() const {
        // The big three return 0 when assoc array is empty
        if (m_map.empty()) return T_Value{};
        T_Value out = T_Value{1};
        for (const auto& i : m_map) out *= i.second;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_product(T_Func with_func) const {
        if (m_map.empty()) return WithFuncReturnType<T_Func>(0);  // The big three do it this way
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(1);
        for (const auto& i : m_map) out *= with_func(i.first, i.second);
        return out;
    }
    T_Value r_and() const {
        // The big three return 0 when assoc array is empty
        if (m_map.empty()) return T_Value{};
        T_Value out = m_map.cbegin()->second;
        for (const auto& i : m_map) out &= i.second;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_and(T_Func with_func) const {
        if (m_map.empty()) return WithFuncReturnType<T_Func>(0);  // The big three do it this way
        WithFuncReturnType<T_Func> out = ~WithFuncReturnType<T_Func>(0);
        for (const auto& i : m_map) out &= with_func(i.first, i.second);
        return out;
    }
    T_Value r_or() const {
        T_Value out = T_Value{};
        for (const auto& i : m_map) out |= i.second;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_or(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(0);
        for (const auto& i : m_map) out |= with_func(i.first, i.second);
        return out;
    }
    T_Value r_xor() const {
        T_Value out = T_Value{};
        for (const auto& i : m_map) out ^= i.second;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_xor(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(0);
        for (const auto& i : m_map) out ^= with_func(i.first, i.second);
        return out;
    }

    // Dumping. Verilog: str = $sformatf("%p", assoc)
    std::string to_string() const {
        if (m_map.empty()) return "'{}";  // No trailing space
        std::string out = "'{";
        std::string comma;
        for (const auto& i : m_map) {
            out += comma + VL_TO_STRING(i.first) + ":" + VL_TO_STRING(i.second);
            comma = ", ";
        }
        // Default not printed - maybe random init data
        return out + "}";
    }
};

template <typename T_Key, typename T_Value>
std::string VL_TO_STRING(const VlAssocArray<T_Key, T_Value>& obj) {
    return obj.to_string();
}

template <typename T_Key, typename T_Value>
struct VlContainsCustomStruct<VlAssocArray<T_Key, T_Value>> : VlContainsCustomStruct<T_Value> {};

template <typename T_Key, typename T_Value>
void VL_READMEM_N(bool hex, int bits, const std::string& filename,
                  VlAssocArray<T_Key, T_Value>& obj, QData start, QData end) VL_MT_SAFE {
    VlReadMem rmem{hex, bits, filename, start, end};
    if (VL_UNLIKELY(!rmem.isOpen())) return;
    while (true) {
        QData addr;
        std::string data;
        if (rmem.get(addr /*ref*/, data /*ref*/)) {
            rmem.setData(&(obj.atWrite(addr)), data);
        } else {
            break;
        }
    }
}

template <typename T_Key, typename T_Value>
void VL_WRITEMEM_N(bool hex, int bits, const std::string& filename,
                   const VlAssocArray<T_Key, T_Value>& obj, QData start, QData end) VL_MT_SAFE {
    VlWriteMem wmem{hex, bits, filename, start, end};
    if (VL_UNLIKELY(!wmem.isOpen())) return;
    const QData lo = std::min(start, end);
    const QData hi = std::max(start, end);
    const auto printIfInRange
        = [&](const typename VlAssocArray<T_Key, T_Value>::const_iterator& it) {
              const QData addr = it->first;
              if (addr >= lo && addr <= hi) wmem.print(addr, true, &(it->second));
          };
    if (start > end) {
        for (auto it = obj.end(); it != obj.begin();) printIfInRange(--it);
    } else {
        for (auto it = obj.begin(); it != obj.end();) printIfInRange(it++);
    }
}

template <typename T_Value>
void VL_READMEM_N(bool hex, int bits, const std::string& filename, VlQueue<T_Value>& obj,
                  QData start, QData end) VL_MT_SAFE {
    VlReadMem rmem{hex, bits, filename, start, end};
    if (VL_UNLIKELY(!rmem.isOpen())) return;
    while (true) {
        QData addr;
        std::string data;
        if (!rmem.get(addr /*ref*/, data /*ref*/)) break;
        // Addresses beyond the array are ignored, as for any out-of-bounds write
        rmem.setData(&obj.atWrite(addr), data);
    }
}

template <typename T_Value>
void VL_WRITEMEM_N(bool hex, int bits, const std::string& filename, const VlQueue<T_Value>& obj,
                   QData start, QData end) VL_MT_SAFE {
    const QData depth = obj.size();
    const bool descending = start > end;  // IEEE 1800-2023 21.4
    start = std::min(start, depth - 1);
    end = std::min(end, depth - 1);
    VlWriteMem wmem{hex, bits, filename, start, end};
    if (VL_UNLIKELY(!wmem.isOpen())) return;
    if (VL_UNLIKELY(!depth)) return;
    const QData count = (descending ? start - end : end - start) + 1;
    for (QData i = 0; i < count; ++i) {
        const QData addr = descending ? start - i : start + i;
        wmem.print(addr, false, &obj.at(addr));
    }
}

//===================================================================
/// Verilog unpacked array container
/// For when a standard C++[] array is not sufficient, e.g. an
/// array under a queue, or methods operating on the array.
///
/// A 'struct' as we want this to be an aggregate type that allows
/// static aggregate initialization. Consider data members private.
///
/// This class may get exposed to a Verilated Model's top I/O, if the top
/// IO has an unpacked array.

template <typename T_Value, std::size_t N_Depth>
class VlUnpacked final {
    // TYPES
    using T_Key = IData;  // Index type, for uniformity with other containers
    using Unpacked = T_Value[N_Depth];

public:
    template <typename T_Func>
    using WithFuncReturnType = decltype(std::declval<T_Func>()(0, std::declval<T_Value>()));

    // MEMBERS
    // This should be the only data member, otherwise generated static initializers need updating
    Unpacked m_storage;  // Contents of the unpacked array

    // CONSTRUCTORS
    // Default constructors and destructor are used. Note however that C++20 requires that
    // aggregate types do not have a user declared constructor, not even an explicitly defaulted
    // one.

    // OPERATOR METHODS
    // Default copy assignment operators are used.

    // METHODS
    // Raw access
    T_Value* data() { return &m_storage[0]; }
    constexpr const T_Value* data() const { return &m_storage[0]; }

    constexpr std::size_t size() const { return N_Depth; }

    // Runtime slice v[loIdx +: N_Out], loIdx being an index into m_storage
    template <std::size_t N_Out>
    VlUnpacked<T_Value, N_Out> slice(int32_t loIdx) const {
        VlUnpacked<T_Value, N_Out> out;
        for (std::size_t i = 0; i < N_Out; ++i) out.m_storage[i] = m_storage[loIdx + i];
        return out;
    }

    // Runtime slice as an assignment target, v[loIdx +: N_Out] = ...
    template <std::size_t N_Out>
    VlUnpackedSliceRef<T_Value, N_Out> sliceRef(int32_t loIdx) {
        return VlUnpackedSliceRef<T_Value, N_Out>{&m_storage[loIdx]};
    }

    void fill(const T_Value& value) {
        std::fill(std::begin(m_storage), std::end(m_storage), value);
    }

    // To fit C++14
    template <std::size_t N_CurrentDimension = 0, typename U = T_Value>
    int find_length(int dimension, std::false_type) const {
        return size();
    }

    template <std::size_t N_CurrentDimension = 0, typename U = T_Value>
    int find_length(int dimension, std::true_type) const {
        if (dimension == N_CurrentDimension) return size();
        return m_storage[0].template find_length<N_CurrentDimension + 1>(dimension);
    }

    template <std::size_t N_CurrentDimension = 0>
    int find_length(int dimension) const {
        return find_length<N_CurrentDimension>(dimension, std::is_class<T_Value>{});
    }

    template <std::size_t N_CurrentDimension = 0, typename U = T_Value>
    auto& find_element(const std::vector<size_t>& indices, std::false_type) {
        return m_storage[indices[N_CurrentDimension]];
    }

    template <std::size_t N_CurrentDimension = 0, typename U = T_Value>
    auto& find_element(const std::vector<size_t>& indices, std::true_type) {
        return m_storage[indices[N_CurrentDimension]]
            .template find_element<N_CurrentDimension + 1>(indices);
    }

    template <std::size_t N_CurrentDimension = 0>
    auto& find_element(const std::vector<size_t>& indices) {
        return find_element<N_CurrentDimension>(indices, std::is_class<T_Value>{});
    }

    T_Value& operator[](size_t index) { return m_storage[index]; }
    constexpr const T_Value& operator[](size_t index) const { return m_storage[index]; }

    // *this != that, which might be used for change detection/trigger computation, but avoid
    // operator overloading in VlUnpacked for safety in other contexts.
    bool neq(const VlUnpacked<T_Value, N_Depth>& that) const { return neq(*this, that); }
    // Similar to 'neq' above, *this = that used for change detection
    void assign(const VlUnpacked<T_Value, N_Depth>& that) { *this = that; }
    bool operator==(const VlUnpacked<T_Value, N_Depth>& that) const { return !neq(that); }
    bool operator!=(const VlUnpacked<T_Value, N_Depth>& that) const { return neq(that); }
    // interface to C style arrays (used in ports), see issue #5125
    bool neq(const T_Value that[N_Depth]) const { return neq(*this, that); }
    void assign(const T_Value that[N_Depth]) { std::copy_n(that, N_Depth, m_storage); }
    void operator=(const T_Value that[N_Depth]) { assign(that); }
    bool operator<(const VlUnpacked<T_Value, N_Depth>& that) const {
        for (int index = 0; index < N_Depth; ++index) {
            if (m_storage[index] < that.m_storage[index]) return true;
        }
        return false;
    }

    // inside (set membership operator)
    bool inside(const T_Value& value) const {
        return std::find(std::begin(m_storage), std::end(m_storage), value) != std::end(m_storage);
    }

    void sort() { std::sort(std::begin(m_storage), std::end(m_storage)); }
    template <typename T_Func>
    void sort(T_Func with_func) {
        // with_func returns arbitrary type to use for the sort comparison
        std::sort(std::begin(m_storage), std::end(m_storage),
                  [=](const T_Value& a, const T_Value& b) {
                      // index number is meaningless with sort, as it changes
                      return with_func(0, a) < with_func(0, b);
                  });
    }
    // std::rbegin/std::rend not available until C++14
    void rsort() {
        std::sort(std::begin(m_storage), std::end(m_storage), std::greater<T_Value>());
    }
    template <typename T_Func>
    void rsort(T_Func with_func) {
        // with_func returns arbitrary type to use for the sort comparison
        // std::rbegin/std::rend not available until C++14, so using > below
        std::sort(std::begin(m_storage), std::end(m_storage),
                  [=](const T_Value& a, const T_Value& b) {
                      // index number is meaningless with sort, as it changes
                      return with_func(0, a) > with_func(0, b);
                  });
    }
    void reverse() { std::reverse(std::begin(m_storage), std::end(m_storage)); }
    void shuffle() { std::shuffle(std::begin(m_storage), std::end(m_storage), VlURNG{}); }
    VlQueue<T_Value> unique() const {
        VlQueue<T_Value> out;
        std::set<T_Value> saw;
        for (const auto& i : m_storage) {
            const auto it = saw.find(i);
            if (it == saw.end()) {
                saw.insert(it, i);
                out.push_back(i);
            }
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Value> unique(T_Func with_func) const {
        VlQueue<T_Value> out;
        std::set<T_Value> saw;
        for (const auto& i : m_storage) {
            const auto i_mapped = with_func(0, i);
            const auto it = saw.find(i_mapped);
            if (it == saw.end()) {
                saw.insert(it, i_mapped);
                out.push_back(i);
            }
        }
        return out;
    }
    VlQueue<T_Key> unique_index() const {
        VlQueue<T_Key> out;
        IData index = 0;
        std::set<T_Value> saw;
        for (const auto& i : m_storage) {
            const auto it = saw.find(i);
            if (it == saw.end()) {
                saw.insert(it, i);
                out.push_back(index);
            }
            ++index;
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Key> unique_index(T_Func with_func) const {
        VlQueue<T_Key> out;
        IData index = 0;
        std::set<T_Value> saw;
        for (const auto& i : m_storage) {
            const auto i_mapped = with_func(index, i);
            auto it = saw.find(i_mapped);
            if (it == saw.end()) {
                saw.insert(it, i_mapped);
                out.push_back(index);
            }
            ++index;
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Value> find(T_Func with_func) const {
        VlQueue<T_Value> out;
        IData index = 0;
        for (const auto& i : m_storage) {
            if (with_func(index, i)) out.push_back(i);
            ++index;
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Key> find_index(T_Func with_func) const {
        VlQueue<T_Key> out;
        IData index = 0;
        for (const auto& i : m_storage) {
            if (with_func(index, i)) out.push_back(index);
            ++index;
        }
        return out;
    }
    template <typename T_Func>
    VlQueue<T_Value> find_first(T_Func with_func) const {
        // Can't use std::find_if as need index number
        IData index = 0;
        for (const auto& i : m_storage) {
            if (with_func(index, i)) return VlQueue<T_Value>{i};
            ++index;
        }
        return VlQueue<T_Value>{};
    }
    template <typename T_Func>
    VlQueue<T_Key> find_first_index(T_Func with_func) const {
        IData index = 0;
        for (const auto& i : m_storage) {
            if (with_func(index, i)) return VlQueue<IData>{index};
            ++index;
        }
        return VlQueue<T_Key>{};
    }
    template <typename T_Func>
    VlQueue<T_Value> find_last(T_Func with_func) const {
        for (int i = N_Depth - 1; i >= 0; i--) {
            if (with_func(i, m_storage[i])) return VlQueue<T_Value>{m_storage[i]};
        }
        return VlQueue<T_Value>{};
    }
    template <typename T_Func>
    VlQueue<T_Key> find_last_index(T_Func with_func) const {
        for (int i = N_Depth - 1; i >= 0; i--) {
            if (with_func(i, m_storage[i])) return VlQueue<IData>{i};
        }
        return VlQueue<T_Key>{};
    }
    // Map method (IEEE 1800-2023 7.12.5)
    template <typename T_Func>
    VlQueue<WithFuncReturnType<T_Func>> map(T_Func with_func) const {
        VlQueue<WithFuncReturnType<T_Func>> out;
        for (IData i = 0; i < N_Depth; ++i) out.push_back(with_func(i, m_storage[i]));
        return out;
    }

    // Reduction operators
    VlQueue<T_Value> min() const {
        const auto it = std::min_element(std::begin(m_storage), std::end(m_storage));
        return VlQueue<T_Value>{*it};
    }
    template <typename T_Func>
    VlQueue<T_Value> min(T_Func with_func) const {
        const auto it = std::min_element(std::begin(m_storage), std::end(m_storage),
                                         [&with_func](const IData& a, const IData& b) {
                                             return with_func(0, a) < with_func(0, b);
                                         });
        return VlQueue<T_Value>{*it};
    }
    VlQueue<T_Value> max() const {
        const auto it = std::max_element(std::begin(m_storage), std::end(m_storage));
        return VlQueue<T_Value>{*it};
    }
    template <typename T_Func>
    VlQueue<T_Value> max(T_Func with_func) const {
        const auto it = std::max_element(std::begin(m_storage), std::end(m_storage),
                                         [&with_func](const IData& a, const IData& b) {
                                             return with_func(0, a) < with_func(0, b);
                                         });
        return VlQueue<T_Value>{*it};
    }

    T_Value r_sum() const {
        T_Value out(0);  // Type must have assignment operator
        for (const auto& i : m_storage) out += i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_sum(T_Func with_func) const {
        WithFuncReturnType<T_Func> out
            = WithFuncReturnType<T_Func>(0);  // Type must have assignment operator
        for (const auto& i : m_storage) out += with_func(0, i);
        return out;
    }
    T_Value r_product() const {
        T_Value out = T_Value(1);
        for (const auto& i : m_storage) out *= i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_product(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(1);
        for (const auto& i : m_storage) out *= with_func(0, i);
        return out;
    }
    T_Value r_and() const {
        if (m_storage.empty()) return T_Value(0);  // The big three do it this way
        T_Value out = ~T_Value(0);
        for (const auto& i : m_storage) out &= i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_and(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = ~WithFuncReturnType<T_Func>(0);
        for (const auto& i : m_storage) out &= with_func(0, i);
        return out;
    }
    T_Value r_or() const {
        T_Value out = T_Value(0);
        for (const auto& i : m_storage) out |= i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_or(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(0);
        for (const auto& i : m_storage) out |= with_func(0, i);
        return out;
    }
    T_Value r_xor() const {
        T_Value out = T_Value(0);
        for (const auto& i : m_storage) out ^= i;
        return out;
    }
    template <typename T_Func>
    WithFuncReturnType<T_Func> r_xor(T_Func with_func) const {
        WithFuncReturnType<T_Func> out = WithFuncReturnType<T_Func>(0);
        for (const auto& i : m_storage) out ^= with_func(0, i);
        return out;
    }

    // Dumping. Verilog: str = $sformatf("%p", assoc)
    std::string to_string() const {
        std::string out = "'{";
        std::string comma;
        for (int i = 0; i < N_Depth; ++i) {
            out += comma + VL_TO_STRING(m_storage[i]);
            comma = ", ";
        }
        return out + "}";
    }

private:
    template <typename T_Val, std::size_t N_Dep>
    static bool neq(const VlUnpacked<T_Val, N_Dep>& a, const VlUnpacked<T_Val, N_Dep>& b) {
        for (size_t i = 0; i < N_Dep; ++i) {
            // Recursive 'neq', in case T_Val is also a VlUnpacked<_, _>
            if (neq(a.m_storage[i], b.m_storage[i])) return true;
        }
        return false;
    }

    template <typename T_Val, std::size_t N_Dep>
    static bool neq(const VlUnpacked<T_Val, N_Dep>& a, const T_Val b[N_Dep]) {
        for (size_t i = 0; i < N_Dep; ++i) {
            // Recursive 'neq', in case T_Val is also a VlUnpacked<_, _>
            if (neq(a.m_storage[i], b[i])) return true;
        }
        return false;
    }

    template <typename T_Other>  //
    static bool neq(const T_Other& a, const T_Other& b) {
        // Base case (T_Other is not VlUnpacked<_, _>), fall back on !=
        return a != b;
    }
};

//===================================================================
// Target of an assignment to a slice of an unpacked array

template <typename T_Value, std::size_t N_Depth>
class VlUnpackedSliceRef final {
    T_Value* const m_datap;  // First element of the slice

public:
    explicit VlUnpackedSliceRef(T_Value* datap)
        : m_datap{datap} {}
    void operator=(const VlUnpacked<T_Value, N_Depth>& src) const {
        for (std::size_t i = 0; i < N_Depth; ++i) m_datap[i] = src.m_storage[i];
    }
};

// Trait to detect VlUnpacked types
template <typename T>
struct IsVlUnpacked : std::false_type {};
template <typename T, std::size_t N>
struct IsVlUnpacked<VlUnpacked<T, N>> : std::true_type {};

template <typename T_Value, std::size_t N_Depth>
std::string VL_TO_STRING(const VlUnpacked<T_Value, N_Depth>& obj) {
    return obj.to_string();
}

template <typename T_Value, std::size_t N_Depth>
struct VlContainsCustomStruct<VlUnpacked<T_Value, N_Depth>> : VlContainsCustomStruct<T_Value> {};

template <typename T_Value>
template <typename T_UnpackedValue, std::size_t N_UnpackedDepth>
VL_ATTR_NOINLINE void
VlQueue<T_Value, 0>::renew_copy(size_t size,
                                const VlUnpacked<T_UnpackedValue, N_UnpackedDepth>& rhs) {
    clear();
    if (size == 0) return;
    resize(size);
    for (size_t i = 0; i < std::min(size, N_UnpackedDepth); ++i) { m_deque[i] = rhs.m_storage[i]; }
}

//===================================================================
// VlClosure is the base class for generated structures holding
// values captured in one execution context, together with a function
// to be executed later in a different context

template <typename T_Syms>
struct VlClosure VL_NOT_FINAL {
    union {
        // The function to execute with this closure
        void (*m_funcp)(T_Syms* symsp, VlClosure<T_Syms>* closurep);
        // The next free closure structure, while in the pool
        VlClosure<T_Syms>* m_nextp;
    };
};

// Pool of closures of type T_Closure, to allow reuse without heap churn
template <typename T_Closure>
class VlClosurePool final {
    // STATE
    std::vector<std::unique_ptr<T_Closure[]>> m_chunks;  // All allocated closures, in chunks
    T_Closure* m_freep = nullptr;  // Head of the free list

    // Add a chunk of closures to the empty free list
    void grow() {
        constexpr size_t CHUNK_SIZE = 32;  // Number of closures in a chunk
        m_chunks.emplace_back(new T_Closure[CHUNK_SIZE]);
        T_Closure* const chunkp = m_chunks.back().get();
        for (size_t i = 0; i < CHUNK_SIZE; ++i) {
            chunkp[i].m_nextp = i + 1 < CHUNK_SIZE ? &chunkp[i + 1] : nullptr;
        }
        m_freep = chunkp;
    }

public:
    // CONSTRUCTOR
    VlClosurePool() = default;
    VL_UNCOPYABLE(VlClosurePool);

    // METHODS
    // Return a free closure, it is always in default initialized state.
    T_Closure& allocate() {
        if (VL_UNLIKELY(!m_freep)) grow();
        T_Closure* const closurep = m_freep;
        m_freep = static_cast<T_Closure*>(closurep->m_nextp);
        return *closurep;
    }
    // Return a closure to the pool
    void release(T_Closure& closure) {
        // Drop what it captured, e.g. a class handle keeping its object alive.
        if (!std::is_trivially_destructible<T_Closure>::value) {
            closure.~T_Closure();
            new (&closure) T_Closure;
        }
        closure.m_nextp = m_freep;
        m_freep = &closure;
    }
};

// Closure based commit queue for generic NBAs
template <typename T_Syms>
class VlNbaGenericQueue final {
    static_assert(std::is_trivially_destructible<VlClosure<T_Syms>>::value,
                  "VlClosure should be trivially destructible");

    // STATE
    std::vector<VlClosure<T_Syms>*> m_enqueued;  // Closures to call at the next commit
    bool m_commitTrigger = false;  // Set when enqueueing into the empty queue

public:
    // CONSTRUCTOR
    VlNbaGenericQueue() = default;
    VL_UNCOPYABLE(VlNbaGenericQueue);

    // METHODS
    // Commit trigger: whether the queue became non-empty (and still is) since the last call
    bool commitTrigger() { return std::exchange(m_commitTrigger, false); }
    // Enqueue the closure until the next commit
    void enqueue(VlClosure<T_Syms>* closurep) {
        if (m_enqueued.empty()) m_commitTrigger = true;
        m_enqueued.push_back(closurep);
    }
    // Call the functions of the enqueued closures, in the order they were enqueued
    void commit(T_Syms* symsp) {
        // A function only makes its update, it never enqueues another
        for (VlClosure<T_Syms>* const closurep : m_enqueued) closurep->m_funcp(symsp, closurep);
        m_enqueued.clear();
        m_commitTrigger = false;
    }
};

//===================================================================
// Object that VlDeleter is capable of deleting

class VlDeletable VL_NOT_FINAL {
public:
    VlDeletable() = default;
    virtual ~VlDeletable() = default;
};

//===================================================================
// Class providing delayed deletion of garbage objects. Objects get deleted only when 'deleteAll()'
// is called, or the deleter itself is destroyed.

class VlDeleter final {
    // MEMBERS
    // Queue of new objects that should be deleted
    std::vector<VlDeletable*> m_newGarbage VL_GUARDED_BY(m_mutex);
    // Queue of objects currently being deleted (only for deleteAll())
    std::vector<VlDeletable*> m_deleteNow VL_GUARDED_BY(m_deleteMutex);
    mutable VerilatedMutex m_mutex;  // Mutex protecting the 'new garbage' queue
    mutable VerilatedMutex m_deleteMutex;  // Mutex protecting the delete queue

public:
    // CONSTRUCTOR
    VlDeleter() = default;
    ~VlDeleter() { deleteAll(); }

private:
    VL_UNCOPYABLE(VlDeleter);

public:
    // METHODS
    // Adds a new object to the 'new garbage' queue.
    void put(VlDeletable* const objp) VL_MT_SAFE {
        const VerilatedLockGuard lock{m_mutex};
        m_newGarbage.push_back(objp);
    }

    // Deletes all queued garbage objects.
    void deleteAll() VL_EXCLUDES(m_mutex) VL_EXCLUDES(m_deleteMutex) VL_MT_SAFE;
};

//===================================================================
// Base class for all verilated classes. Includes a reference counter, and a pointer to the deleter
// object that should destroy it after the counter reaches 0. This allows for easy construction of
// VlClassRefs from 'this'.

class VlClass VL_NOT_FINAL : public VlDeletable {
    // TYPES
    template <typename T_Class>
    friend class VlClassRef;  // Needed for access to the ref counter and deleter

    // MEMBERS
    std::atomic<size_t> m_counter{1};  // Reference count for this object
    VlDeleter* m_deleterp = nullptr;  // The deleter that will delete this object

    // METHODS
    // Atomically increments the reference counter
    void refCountInc() VL_MT_SAFE {
        VL_DEBUG_IFDEF(assert(m_counter););  // If zero, we might have already deleted
        ++m_counter;
    }
    // Atomically decrements the reference counter. Assuming VlClassRef semantics are sound, it
    // should never get called at m_counter == 0.
    void refCountDec() VL_MT_SAFE {
        if (!--m_counter) m_deleterp->put(this);
    }

public:
    // CONSTRUCTORS
    VlClass() {}
    VlClass(const VlClass& /*copied*/) {}
    ~VlClass() override = default;
    // Polymorphic shallow clone. Overridden in each generated concrete class.
    virtual VlClass* clone() const { return nullptr; }
    // METHODS
    size_t refCount() const VL_MT_SAFE { return m_counter; }
    virtual const char* typeName() const { return "VlClass"; }
    virtual std::string to_string() const { return ""; }
};

//===================================================================
// Represents the null pointer. Used for:
// * setting VlClassRef to null instead of via nullptr_t, to prevent the implicit conversion of 0
//   to nullptr,
// * comparing interface pointers to null.

struct VlNull final {
    operator bool() const { return false; }
    template <class T>
    operator T*() const {
        return nullptr;
    }
    template <class T>
    bool operator==(T* rhsp) const {
        return !rhsp;
    }
    template <class T>
    bool operator==(const T* rhsp) const {
        return !rhsp;
    }
};

struct VlClassRefNoInit final {};

template <class T>
inline bool operator==(T* lhsp, VlNull) {
    return !lhsp;
}
template <class T>
inline bool operator==(const T* lhsp, VlNull) {
    return !lhsp;
}

//===================================================================
// Verilog class reference container
// There are no multithreaded locks on this; the base variable must
// be protected by other means

template <typename T_Class>
class VlClassRef final {
private:
    // TYPES
    template <typename T_OtherClass>
    friend class VlClassRef;  // Needed for template copy/move assignments

    // MEMBERS
    T_Class* m_objp = nullptr;  // Object pointed to

    // METHODS
    // Increase reference counter with null check
    void refCountInc() const VL_MT_SAFE {
        if (m_objp) m_objp->refCountInc();
    }
    // Decrease reference counter with null check
    void refCountDec() const VL_MT_SAFE {
        if (m_objp) m_objp->refCountDec();
    }

public:
    // CONSTRUCTORS
    VlClassRef() = default;
    // Init with nullptr
    // cppcheck-suppress noExplicitConstructor
    VlClassRef(VlNull) {};
    template <typename... T_Args>
    VlClassRef(VlDeleter& deleter, T_Args&&... args)
        : m_objp{new T_Class} {
        // Instantly init the object to presevrve RAII
        m_objp->init(std::forward<T_Args>(args)...);
        m_objp->m_deleterp = &deleter;
    }
    VlClassRef(VlDeleter& deleter, VlClassRefNoInit)
        : m_objp{new T_Class} {
        m_objp->m_deleterp = &deleter;
    }
    VlClassRef(VlDeleter& deleter, T_Class&& args)
        // Move constructor
        : m_objp{new T_Class{std::forward<T_Class>(args)}} {
        m_objp->m_deleterp = &deleter;
    }
    VlClassRef(VlDeleter& deleter, const T_Class& args)
        // Copy constructor
        : m_objp{new T_Class{args}} {
        m_objp->m_deleterp = &deleter;
    }
    VlClassRef(VlDeleter& deleter, T_Class& args)
        // Copy constructor - this is required since if `T_Class&`
        // will be provided a compiler will match it to the constructor
        // with variadic template instead of `T_Class&&`
        : m_objp{new T_Class{args}} {
        m_objp->m_deleterp = &deleter;
    }
    // Explicit to avoid implicit conversion from 0
    explicit VlClassRef(T_Class* objp)
        : m_objp{objp} {
        refCountInc();
    }
    // cppcheck-suppress noExplicitConstructor
    VlClassRef(const VlClassRef& copied)
        : m_objp{copied.m_objp} {
        refCountInc();
    }
    // cppcheck-suppress noExplicitConstructor
    VlClassRef(VlClassRef&& moved)
        : m_objp{std::exchange(moved.m_objp, nullptr)} {}
    // cppcheck-suppress noExplicitConstructor
    template <typename T_OtherClass>
    VlClassRef(const VlClassRef<T_OtherClass>& copied)
        : m_objp{copied.m_objp} {
        refCountInc();
    }
    // cppcheck-suppress noExplicitConstructor
    template <typename T_OtherClass>
    VlClassRef(VlClassRef<T_OtherClass>&& moved)
        : m_objp{std::exchange(moved.m_objp, nullptr)} {}
    ~VlClassRef() { refCountDec(); }

    // METHODS
    // Copy and move assignments
    VlClassRef& operator=(const VlClassRef& copied) {
        if (m_objp == copied.m_objp) return *this;
        refCountDec();
        m_objp = copied.m_objp;
        refCountInc();
        return *this;
    }
    VlClassRef& operator=(VlClassRef&& moved) {
        if (m_objp == moved.m_objp) return *this;
        refCountDec();
        m_objp = std::exchange(moved.m_objp, nullptr);
        return *this;
    }
    template <typename T_OtherClass>
    VlClassRef& operator=(const VlClassRef<T_OtherClass>& copied) {
        if (m_objp == copied.m_objp) return *this;
        refCountDec();
        m_objp = copied.m_objp;
        refCountInc();
        return *this;
    }
    template <typename T_OtherClass>
    VlClassRef& operator=(VlClassRef<T_OtherClass>&& moved) {
        if (m_objp == moved.m_objp) return *this;
        refCountDec();
        m_objp = std::exchange(moved.m_objp, nullptr);
        return *this;
    }
    // Assign with nullptr
    VlClassRef& operator=(VlNull) {
        refCountDec();
        m_objp = nullptr;
        return *this;
    }
    // Dynamic caster
    template <typename T_OtherClass>
    VlClassRef<T_OtherClass> dynamicCast() const {
        return VlClassRef<T_OtherClass>{dynamic_cast<T_OtherClass*>(m_objp)};
    }
    // Polymorphic shallow clone (IEEE 1800-2023 8.7: new <handle> preserves runtime type)
    VlClassRef clone(VlDeleter& deleter) const {
        VlClass* clonedp = m_objp->clone();
        if (VL_UNLIKELY(!clonedp)) return {};
        clonedp->m_deleterp = &deleter;
        VlClassRef result;
        result.m_objp = dynamic_cast<T_Class*>(clonedp);
        return result;
    }
    // Dereference operators
    T_Class& operator*() const { return *m_objp; }
    T_Class* operator->() const { return m_objp; }
    // For 'if (ptr)...'
    operator bool() const { return m_objp; }
    // In SV A == B iff both are handles to the same object (IEEE 1800-2023 8.4)
    template <typename T_OtherClass>
    bool operator==(const VlClassRef<T_OtherClass>& rhs) const {
        return m_objp == rhs.m_objp;
    };
    template <typename T_OtherClass>
    bool operator!=(const VlClassRef<T_OtherClass>& rhs) const {
        return m_objp != rhs.m_objp;
    };
    template <typename T_OtherClass>
    bool operator<(const VlClassRef<T_OtherClass>& rhs) const {
        return m_objp < rhs.m_objp;
    };
};

template <typename T_Lhs, typename T_Out>
inline bool VL_CAST_DYNAMIC(VlClassRef<T_Lhs> in, VlClassRef<T_Out>& outr) {
    if (!in) {
        outr = VlNull{};
        return true;
    }
    VlClassRef<T_Out> casted = in.template dynamicCast<T_Out>();
    if (VL_LIKELY(casted)) {
        outr = casted;
        return true;
    }
    return false;
}

template <typename T_Lhs>
inline bool VL_CAST_DYNAMIC(VlNull, VlClassRef<T_Lhs>& outr) {
    outr = VlNull{};
    return true;
}

// For printing class references under a container, several choices:
// 1. Dump recursively the pointed-to object.  Can be huge.  Might be circular.
// 2. Print object type and pointer as C pointer.  Astable when rerun.
// 3. Print object type and pointer as an incrementing number.  Needs num storage.
// 4. Print object type alone.  Avoids above issues.
template <typename T_Lhs>
inline std::string VL_TO_STRING(const VlClassRef<T_Lhs>& obj) {
    return obj ? obj->typeName() : "null";
}
// Entry point for string conversion (called from not under a container);
// dereference VlClassRef objects to print members
template <typename T_Lhs>  // Default if no specialization
inline std::string VL_TO_STRING_DEREF(T_Lhs obj) {
    return VL_TO_STRING(obj);
}
template <typename T_Lhs>  // Specialization
inline std::string VL_TO_STRING_DEREF(const VlClassRef<T_Lhs>& obj) {
    return obj ? obj->to_string() : "null";
}
template <typename T_Lhs>  // Specialization
inline std::string VL_TO_STRING_DEREF(VlClassRef<T_Lhs>& obj) {
    return obj ? obj->to_string() : "null";
}

//=============================================================================
// VlSampleQueue stores samples for input clockvars in clocking blocks. At a clocking event,
// samples from this queue should be written to the correct input clockvar.

template <typename T_Sampled>
class VlSampleQueue final {
    // TYPES
    // Type representing a single value sample at a point in time
    struct VlSample final {
        uint64_t m_timestamp;  // Timestamp at which the value was sampled
        T_Sampled m_value;  // The sampled value
    };

    // MEMBERS
    std::deque<VlSample> m_queue;  // Queue of samples with timestamps

public:
    // METHODS
    // Push a new sample with the given timestamp to the end of the queue
    void push(uint64_t time, const T_Sampled& value) { m_queue.push_back({time, value}); }
    // Get the latest sample with its timestamp less than or equal to the given skew
    void pop(uint64_t time, uint64_t skew, T_Sampled& value) {
        if (time < skew) return;
        // Find the last element not greater than (time - skew). Do a binary search, as the queue
        // should be ordered.
        auto it = std::lower_bound(m_queue.rbegin(), m_queue.rend(), VlSample{time - skew, {}},
                                   [](const VlSample& sample, const VlSample& skewed) {
                                       return sample.m_timestamp > skewed.m_timestamp;
                                   });
        if (it != m_queue.rend()) {
            value = it->m_value;
            m_queue.erase(m_queue.begin(), it.base());
        }
    }
};

//======================================================================

#define VL_NEW(Class, ...) \
    VlClassRef<Class> { vlSymsp->__Vm_deleter, __VA_ARGS__ }

#define VL_KEEP_THIS \
    VlClassRef<std::remove_pointer<decltype(this)>::type> __Vthisref { this }

template <typename T>  // T typically of type VlClassRef<x>
inline T VL_NULL_CHECK(T t, const char* filename, int linenum) {
    if (VL_UNLIKELY(!t)) Verilated::nullPointerError(filename, linenum);
    return t;
}

//======================================================================

template <typename T_Value>
template <typename T_Subclass>
VL_ATTR_NOINLINE VlQueue<T_Value, 0>::VlQueue(const VlQueue<VlClassRef<T_Subclass>, 0>& that)
    : m_deque{that.begin(), that.end()}
    , m_defaultValue{that.atDefault()} {}

template <typename T_Value>
template <typename T_Subclass>
VL_ATTR_NOINLINE VlQueue<T_Value, 0>::VlQueue(VlQueue<VlClassRef<T_Subclass>, 0>&& that)
    : m_deque{std::make_move_iterator(that.begin()), std::make_move_iterator(that.end())}
    , m_defaultValue{std::move(that.atDefault())} {}

#endif  // Guard
