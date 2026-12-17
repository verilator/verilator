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
/// \brief Verilated common functions
///
/// verilated.h should be included instead of this file.
///
/// Those macro/function/variable starting or ending in _ are internal,
/// however many of the other function/macros here are also internal.
///
//*************************************************************************

#ifndef VERILATOR_VERILATED_FUNCS_H_
#define VERILATOR_VERILATED_FUNCS_H_

#ifndef VERILATOR_VERILATED_H_INTERNAL_
#error "verilated_funcs.h should only be included by verilated.h"
#endif

#include <new>
#include <string>
#include <type_traits>

//=========================================================================
// Extern functions -- User may override -- See verilated.cpp

/// Routine to call for $finish
/// User code may wish to replace this function, to do so, define VL_USER_FINISH.
/// This code does not have to be thread safe.
/// Verilator internal code must call VL_FINISH_MT instead, which eventually calls this.
extern void vl_finish(const char* filename, int linenum, const char* hier) VL_MT_UNSAFE;

/// Routine to call for $stop and non-fatal error
/// User code may wish to replace this function, to do so, define VL_USER_STOP.
/// This code does not have to be thread safe.
/// Verilator internal code must call VL_STOP_MT instead, which eventually calls this.
extern void vl_stop(const char* filename, int linenum, const char* hier) VL_MT_UNSAFE;

/// Routine to call for fatal messages
/// User code may wish to replace this function, to do so, define VL_USER_FATAL.
/// This code does not have to be thread safe.
/// Verilator internal code must call VL_FATAL_MT instead, which eventually calls this.
extern void vl_fatal(const char* filename, int linenum, const char* hier,
                     const char* msg) VL_MT_UNSAFE;

/// Routine to call for warning messages
/// User code may wish to replace this function, to do so, define VL_USER_WARN.
/// This code does not have to be thread safe.
/// Verilator internal code must call VL_WARN_MT instead, which eventually calls this.
extern void vl_warn(const char* filename, int linenum, const char* hier,
                    const char* msg) VL_MT_UNSAFE;

//=========================================================================
// Extern functions -- Slow path

/// Multithread safe wrapper for calls to $finish
extern void VL_FINISH_MT(const char* filename, int linenum, const char* hier) VL_MT_SAFE;
/// Multithread safe wrapper for calls to $stop
extern void VL_STOP_MT(const char* filename, int linenum, const char* hier,
                       bool maybe = true) VL_MT_SAFE;
/// Multithread safe wrapper to call for fatal messages
extern void VL_FATAL_MT(const char* filename, int linenum, const char* hier,
                        const char* msg) VL_MT_SAFE;
/// Multithread safe wrapper to call for warning messages
extern void VL_WARN_MT(const char* filename, int linenum, const char* hier,
                       const char* msg) VL_MT_SAFE;

/// Print a string, multithread safe. Eventually VL_PRINTF will get called.
extern void VL_PRINTF_MT(const char* formatp, ...) VL_ATTR_PRINTF(1) VL_MT_SAFE;

/// Print a debug message from internals with standard prefix, with printf style format
extern void VL_DBG_MSGF(const char* formatp, ...) VL_ATTR_PRINTF(1) VL_MT_SAFE;

/// Print a debug message from string via VL_DBG_MSGF
inline void VL_DBG_MSGS(const std::string& str) VL_MT_SAFE { VL_DBG_MSGF("%s", str.c_str()); }

/// Flush stdout
extern void VL_FFLUSH_MT() VL_MT_SAFE;

// EMIT_RULE: VL_RANDOM:  oclean=dirty
inline IData VL_RANDOM_I() VL_MT_SAFE { return vl_rand64(); }
inline QData VL_RANDOM_Q() VL_MT_SAFE { return vl_rand64(); }
extern WXDataOutP<> VL_RANDOM_W(int obits, WXDataOutP<> outwp) VL_MT_SAFE;
extern IData VL_RANDOM_SEEDED_II(IData& seedr) VL_MT_SAFE;
extern IData VL_URANDOM_SEEDED_II(IData seed) VL_MT_SAFE;
inline IData VL_URANDOM_RANGE_I(IData hi, IData lo) {
    const uint64_t rnd = vl_rand64();
    if (VL_LIKELY(hi > lo)) {
        // (hi - lo + 1) can be zero when hi is UINT_MAX and lo is zero
        if (VL_UNLIKELY(hi - lo + 1 == 0)) return rnd;
        // Modulus isn't very fast but it's common that hi-low is power-of-two
        return (rnd % (hi - lo + 1)) + lo;
    }
    if (VL_UNLIKELY(lo - hi + 1 == 0)) return rnd;
    return (rnd % (lo - hi + 1)) + hi;
}

/// Random reset a signal of given width (init time only, var-specific PRNG)
extern IData VL_SCOPED_RAND_RESET_I(int obits, uint64_t scopeHash, uint64_t salt) VL_MT_UNSAFE;
/// Random reset a signal of given width (init time only, var-specific PRNG)
extern QData VL_SCOPED_RAND_RESET_Q(int obits, uint64_t scopeHash, uint64_t salt) VL_MT_UNSAFE;
/// Random reset a signal of given width (init time only, var-specific PRNG)
extern WXDataOutP<> VL_SCOPED_RAND_RESET_W(int obits, WXDataOutP<> outwp, uint64_t scopeHash,
                                           uint64_t salt) VL_MT_UNSAFE;

/// Random reset a signal of given width (assign time only)
extern IData VL_SCOPED_RAND_RESET_ASSIGN_I(int obits, uint64_t scopeHash,
                                           uint64_t salt) VL_MT_UNSAFE;
/// Random reset a signal of given width (assign time only)
extern QData VL_SCOPED_RAND_RESET_ASSIGN_Q(int obits, uint64_t scopeHash,
                                           uint64_t salt) VL_MT_UNSAFE;
/// Random reset a signal of given width (assign time only)
extern WXDataOutP<> VL_SCOPED_RAND_RESET_ASSIGN_W(int obits, WXDataOutP<> outwp,
                                                  uint64_t scopeHash, uint64_t salt) VL_MT_UNSAFE;

/// Random reset a signal of given width (init time only)
extern IData VL_RAND_RESET_I(int obits) VL_MT_SAFE;

/// Fill a nonempty integral or packed unpacked array from its already initialized first element.
extern void VL_UNPACKED_FILL(void* arrayp, size_t elementBytes, size_t count) VL_MT_SAFE;

extern void VL_PRINTTIMESCALE(const char* namep, const char* timeunitp,
                              const VerilatedContext* contextp) VL_MT_SAFE;

extern void _vl_moddiv_w(int lbits, WDataOutPAny owp, WDataInPAny lwp, WDataInPAny rwp,
                         bool is_modulus) VL_MT_SAFE;

extern void _vl_vsss_based(WDataOutPAny owp, int obits, int baseLog2, const char* strp,
                           size_t posstart, size_t posend) VL_MT_SAFE;

extern IData VL_FGETS_IXI(int obits, void* destp, IData fpi) VL_MT_SAFE;
extern IData VL_FGETS_IXI(int obits, WDataOutPAny destination, IData fpi) VL_MT_SAFE;

extern void VL_FFLUSH_I(IData fdi) VL_MT_SAFE;
extern IData VL_FSEEK_I(IData fdi, IData offset, IData origin) VL_MT_SAFE;
extern IData VL_FTELL_I(IData fdi) VL_MT_SAFE;
extern void VL_FCLOSE_I(IData fdi) VL_MT_SAFE;

extern IData VL_FREAD_I(int width, int array_lsb, int array_size, void* memp, IData fpi,
                        IData start, IData count) VL_MT_SAFE;

extern IData VL_FSCANF_INX(IData fpi, const std::string& format, int argc, ...) VL_MT_SAFE;
extern IData VL_SSCANF_IINX(int lbits, IData ld, const std::string& format, int argc,
                            ...) VL_MT_SAFE;
extern IData VL_SSCANF_IQNX(int lbits, QData ld, const std::string& format, int argc,
                            ...) VL_MT_SAFE;
extern IData VL_SSCANF_IWNX(int lbits, WDataInPAny lwp, const std::string& format, int argc,
                            ...) VL_MT_SAFE;

// String formatting functions taking const std::string& as format string
extern void VL_SFORMAT_NX(int obits, CData& destr, const std::string& format, int argc,
                          ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(int obits, SData& destr, const std::string& format, int argc,
                          ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(int obits, IData& destr, const std::string& format, int argc,
                          ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(int obits, QData& destr, const std::string& format, int argc,
                          ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(int obits, EData* destp, const std::string& format, int argc,
                          ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(std::string& output, const std::string& format, int argc,
                          ...) VL_MT_SAFE;
extern std::string VL_SFORMATF_N_NX(const std::string& format, int argc, ...) VL_MT_SAFE;
extern void VL_WRITEF_NX(const std::string& format, int argc, ...) VL_MT_SAFE;
extern void VL_FWRITEF_NX(IData fpi, const std::string& format, int argc, ...) VL_MT_SAFE;

// String formatting functions taking const char* format string
extern void VL_SFORMAT_NX(int obits, CData& destr, const char* formatp, int argc, ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(int obits, SData& destr, const char* formatp, int argc, ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(int obits, IData& destr, const char* formatp, int argc, ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(int obits, QData& destr, const char* formatp, int argc, ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(int obits, EData* destp, const char* formatp, int argc, ...) VL_MT_SAFE;
extern void VL_SFORMAT_NX(std::string& output, const char* formatp, int argc, ...) VL_MT_SAFE;
extern std::string VL_SFORMATF_N_NX(const char* formatp, int argc, ...) VL_MT_SAFE;
extern void VL_WRITEF_NX(const char* formatp, int argc, ...) VL_MT_SAFE;
extern void VL_FWRITEF_NX(IData fpi, const char* formatp, int argc, ...) VL_MT_SAFE;

extern void VL_STACKTRACE() VL_MT_SAFE;
extern std::string VL_STACKTRACE_N() VL_MT_SAFE;
extern IData VL_SYSTEM_IW(int lhswords, WDataInPAny lhsp) VL_MT_SAFE;
extern IData VL_SYSTEM_IQ(QData lhs) VL_MT_SAFE;
inline IData VL_SYSTEM_II(IData lhs) VL_MT_SAFE { return VL_SYSTEM_IQ(lhs); }
extern IData VL_SYSTEM_IN(const std::string& lhs) VL_MT_SAFE;

extern IData VL_TESTPLUSARGS_I(const std::string& format) VL_MT_SAFE;
extern const char* vl_mc_scan_plusargs(const char* prefixp) VL_MT_SAFE;  // PLIish

//=========================================================================
// Base macros

// Construct object 'obj' in place with placement new, passing the remaining arguments
// Type alias needed as a destructor call requires an unqualified type name.
// std::remove_reference is needed to construct array elements individually.
#define VL_INPLACE_CONSTRUCT(obj, ...) \
    do { \
        using __VlType = std::remove_reference<decltype(obj)>::type; \
        ::new (&(obj)) __VlType{__VA_ARGS__}; \
    } while (false)

// Destroy object 'obj' in place
#define VL_INPLACE_DESTRUCT(obj) \
    do { \
        using __VlType = std::remove_reference<decltype(obj)>::type; \
        (obj).~__VlType(); \
    } while (false)

// Return true if data[bit] set; not 0/1 return, but 0/non-zero return.
// Arguments must not have side effects
#define VL_BITISSETLIMIT_W(data, width, bit) (((bit) < (width)) && VL_BITISSET_W(data, bit))

// Shift appropriate word by bit. Does not account for wrapping between two words
// Argument 'bit' must not have side effects
#define VL_BITRSHIFT_W(data, bit) ((data)[VL_BITWORD_E(bit)] >> VL_BITBIT_E(bit))

// Create two 32-bit words from quadword
// VLWide is always at least 2 words; does not clean upper bits
template <typename T_Destination>
inline T_Destination _vl_set_wq(T_Destination owp, QData data) VL_PURE {
    owp[0] = static_cast<IData>(data);
    owp[1] = static_cast<IData>(data >> VL_EDATASIZE);
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_SET_WQ(WXDataOutP<N_Stride> owp, QData data) VL_PURE {
    return _vl_set_wq(owp, data);
}
inline WDataOutPAny VL_SET_WQ(WDataOutPAny owp, QData data) VL_PURE {
    return _vl_set_wq(owp, data);
}
template <std::size_t N_Words>
inline WXDataOutP<> VL_SET_WQ(VlWide<N_Words>& owp, QData data) VL_PURE {
    return VL_SET_WQ(owp.aval_mut(), data);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_SET_WI(WXDataOutP<N_Stride> owp, IData data) VL_PURE {
    owp[0] = static_cast<IData>(data);
    owp[1] = 0;
    return owp;
}
template <typename T_Source>
inline QData _vl_set_qw(T_Source lwp) VL_PURE {
    return (static_cast<QData>(lwp[1]) << VL_EDATASIZE) | static_cast<QData>(lwp[0]);
}
template <std::size_t N_Stride>
inline QData VL_SET_QW(WXDataInP<N_Stride> lwp) VL_PURE {
    return _vl_set_qw(lwp);
}
inline QData VL_SET_QW(WDataInPAny lwp) VL_PURE { return _vl_set_qw(lwp); }
#define VL_SET_QII(ld, rd) ((static_cast<QData>(ld) << 32ULL) | static_cast<QData>(rd))

// Return FILE* from IData
extern FILE* VL_CVT_I_FP(IData lhs) VL_MT_SAFE;

// clang-format off
// Use a union to avoid cast-to-different-size warnings
// Return void* from QData
inline void* VL_CVT_Q_VP(QData lhs) VL_PURE {
    union { void* fp; QData q; } u;
    u.q = lhs;
    return u.fp;
}
// Return QData from const void*
inline QData VL_CVT_VP_Q(const void* fp) VL_PURE {
    union { const void* fp; QData q; } u;
    u.q = 0;
    u.fp = fp;
    return u.q;
}
// Return double from QData (bits, not numerically)
inline double VL_CVT_D_Q(QData lhs) VL_PURE {
    union { double d; QData q; } u;
    u.q = lhs;
    return u.d;
}
// Return QData from double (bits, not numerically)
inline QData VL_CVT_Q_D(double lhs) VL_PURE {
    union { double d; QData q; } u;
    u.d = lhs;
    return u.q;
}
// clang-format on
// Return string from DPI char*
inline std::string VL_CVT_N_CSTR(const char* lhsp) VL_PURE {
    return lhsp ? std::string{lhsp} : ""s;
}

// Return dynamic array or queue of bytes from a string
template <typename T_Queue>
inline T_Queue VL_CVT_N_TO_Q(const std::string& lhs) VL_PURE {
    T_Queue ret;
    for (const char c : lhs) ret.push_back(c);
    return ret;
}

// Append a byte to a string, dropping zero as a string cannot hold it
template <typename T_Value>
inline void _vl_cvt_byte_to_n(std::string& str, const T_Value value) VL_PURE {
    if (value) str.push_back(static_cast<char>(value));
}

// Return string from a queue or dynamic array of bytes
template <typename T_Value>
inline std::string VL_CVT_Q_TO_N(const VlQueue<T_Value>& from) VL_PURE {
    std::string ret;
    ret.reserve(from.size());
    for (int i = 0; i < from.size(); ++i) _vl_cvt_byte_to_n(ret, from.at(i));
    return ret;
}

// Return string from an unpacked array of bytes
template <typename T_Value, std::size_t N_Depth>
inline std::string VL_CVT_UNPACK_TO_N(const VlUnpacked<T_Value, N_Depth>& from) VL_PURE {
    std::string ret;
    ret.reserve(N_Depth);
    for (std::size_t i = 0; i < N_Depth; ++i) _vl_cvt_byte_to_n(ret, from[i]);
    return ret;
}

// Return queue from an unpacked array
template <typename T, std::size_t N_Depth>
inline VlQueue<T> VL_CVT_UNPACK_TO_Q(const VlUnpacked<T, N_Depth>& q) VL_PURE {
    VlQueue<T> ret;
    for (size_t i = 0; i < N_Depth; ++i) ret.push_back(q[i]);
    return ret;
}

// Return queue from a descending unpacked array, left index first
template <typename T, std::size_t N_Depth>
inline VlQueue<T> VL_CVT_UNPACK_TO_Q_REVERSED(const VlUnpacked<T, N_Depth>& q) VL_PURE {
    VlQueue<T> ret;
    for (size_t i = 0; i < N_Depth; ++i) ret.push_back(q[N_Depth - 1 - i]);
    return ret;
}

// Copy dynamic array or queue to a fixed-size unpacked array, reversing each dimension whose
// template argument is non-zero, outermost dimension is first
template <typename T_To, typename T_From>
inline void _vl_cvt_q_to_unpack(T_To& to, const T_From& from) VL_MT_SAFE {
    to = from;
}
template <int T_Reverse, int... T_Inner, typename T_To, std::size_t N_Depth, typename T_From,
          std::size_t N_MaxSize>
inline void _vl_cvt_q_to_unpack(VlUnpacked<T_To, N_Depth>& to,
                                const VlQueue<T_From, N_MaxSize>& from) VL_MT_SAFE {
    if (VL_UNLIKELY(from.size() != static_cast<int>(N_Depth))) Verilated::sizeMismatchError();
    for (std::size_t i = 0; i < N_Depth; ++i) {
        _vl_cvt_q_to_unpack<T_Inner...>(to[T_Reverse ? N_Depth - 1 - i : i],
                                        from.at(static_cast<int32_t>(i)));
    }
}
template <int T_Reverse, int... T_Inner, typename T, std::size_t N_Depth>
inline void _vl_cvt_q_to_unpack(VlUnpacked<T, N_Depth>& to,
                                const VlUnpacked<T, N_Depth>& from) VL_MT_SAFE {
    for (std::size_t i = 0; i < N_Depth; ++i) {
        _vl_cvt_q_to_unpack<T_Inner...>(to[T_Reverse ? N_Depth - 1 - i : i], from[i]);
    }
}

// Return unpacked array copied from a dynamic array or queue
template <typename T_To, int... T_Reverse, typename T_From>
inline T_To VL_CVT_Q_TO_UNPACK(const T_From& from) VL_MT_SAFE {
    T_To to;
    _vl_cvt_q_to_unpack<T_Reverse...>(to, from);
    return to;
}

template <typename T>
inline void _vl_cvt_unpack_to_unpack(T& to, const T& from) VL_MT_SAFE {
    to = from;
}
template <int T_Reverse, int... T_Inner, typename T, std::size_t N_Depth>
inline void _vl_cvt_unpack_to_unpack(VlUnpacked<T, N_Depth>& to,
                                     const VlUnpacked<T, N_Depth>& from) VL_MT_SAFE {
    for (std::size_t i = 0; i < N_Depth; ++i) {
        _vl_cvt_unpack_to_unpack<T_Inner...>(to[T_Reverse ? N_Depth - 1 - i : i], from[i]);
    }
}

// Return copy of unpacked array with elements shuffled,
// reversing each dimension whose template argument is non-zero, outermost dimension is first
template <int... T_Reverse, typename T, std::size_t N_Depth>
inline VlUnpacked<T, N_Depth>
VL_CVT_UNPACK_TO_UNPACK(const VlUnpacked<T, N_Depth>& from) VL_MT_SAFE {
    VlUnpacked<T, N_Depth> to;
    _vl_cvt_unpack_to_unpack<T_Reverse...>(to, from);
    return to;
}

// Masked match functions
template <std::size_t N_Stride>
inline IData VL_MATCHMASKED_I(int, IData lhs, WXDataInP<N_Stride> matchp) VL_PURE {
    size_t i = 0;
    while (true) {
        const IData mask = matchp[i * 2];
        const IData bits = matchp[i * 2 + 1];
        if ((mask & lhs) == bits) break;
        ++i;
    }
    return i;
}
template <std::size_t N_Stride>
inline IData VL_MATCHMASKED_Q(int, QData lhs, WXDataInP<N_Stride> matchp) VL_PURE {
    size_t i = 0;
    while (true) {
        const QData mask = VL_SET_QW(matchp + i * 4);
        const QData bits = VL_SET_QW(matchp + i * 4 + 2);
        if ((mask & lhs) == bits) break;
        ++i;
    }
    return i;
}
template <std::size_t N_StrideLeft, std::size_t N_StrideMatch>
inline IData VL_MATCHMASKED_W(int lbits, WXDataInP<N_StrideLeft> lhsp,
                              WXDataInP<N_StrideMatch> matchp) VL_MT_SAFE {
    const int iwords = VL_WORDS_I(lbits);
    size_t i = 0;
    while (true) {
        const auto maskp = matchp + (i * iwords * 2);
        const auto bitsp = matchp + (i * iwords * 2 + iwords);
        EData diff = 0;
        for (int j = 0; j < iwords; ++j) diff |= (maskp[j] & lhsp[j]) ^ bitsp[j];
        if (!diff) break;
        ++i;
    }
    return i;
}

// Return double from lhs (numeric) unsigned
double VL_ITOR_D_W(int lbits, WDataInPAny lwp) VL_PURE;
inline double VL_ITOR_D_I(int, IData lhs) VL_PURE {
    return static_cast<double>(static_cast<uint32_t>(lhs));
}
inline double VL_ITOR_D_Q(int, QData lhs) VL_PURE {
    return static_cast<double>(static_cast<uint64_t>(lhs));
}
// Return double from lhs (numeric) signed
double VL_ISTOR_D_W(int lbits, WDataInPAny lwp) VL_MT_SAFE;
inline double VL_ISTOR_D_I(int lbits, IData lhs) VL_MT_SAFE {
    if (lbits == 32) return static_cast<double>(static_cast<int32_t>(lhs));
    VlWide<VL_WQ_WORDS_E> lwp;
    VL_SET_WI(lwp.aval_mut(), lhs);
    return VL_ISTOR_D_W(lbits, lwp.aval());
}
inline double VL_ISTOR_D_Q(int lbits, QData lhs) VL_MT_SAFE {
    if (lbits == 64) return static_cast<double>(static_cast<int64_t>(lhs));
    VlWide<VL_WQ_WORDS_E> lwp;
    VL_SET_WQ(lwp.aval_mut(), lhs);
    return VL_ISTOR_D_W(lbits, lwp.aval());
}
// Return IData truncated from double (numeric)
inline IData VL_RTOI_I_D(double lhs) VL_PURE { return static_cast<int32_t>(VL_TRUNC(lhs)); }

// Sign extend such that if MSB set, we get ffff_ffff, else 0s
// (Requires clean input)
#define VL_SIGN_I(nbits, lhs) ((lhs) >> VL_BITBIT_I((nbits) - VL_UL(1)))
#define VL_SIGN_Q(nbits, lhs) ((lhs) >> VL_BITBIT_Q((nbits) - 1ULL))
#define VL_SIGN_E(nbits, lhs) ((lhs) >> VL_BITBIT_E((nbits) - VL_EUL(1)))
#define VL_SIGN_W(nbits, rwp) \
    ((rwp)[VL_BITWORD_E((nbits) - VL_EUL(1))] >> VL_BITBIT_E((nbits) - VL_EUL(1)))
#define VL_SIGNONES_E(nbits, lhs) (-(VL_SIGN_E(nbits, lhs)))

// Sign bit extended up to MSB, doesn't include unsigned portion
// Optimization bug in GCC 3.3 returns different bitmasks to later states for
inline IData VL_EXTENDSIGN_I(int lbits, IData lhs) VL_PURE {
    return (-((lhs) & (VL_UL(1) << (lbits - 1))));
}
inline QData VL_EXTENDSIGN_Q(int lbits, QData lhs) VL_PURE {
    return (-((lhs) & (1ULL << (lbits - 1))));
}

// Debugging prints
extern void _vl_debug_print_w(int lbits, WDataInPAny iwp) VL_MT_SAFE;

//=========================================================================
// Time handling

// clang-format off

#ifdef SYSTEMC_VERSION
/// Return current simulation time
// Already defined: extern sc_time sc_time_stamp();
inline uint64_t vl_time_stamp64() VL_MT_SAFE { return sc_core::sc_time_stamp().value(); }
#else  // Non-SystemC
# if !defined(VL_TIME_CONTEXT) && !defined(VL_NO_LEGACY)
#  ifdef VL_TIME_STAMP64
// vl_time_stamp64() may be optionally defined by the user to return time.
// On MSVC++ weak symbols are not supported so must be declared, or define
// VL_TIME_CONTEXT.
extern uint64_t vl_time_stamp64() VL_ATTR_WEAK VL_MT_SAFE;
#  else
// sc_time_stamp() may be optionally defined by the user to return time.
// On MSVC++ weak symbols are not supported so must be declared, or define
// VL_TIME_CONTEXT.
extern double sc_time_stamp() VL_ATTR_WEAK VL_MT_SAFE;  // Verilator 4.032 and newer
inline uint64_t vl_time_stamp64() VL_MT_SAFE {
    // clang9.0.1 requires & although we really do want the weak symbol value
    // cppcheck-suppress duplicateValueTernary
    return VL_LIKELY(&sc_time_stamp) ? static_cast<uint64_t>(sc_time_stamp()) : 0;
}
#  endif
# endif
#endif

// clang-format on

uint64_t VerilatedContext::time() const VL_MT_SAFE {
    // When using non-default context, fastest path is return time
    if (VL_LIKELY(m_s.m_time)) return m_s.m_time;
#if defined(SYSTEMC_VERSION) || (!defined(VL_TIME_CONTEXT) && !defined(VL_NO_LEGACY))
    // Zero time could mean really at zero, or using callback
    // clang9.0.1 requires & although we really do want the weak symbol value
    if (VL_LIKELY(&vl_time_stamp64)) {  // else is weak symbol that is not defined
        return vl_time_stamp64();
    }
#endif
    return 0;
}

#define VL_TIME_Q() (Verilated::threadContextp()->time())
#define VL_TIME_D() (static_cast<double>(VL_TIME_Q()))

// Time scaled from 1-per-precision into a module's time units ("Unit"-ed, not "United")
// Optimized assuming scale is always constant.
// Can't use multiply in Q flavor, as might lose precision
#define VL_TIME_ROUND(t, p) (((t) + ((p) / 2)) / (p))
#define VL_TIME_UNITED_Q(scale) VL_TIME_ROUND(VL_TIME_Q(), static_cast<QData>(scale))
#define VL_TIME_UNITED_D(scale) (VL_TIME_D() / static_cast<double>(scale))

// Return time precision as multiplier of time units
double vl_time_multiplier(int scale) VL_PURE;
// Return power of 10. e.g. returns 100 if n==2
uint64_t vl_time_pow10(int n) VL_PURE;
// Return time as string with timescale suffix
std::string vl_timescaled_double(double value, const char* format = "%0.0f%s") VL_PURE;

//=========================================================================
// Functional macros/routines
// These all take the form
//      VL_func_IW(bits, bits, op, op)
//      VL_func_WW(bits, bits, out, op, op)
// The I/W indicates if it's a integer or wide for the output and each operand.
// The bits indicate the bit width of the output and each operand.
// If wide output, a temporary storage location is specified.

//===================================================================
// SETTING OPERATORS

template <typename T_Destination>
VL_ATTR_ALWINLINE T_Destination _vl_memset_zero_w(T_Destination owp, int words) VL_MT_SAFE {
    while (words) {
        --words;
        owp[words] = 0;
    }
    return owp;
}
template <std::size_t N_Stride>
VL_ATTR_ALWINLINE WXDataOutP<N_Stride> VL_MEMSET_ZERO_W(WXDataOutP<N_Stride> owp,
                                                        int words) VL_MT_SAFE {
    return _vl_memset_zero_w(owp, words);
}
template <>
VL_ATTR_ALWINLINE WXDataOutP<1> VL_MEMSET_ZERO_W(WXDataOutP<1> owp, int words) VL_MT_SAFE {
    std::memset(owp.datap(), 0, words * sizeof(EData));
    return owp;
}
inline WDataOutPAny VL_MEMSET_ZERO_W(WDataOutPAny owp, int words) VL_MT_SAFE {
    return _vl_memset_zero_w(owp, words);
}
template <std::size_t N_Stride>
VL_ATTR_ALWINLINE WXDataOutP<N_Stride> VL_MEMSET_ONES_W(WXDataOutP<N_Stride> owp,
                                                        int words) VL_MT_SAFE {
    while (words) {
        --words;
        owp[words] = 0xffffffff;
    }
    return owp;
}
template <>
VL_ATTR_ALWINLINE WXDataOutP<1> VL_MEMSET_ONES_W(WXDataOutP<1> owp, int words) VL_MT_SAFE {
    std::memset(owp.datap(), 0xff, words * sizeof(EData));
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideIn>
VL_ATTR_ALWINLINE WXDataOutP<N_StrideOut>
VL_MEMCPY_W(WXDataOutP<N_StrideOut> owp, WXDataInP<N_StrideIn> iwp, int words) VL_MT_SAFE {
    while (words) {
        --words;
        owp[words] = iwp[words];
    }
    return owp;
}
template <>
VL_ATTR_ALWINLINE WXDataOutP<1> VL_MEMCPY_W(WXDataOutP<1> owp, WXDataInP<1> iwp,
                                            int words) VL_MT_SAFE {
    std::memcpy(owp.datap(), iwp.datap(), words * sizeof(EData));
    return owp;
}

// Output clean
// EMIT_RULE: VL_CLEAN:  oclean=clean; obits=lbits;
#define VL_CLEAN_II(obits, lbits, lhs) ((lhs) & (VL_MASK_I(obits)))
#define VL_CLEAN_QQ(obits, lbits, lhs) ((lhs) & (VL_MASK_Q(obits)))

// EMIT_RULE: VL_ASSIGNCLEAN:  oclean=clean; obits==lbits;
#define VL_ASSIGNCLEAN_W(obits, owp, lwp) VL_CLEAN_WW((obits), (owp), (lwp))
template <typename T_Destination>
inline T_Destination _vl_clean_inplace_w_impl(int obits, T_Destination owp) VL_MT_SAFE {
    const int words = VL_WORDS_I(obits);
    owp[words - 1] &= VL_MASK_E(obits);
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> _vl_clean_inplace_w(int obits, WXDataOutP<N_Stride> owp) VL_MT_SAFE {
    return _vl_clean_inplace_w_impl(obits, owp);
}
inline WDataOutPAny _vl_clean_inplace_w(int obits, WDataOutPAny owp) VL_MT_SAFE {
    return _vl_clean_inplace_w_impl(obits, owp);
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_CLEAN_WW(int obits, WXDataOutP<N_StrideOut> owp,
                                           WXDataInP<N_StrideLeft> const lwp) VL_MT_SAFE {
    const int words = VL_WORDS_I(obits);
    VL_MEMCPY_W(owp, lwp, words - 1);
    owp[words - 1] = lwp[words - 1] & VL_MASK_E(obits);
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_ZERO_W(int obits, WXDataOutP<N_Stride> owp) VL_MT_SAFE {
    return VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
}
inline WDataOutPAny VL_ZERO_W(int obits, WDataOutPAny owp) VL_MT_SAFE {
    return VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
}
template <std::size_t N_Words>
inline WXDataOutP<> VL_ZERO_W(int obits, VlWide<N_Words>& owp) VL_MT_SAFE {
    return VL_ZERO_W(obits, owp.aval_mut());
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_ALLONES_W(int obits, WXDataOutP<N_Stride> owp) VL_MT_SAFE {
    const int words = VL_WORDS_I(obits);
    VL_MEMSET_ONES_W(owp, words - 1);
    owp[words - 1] = VL_MASK_E(obits);
    return owp;
}

// EMIT_RULE: VL_ASSIGN:  oclean=rclean; obits==lbits;
// For now, we always have a clean rhs.
// Note: If a ASSIGN isn't clean, use VL_ASSIGNCLEAN instead to do the same thing.
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_ASSIGN_W(int obits, WXDataOutP<N_StrideOut> owp,
                                           WXDataInP<N_StrideLeft> const lwp) VL_MT_SAFE {
    return VL_MEMCPY_W(owp, lwp, VL_WORDS_I(obits));
}
template <std::size_t N_WordsOut, std::size_t N_WordsLeft>
inline WXDataOutP<> VL_ASSIGN_W(int obits, VlWide<N_WordsOut>& o,
                                const VlWide<N_WordsLeft>& lhs) VL_MT_SAFE {
    return VL_ASSIGN_W(obits, o.aval_mut(), lhs.aval());
}
template <std::size_t N_Words, std::size_t N_Stride>
inline WXDataOutP<> VL_ASSIGN_W(int obits, VlWide<N_Words>& o,
                                WXDataInP<N_Stride> lhs) VL_MT_SAFE {
    return VL_ASSIGN_W(obits, o.aval_mut(), lhs);
}
template <std::size_t N_Stride, std::size_t N_Words>
inline WXDataOutP<N_Stride> VL_ASSIGN_W(int obits, WXDataOutP<N_Stride> o,
                                        const VlWide<N_Words>& lhs) VL_MT_SAFE {
    return VL_ASSIGN_W(obits, o, lhs.aval());
}

// EMIT_RULE: VL_ASSIGNBIT:  rclean=clean;
inline void VL_ASSIGNBIT_II(int bit, CData& lhsr, IData rhs) VL_PURE {
    lhsr = ((lhsr & ~(VL_UL(1) << VL_BITBIT_I(bit))) | (rhs << VL_BITBIT_I(bit)));
}
inline void VL_ASSIGNBIT_II(int bit, SData& lhsr, IData rhs) VL_PURE {
    lhsr = ((lhsr & ~(VL_UL(1) << VL_BITBIT_I(bit))) | (rhs << VL_BITBIT_I(bit)));
}
inline void VL_ASSIGNBIT_II(int bit, IData& lhsr, IData rhs) VL_PURE {
    lhsr = ((lhsr & ~(VL_UL(1) << VL_BITBIT_I(bit))) | (rhs << VL_BITBIT_I(bit)));
}
inline void VL_ASSIGNBIT_QI(int bit, QData& lhsr, QData rhs) VL_PURE {
    lhsr = ((lhsr & ~(1ULL << VL_BITBIT_Q(bit))) | (static_cast<QData>(rhs) << VL_BITBIT_Q(bit)));
}
template <typename T_Destination>
inline void _vl_assignbit_wi(int bit, T_Destination owp, IData rhs) VL_MT_SAFE {
    const EData orig = owp[VL_BITWORD_E(bit)];
    owp[VL_BITWORD_E(bit)] = ((orig & ~(VL_EUL(1) << VL_BITBIT_E(bit)))
                              | (static_cast<EData>(rhs) << VL_BITBIT_E(bit)));
}
template <std::size_t N_Stride>
inline void VL_ASSIGNBIT_WI(int bit, WXDataOutP<N_Stride> owp, IData rhs) VL_MT_SAFE {
    _vl_assignbit_wi(bit, owp, rhs);
}
inline void VL_ASSIGNBIT_WI(int bit, WDataOutPAny owp, IData rhs) VL_MT_SAFE {
    _vl_assignbit_wi(bit, owp, rhs);
}
template <std::size_t N_Words>
inline void VL_ASSIGNBIT_WI(int bit, VlWide<N_Words>& owp, IData rhs) VL_MT_SAFE {
    VL_ASSIGNBIT_WI(bit, owp.aval_mut(), rhs);
}
// Alternative form that is an instruction faster when rhs is constant one.
inline void VL_ASSIGNBIT_IO(int bit, CData& lhsr) VL_PURE {
    lhsr = (lhsr | (VL_UL(1) << VL_BITBIT_I(bit)));
}
inline void VL_ASSIGNBIT_IO(int bit, SData& lhsr) VL_PURE {
    lhsr = (lhsr | (VL_UL(1) << VL_BITBIT_I(bit)));
}
inline void VL_ASSIGNBIT_IO(int bit, IData& lhsr) VL_PURE {
    lhsr = (lhsr | (VL_UL(1) << VL_BITBIT_I(bit)));
}
inline void VL_ASSIGNBIT_QO(int bit, QData& lhsr) VL_PURE {
    lhsr = (lhsr | (1ULL << VL_BITBIT_Q(bit)));
}
template <std::size_t N_Stride>
inline void VL_ASSIGNBIT_WO(int bit, WXDataOutP<N_Stride> owp) VL_MT_SAFE {
    const EData orig = owp[VL_BITWORD_E(bit)];
    owp[VL_BITWORD_E(bit)] = (orig | (VL_EUL(1) << VL_BITBIT_E(bit)));
}
template <std::size_t N_Words>
inline void VL_ASSIGNBIT_WO(int bit, VlWide<N_Words>& owp) VL_MT_SAFE {
    VL_ASSIGNBIT_WO(bit, owp.aval_mut());
}

//===================================================================
// SYSTEMC OPERATORS
// Copying verilog format to systemc integers, doubles, and bit vectors.
// Get a SystemC variable

#define VL_ASSIGN_DSD(obits, vvar, svar) \
    { (vvar) = (svar).read(); }
#define VL_ASSIGN_ISI(obits, vvar, svar) \
    { (vvar) = VL_CLEAN_II((obits), (obits), (svar).read()); }
#define VL_ASSIGN_QSQ(obits, vvar, svar) \
    { (vvar) = VL_CLEAN_QQ((obits), (obits), (svar).read()); }

#define VL_ASSIGN_ISW(obits, od, svar) \
    { (od) = ((svar).read().get_word(0)) & VL_MASK_I(obits); }
#define VL_ASSIGN_QSW(obits, od, svar) \
    { \
        (od) = ((static_cast<QData>((svar).read().get_word(1))) << VL_IDATASIZE \
                | (svar).read().get_word(0)) \
               & VL_MASK_Q(obits); \
    }
#define VL_ASSIGN_WSW(obits, owp, svar) \
    { \
        const int words = VL_WORDS_I(obits); \
        for (int i = 0; i < words; ++i) (owp)[i] = (svar).read().get_word(i); \
        (owp)[words - 1] &= VL_MASK_E(obits); \
    }

#define VL_ASSIGN_ISU(obits, vvar, svar) \
    { (vvar) = VL_CLEAN_II((obits), (obits), (svar).read().to_uint()); }
#define VL_ASSIGN_QSU(obits, vvar, svar) \
    { (vvar) = VL_CLEAN_QQ((obits), (obits), (svar).read().to_uint64()); }
#define VL_ASSIGN_ISB(obits, vvar, svar) \
    { (vvar) = VL_CLEAN_II((obits), (obits), (svar).read().to_uint()); }
#define VL_ASSIGN_QSB(obits, vvar, svar) \
    { (vvar) = VL_CLEAN_QQ((obits), (obits), (svar).read().to_uint64()); }
#define VL_ASSIGN_WSB(obits, owp, svar) \
    { \
        const int words = VL_WORDS_I(obits); \
        sc_dt::sc_biguint<(obits)> _butemp = (svar).read(); \
        uint32_t* chunkp = _butemp.get_raw(); \
        int32_t lsb = 0; \
        while (lsb < (obits) - BITS_PER_DIGIT) { \
            const uint32_t data = *chunkp; \
            ++chunkp; \
            _vl_insert_WI(owp, data, lsb + BITS_PER_DIGIT - 1, lsb); \
            lsb += BITS_PER_DIGIT; \
        } \
        if (lsb < (obits)) { \
            const uint32_t msb_data = *chunkp; \
            _vl_insert_WI(owp, msb_data, (obits) - 1, lsb); \
        } \
        (owp)[words - 1] &= VL_MASK_E(obits); \
    }

// Copying verilog format from systemc integers, doubles, and bit vectors.
// Set a SystemC variable

#define VL_ASSIGN_SDD(obits, svar, vvar) \
    { (svar).write(vvar); }
#define VL_ASSIGN_SII(obits, svar, vvar) \
    { (svar).write(vvar); }
#define VL_ASSIGN_SQQ(obits, svar, vvar) \
    { (svar).write(vvar); }

#define VL_ASSIGN_SWI(obits, svar, rd) \
    { \
        sc_dt::sc_bv<(obits)> _bvtemp; \
        _bvtemp.set_word(0, (rd)); \
        (svar).write(_bvtemp); \
    }
#define VL_ASSIGN_SWQ(obits, svar, rd) \
    { \
        sc_dt::sc_bv<(obits)> _bvtemp; \
        _bvtemp.set_word(0, static_cast<IData>(rd)); \
        _bvtemp.set_word(1, static_cast<IData>((rd) >> VL_IDATASIZE)); \
        (svar).write(_bvtemp); \
    }
#define VL_ASSIGN_SWW(obits, svar, rwp) \
    { \
        sc_dt::sc_bv<(obits)> _bvtemp; \
        for (int i = 0; i < VL_WORDS_I(obits); ++i) _bvtemp.set_word(i, (rwp)[i]); \
        (svar).write(_bvtemp); \
    }

#define VL_ASSIGN_SUI(obits, svar, rd) \
    { (svar).write(rd); }
#define VL_ASSIGN_SUQ(obits, svar, rd) \
    { (svar).write(rd); }
#define VL_ASSIGN_SBI(obits, svar, rd) \
    { (svar).write(rd); }
#define VL_ASSIGN_SBQ(obits, svar, rd) \
    { (svar).write(rd); }
#define VL_ASSIGN_SBW(obits, svar, rwp) \
    { \
        sc_dt::sc_biguint<(obits)> _butemp; \
        int32_t lsb = 0; \
        uint32_t* chunkp = _butemp.get_raw(); \
        while (lsb + BITS_PER_DIGIT < (obits)) { \
            static_assert(std::is_same<IData, EData>::value, "IData and EData mismatch"); \
            const uint32_t data \
                = VL_SEL_IWII(lsb + BITS_PER_DIGIT + 1, rwp, lsb, BITS_PER_DIGIT); \
            *chunkp = data & VL_MASK_E(BITS_PER_DIGIT); \
            ++chunkp; \
            lsb += BITS_PER_DIGIT; \
        } \
        if (lsb < (obits)) { \
            const uint32_t msb_data = VL_SEL_IWII((obits) + 1, rwp, lsb, (obits) - lsb); \
            *chunkp = msb_data & VL_MASK_E((obits) - lsb); \
        } \
        _butemp.set(0, rwp[0] & 1); /* force update the sign */ \
        (svar).write(_butemp); \
    }

//===================================================================
// Extending sizes

// CAREFUL, we're width changing, so obits!=lbits

// Right must be clean because otherwise size increase would pick up bad bits
// EMIT_RULE: VL_EXTEND:  oclean=clean; rclean==clean;
#define VL_EXTEND_II(obits, lbits, lhs) ((lhs))
#define VL_EXTEND_QI(obits, lbits, lhs) (static_cast<QData>(lhs))
#define VL_EXTEND_QQ(obits, lbits, lhs) ((lhs))

template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_EXTEND_WI(int obits, int, WXDataOutP<N_Stride> owp,
                                         IData ld) VL_MT_SAFE {
    // Note for extracts that obits != lbits
    owp[0] = ld;
    VL_MEMSET_ZERO_W(owp + 1, VL_WORDS_I(obits) - 1);
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_EXTEND_WQ(int obits, int, WXDataOutP<N_Stride> owp,
                                         QData ld) VL_MT_SAFE {
    VL_SET_WQ(owp, ld);
    VL_MEMSET_ZERO_W(owp + VL_WQ_WORDS_E, VL_WORDS_I(obits) - VL_WQ_WORDS_E);
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_EXTEND_WW(int obits, int lbits, WXDataOutP<N_StrideOut> owp,
                                            WXDataInP<N_StrideLeft> const lwp) VL_MT_SAFE {
    const int lwords = VL_WORDS_I(lbits);
    VL_PREFETCH_RD(lwp.datap());
    VL_MEMSET_ZERO_W(owp + lwords, VL_WORDS_I(obits) - lwords);
    return VL_MEMCPY_W(owp, lwp, lwords);
}

// EMIT_RULE: VL_EXTENDS:  oclean=*dirty*; obits=lbits;
// Sign extension; output dirty
inline IData VL_EXTENDS_II(int, int lbits, IData lhs) VL_PURE {
    return VL_EXTENDSIGN_I(lbits, lhs) | lhs;
}
inline QData VL_EXTENDS_QI(int, int lbits, QData lhs /*Q_as_need_extended*/) VL_PURE {
    return VL_EXTENDSIGN_Q(lbits, lhs) | lhs;
}
inline QData VL_EXTENDS_QQ(int, int lbits, QData lhs) VL_PURE {
    return VL_EXTENDSIGN_Q(lbits, lhs) | lhs;
}

template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_EXTENDS_WI(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                          IData ld) VL_MT_SAFE {
    owp[0] = ld;
    if (VL_SIGN_E(lbits, owp[0])) {
        owp[0] |= ~VL_MASK_E(lbits);
        VL_MEMSET_ONES_W(owp + 1, VL_WORDS_I(obits) - 1);
    } else {
        VL_MEMSET_ZERO_W(owp + 1, VL_WORDS_I(obits) - 1);
    }
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_EXTENDS_WQ(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                          QData ld) VL_MT_SAFE {
    VL_SET_WQ(owp, ld);
    if (VL_SIGN_E(lbits, owp[1])) {
        owp[1] |= ~VL_MASK_E(lbits);
        VL_MEMSET_ONES_W(owp + VL_WQ_WORDS_E, VL_WORDS_I(obits) - VL_WQ_WORDS_E);
    } else {
        VL_MEMSET_ZERO_W(owp + VL_WQ_WORDS_E, VL_WORDS_I(obits) - VL_WQ_WORDS_E);
    }
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_EXTENDS_WW(int obits, int lbits, WXDataOutP<N_StrideOut> owp,
                                             WXDataInP<N_StrideLeft> const lwp) VL_MT_SAFE {
    const int lwords = VL_WORDS_I(lbits);
    VL_PREFETCH_RD(lwp.datap());
    owp[lwords - 1] = lwp[lwords - 1];
    if (VL_SIGN_E(lbits, lwp[lwords - 1])) {
        owp[lwords - 1] |= ~VL_MASK_E(lbits);
        VL_MEMSET_ONES_W(owp + lwords, VL_WORDS_I(obits) - lwords);
    } else {
        VL_MEMSET_ZERO_W(owp + lwords, VL_WORDS_I(obits) - lwords);
    }
    return VL_MEMCPY_W(owp, lwp, lwords - 1);
}

//===================================================================
// REDUCTION OPERATORS

// EMIT_RULE: VL_REDAND:  oclean=clean; lclean==clean; obits=1;
#define VL_REDAND_II(lbits, lhs) ((lhs) == VL_MASK_I(lbits))
#define VL_REDAND_IQ(lbits, lhs) ((lhs) == VL_MASK_Q(lbits))
template <std::size_t N_Stride>
inline IData VL_REDAND_IW(int lbits, WXDataInP<N_Stride> const lwp) VL_PURE {
    const int words = VL_WORDS_I(lbits);
    EData combine = lwp[0];
    for (int i = 1; i < words - 1; ++i) combine &= lwp[i];
    combine &= ~VL_MASK_E(lbits) | lwp[words - 1];
    // cppcheck-suppress knownConditionTrueFalse
    return ((~combine) == 0);
}

// EMIT_RULE: VL_REDOR:  oclean=clean; lclean==clean; obits=1;
#define VL_REDOR_I(lhs) ((lhs) != 0)
#define VL_REDOR_Q(lhs) ((lhs) != 0)
template <std::size_t N_Stride>
inline IData VL_REDOR_W(int words, WXDataInP<N_Stride> const lwp) VL_PURE {
    EData equal = 0;
    for (int i = 0; i < words; ++i) equal |= lwp[i];
    return (equal != 0);
}

// EMIT_RULE: VL_REDXOR:  oclean=dirty; obits=1;
inline IData VL_REDXOR_2(IData r) VL_PURE {
    // Experiments show VL_REDXOR_2 is faster than __builtin_parityl
    r = (r ^ (r >> 1));
    return r;
}
inline IData VL_REDXOR_4(IData r) VL_PURE {
#if defined(__GNUC__) && (__GNUC__ >= 4) && !defined(VL_NO_BUILTINS)
    return VL_BUILTIN_PARITYL(r);
#else
    r = (r ^ (r >> 1));
    r = (r ^ (r >> 2));
    return r;
#endif
}
inline IData VL_REDXOR_8(IData r) VL_PURE {
#if defined(__GNUC__) && (__GNUC__ >= 4) && !defined(VL_NO_BUILTINS)
    return VL_BUILTIN_PARITYL(r);
#else
    r = (r ^ (r >> 1));
    r = (r ^ (r >> 2));
    r = (r ^ (r >> 4));
    return r;
#endif
}
inline IData VL_REDXOR_16(IData r) VL_PURE {
#if defined(__GNUC__) && (__GNUC__ >= 4) && !defined(VL_NO_BUILTINS)
    return VL_BUILTIN_PARITYL(r);
#else
    r = (r ^ (r >> 1));
    r = (r ^ (r >> 2));
    r = (r ^ (r >> 4));
    r = (r ^ (r >> 8));
    return r;
#endif
}
inline IData VL_REDXOR_32(IData r) VL_PURE {
#if defined(__GNUC__) && (__GNUC__ >= 4) && !defined(VL_NO_BUILTINS)
    return VL_BUILTIN_PARITYL(r);
#else
    r = (r ^ (r >> 1));
    r = (r ^ (r >> 2));
    r = (r ^ (r >> 4));
    r = (r ^ (r >> 8));
    r = (r ^ (r >> 16));
    return r;
#endif
}
inline IData VL_REDXOR_64(QData r) VL_PURE {
#if defined(__GNUC__) && (__GNUC__ >= 4) && !defined(VL_NO_BUILTINS)
    return VL_BUILTIN_PARITYLL(r);
#else
    r = (r ^ (r >> 1));
    r = (r ^ (r >> 2));
    r = (r ^ (r >> 4));
    r = (r ^ (r >> 8));
    r = (r ^ (r >> 16));
    r = (r ^ (r >> 32));
    return static_cast<IData>(r);
#endif
}
template <std::size_t N_Stride>
inline IData VL_REDXOR_W(int words, WXDataInP<N_Stride> const lwp) VL_PURE {
    EData r = lwp[0];
    for (int i = 1; i < words; ++i) r ^= lwp[i];
    return VL_REDXOR_32(r);
}

// EMIT_RULE: VL_COUNTONES_II:  oclean = false; lhs clean
inline IData VL_COUNTONES_I(IData lhs) VL_PURE {
#if (defined(__GNUC__) || defined(__clang__)) && !defined(VL_NO_BUILTINS)
    return static_cast<IData>(VL_BUILTIN_POPCOUNT(lhs));
#else
    IData r = lhs - ((lhs >> 1) & 033333333333) - ((lhs >> 2) & 011111111111);
    r = (r + (r >> 3)) & 030707070707;
    r = (r + (r >> 6));
    r = (r + (r >> 12) + (r >> 24)) & 077;
    return r;
#endif
}
inline IData VL_COUNTONES_Q(QData lhs) VL_PURE {
#if (defined(__GNUC__) || defined(__clang__)) && !defined(VL_NO_BUILTINS)
    return static_cast<IData>(VL_BUILTIN_POPCOUNTLL(lhs));
#else
    return VL_COUNTONES_I(static_cast<IData>(lhs)) + VL_COUNTONES_I(static_cast<IData>(lhs >> 32));
#endif
}
#define VL_COUNTONES_E VL_COUNTONES_I
template <std::size_t N_Stride>
inline IData VL_COUNTONES_W(int words, WXDataInP<N_Stride> const lwp) VL_PURE {
    EData r = 0;
    for (int i = 0; i < words; ++i) r += VL_COUNTONES_E(lwp[i]);
    return r;
}

// EMIT_RULE: VL_COUNTBITS_II:  oclean = false; lhs clean
inline IData VL_COUNTBITS_I(int lbits, IData lhs, IData ctrl0, IData ctrl1, IData ctrl2) VL_PURE {
    const int ctrlSum = (ctrl0 & 0x1) + (ctrl1 & 0x1) + (ctrl2 & 0x1);
    if (ctrlSum == 3) return VL_COUNTONES_I(lhs);
    if (ctrlSum == 0) {
        const IData mask = (lbits == 32) ? -1 : ((1 << lbits) - 1);
        return VL_COUNTONES_I(~lhs & mask);
    }
    return (lbits == 32) ? 32 : lbits;
}
inline IData VL_COUNTBITS_Q(int lbits, QData lhs, IData ctrl0, IData ctrl1, IData ctrl2) VL_PURE {
    return VL_COUNTBITS_I(32, static_cast<IData>(lhs), ctrl0, ctrl1, ctrl2)
           + VL_COUNTBITS_I(lbits - 32, static_cast<IData>(lhs >> 32), ctrl0, ctrl1, ctrl2);
}
#define VL_COUNTBITS_E VL_COUNTBITS_I
template <std::size_t N_Stride>
inline IData VL_COUNTBITS_W(int lbits, int words, WXDataInP<N_Stride> const lwp, IData ctrl0,
                            IData ctrl1, IData ctrl2) VL_MT_SAFE {
    EData r = 0;
    for (int i = 0; i < words; ++i) {
        const IData wordLbits = (i == words - 1) ? lbits - i * VL_EDATASIZE : VL_EDATASIZE;
        r += VL_COUNTBITS_E(wordLbits, lwp[i], ctrl0, ctrl1, ctrl2);
    }
    return r;
}

inline IData VL_ONEHOT_I(IData lhs) VL_PURE {
    const IData y = lhs - 1;
    return y < (lhs ^ y);
}
inline IData VL_ONEHOT_Q(QData lhs) VL_PURE {
    const QData y = lhs - 1;
    return y < (lhs ^ y);
}
template <std::size_t N_Stride>
inline IData VL_ONEHOT_W(int words, WXDataInP<N_Stride> const lwp) VL_PURE {
    EData one = 0;
    for (int i = 0; (i < words); ++i) {
        if (lwp[i]) {
            if (one) return 0;
            one = 1;
            if (lwp[i] & (lwp[i] - 1)) return 0;
        }
    }
    return one;
}

inline IData VL_ONEHOT0_I(IData lhs) VL_PURE { return ((lhs & (lhs - 1)) == 0); }
inline IData VL_ONEHOT0_Q(QData lhs) VL_PURE { return ((lhs & (lhs - 1)) == 0); }
template <std::size_t N_Stride>
inline IData VL_ONEHOT0_W(int words, WXDataInP<N_Stride> const lwp) VL_PURE {
    bool one = false;
    for (int i = 0; (i < words); ++i) {
        if (lwp[i]) {
            if (one) return 0;
            one = true;
            if (lwp[i] & (lwp[i] - 1)) return 0;
        }
    }
    return 1;
}

inline IData VL_CLOG2_I(IData lhs) VL_PURE {
    // There are faster algorithms, or fls GCC4 builtins, but rarely used
    // In C++20 there will be std::bit_width(lhs) - 1
    if (VL_UNLIKELY(!lhs)) return 0;
    --lhs;
    int shifts = 0;
    for (; lhs != 0; ++shifts) lhs = lhs >> 1;
    return shifts;
}
inline IData VL_CLOG2_Q(QData lhs) VL_PURE {
    if (VL_UNLIKELY(!lhs)) return 0;
    --lhs;
    int shifts = 0;
    for (; lhs != 0; ++shifts) lhs = lhs >> 1ULL;
    return shifts;
}
template <std::size_t N_Stride>
inline IData VL_CLOG2_W(int words, WXDataInP<N_Stride> const lwp) VL_PURE {
    const EData adjust = (VL_COUNTONES_W(words, lwp) == 1) ? 0 : 1;
    for (int i = words - 1; i >= 0; --i) {
        if (VL_UNLIKELY(lwp[i])) {  // Shorter worst case if predict not taken
            for (int bit = VL_EDATASIZE - 1; bit >= 0; --bit) {
                if (VL_UNLIKELY(VL_BITISSET_E(lwp[i], bit))) {
                    return i * VL_EDATASIZE + bit + adjust;
                }
            }
            // Can't get here - one bit must be set
        }
    }
    return 0;
}

inline IData VL_MOSTSETBITP1_I(IData lhs) VL_PURE {
    if (VL_UNLIKELY(!lhs)) return 0;  // __builtin_clz is undefined for 0
#if defined(__GNUC__) && (__GNUC__ >= 4) && !defined(VL_NO_BUILTINS)
    return VL_EDATASIZE - VL_BUILTIN_CLZ(lhs);
#else
    for (int bit = VL_EDATASIZE - 1; bit >= 0; --bit) {
        if (VL_BITISSET_E(lhs, bit)) return bit + 1;
    }
    return 0;  // LCOV_EXCL_LINE  // Can't get here - one bit must be set
#endif
}
inline IData VL_MOSTSETBITP1_Q(QData lhs) VL_PURE {
    if (VL_UNLIKELY(!lhs)) return 0;
#if defined(__GNUC__) && (__GNUC__ >= 4) && !defined(VL_NO_BUILTINS)
    return 64 - VL_BUILTIN_CLZLL(static_cast<unsigned long long>(lhs));
#else
    const IData hi = static_cast<IData>(lhs >> 32ULL);
    return hi ? (VL_EDATASIZE + VL_MOSTSETBITP1_I(hi))
              : VL_MOSTSETBITP1_I(static_cast<IData>(lhs));
#endif
}
template <typename T_Source>
inline IData _vl_mostsetbitp1_w_impl(int words, T_Source lwp) VL_PURE {
    for (int i = words - 1; i >= 0; --i) {
        // Shorter worst case if predict not taken
        if (VL_UNLIKELY(lwp[i])) return i * VL_EDATASIZE + VL_MOSTSETBITP1_I(lwp[i]);
    }
    return 0;
}
template <std::size_t N_Stride>
inline IData VL_MOSTSETBITP1_W(int words, WXDataInP<N_Stride> lwp) VL_PURE {
    return _vl_mostsetbitp1_w_impl(words, lwp);
}
inline IData VL_MOSTSETBITP1_W(int words, WDataInPAny lwp) VL_PURE {
    return _vl_mostsetbitp1_w_impl(words, lwp);
}

//===================================================================
// SIMPLE LOGICAL OPERATORS

// EMIT_RULE: VL_AND:  oclean=lclean||rclean; obits=lbits; lbits==rbits;
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_AND_W(int words, WXDataOutP<N_StrideOut> owp,
                                        WXDataInP<N_StrideLeft> const lwp,
                                        WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    for (int i = 0; (i < words); ++i) owp[i] = (lwp[i] & rwp[i]);
    return owp;
}
// EMIT_RULE: VL_OR:   oclean=lclean&&rclean; obits=lbits; lbits==rbits;
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_OR_W(int words, WXDataOutP<N_StrideOut> owp,
                                       WXDataInP<N_StrideLeft> const lwp,
                                       WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    for (int i = 0; (i < words); ++i) owp[i] = (lwp[i] | rwp[i]);
    return owp;
}
// EMIT_RULE: VL_CHANGEXOR:  oclean=1; obits=32; lbits==rbits;
template <std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline IData VL_CHANGEXOR_W(int words, WXDataInP<N_StrideLeft> const lwp,
                            WXDataInP<N_StrideRight> const rwp) VL_PURE {
    IData od = 0;
    for (int i = 0; (i < words); ++i) od |= (lwp[i] ^ rwp[i]);
    return od;
}
// EMIT_RULE: VL_XOR:  oclean=lclean&&rclean; obits=lbits; lbits==rbits;
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_XOR_W(int words, WXDataOutP<N_StrideOut> owp,
                                        WXDataInP<N_StrideLeft> const lwp,
                                        WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    for (int i = 0; (i < words); ++i) owp[i] = (lwp[i] ^ rwp[i]);
    return owp;
}
// EMIT_RULE: VL_NOT:  oclean=dirty; obits=lbits;
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_NOT_W(int words, WXDataOutP<N_StrideOut> owp,
                                        WXDataInP<N_StrideLeft> const lwp) VL_MT_SAFE {
    for (int i = 0; i < words; ++i) owp[i] = ~(lwp[i]);
    return owp;
}

//=========================================================================
// Logical comparisons

// EMIT_RULE: VL_EQ:  oclean=clean; lclean==clean; rclean==clean; obits=1; lbits==rbits;
// EMIT_RULE: VL_NEQ: oclean=clean; lclean==clean; rclean==clean; obits=1; lbits==rbits;
// EMIT_RULE: VL_LT:  oclean=clean; lclean==clean; rclean==clean; obits=1; lbits==rbits;
// EMIT_RULE: VL_GT:  oclean=clean; lclean==clean; rclean==clean; obits=1; lbits==rbits;
// EMIT_RULE: VL_GTE: oclean=clean; lclean==clean; rclean==clean; obits=1; lbits==rbits;
// EMIT_RULE: VL_LTE: oclean=clean; lclean==clean; rclean==clean; obits=1; lbits==rbits;
#define VL_NEQ_W(words, lwp, rwp) (!VL_EQ_W(words, lwp, rwp))
#define VL_NEQ_R(words, q, rwp) (!VL_EQ_R(words, q, rwp))
#define VL_LT_W(words, lwp, rwp) (_vl_cmp_w(words, lwp, rwp) < 0)
#define VL_LTE_W(words, lwp, rwp) (_vl_cmp_w(words, lwp, rwp) <= 0)
#define VL_GT_W(words, lwp, rwp) (_vl_cmp_w(words, lwp, rwp) > 0)
#define VL_GTE_W(words, lwp, rwp) (_vl_cmp_w(words, lwp, rwp) >= 0)

// Output clean, <lhs> AND <rhs> MUST BE CLEAN
template <std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline IData VL_EQ_W(int words, WXDataInP<N_StrideLeft> const lwp,
                     WXDataInP<N_StrideRight> const rwp) VL_PURE {
    EData nequal = 0;
    for (int i = 0; (i < words); ++i) nequal |= (lwp[i] ^ rwp[i]);
    return (nequal == 0);
}

template <std::size_t N_Words, std::size_t N_Stride>
inline IData VL_EQ_W(int words, WXDataInP<N_Stride> const rwp,
                     const VlQueue<VlWide<N_Words>>& q) VL_PURE {
    return VL_EQ_R(words, q, rwp);
}

template <typename T, std::size_t N_Stride>
inline IData VL_EQ_W(int words, WXDataInP<N_Stride> const rwp, VlQueue<T> q) VL_PURE {
    return VL_EQ_R(words, q, rwp);
}

template <typename T, std::size_t N_Stride>
inline IData VL_EQ_R(int words, VlQueue<T> q, WXDataInP<N_Stride> const rwp) VL_PURE {
    EData nequal = 0;
    const int wordsInQ = q.size() * sizeof(T) / sizeof(IData) - 1;
    if (wordsInQ + 1 != words) return false;
    if (sizeof(T) == 1) {
        IData temp = 0;
        for (int i = 0; (i < wordsInQ + 1); ++i) {
            temp |= static_cast<EData>(q.at((wordsInQ - i) * sizeof(IData) + 3));
            temp |= static_cast<EData>(q.at((wordsInQ - i) * sizeof(IData) + 2)) << 8;
            temp |= static_cast<EData>(q.at((wordsInQ - i) * sizeof(IData) + 1)) << 16;
            temp |= static_cast<EData>(q.at((wordsInQ - i) * sizeof(IData))) << 24;
            nequal |= (temp ^ rwp[i]);
            temp = 0;
        }
    } else if (sizeof(T) == 2) {
        IData temp = 0;
        for (int i = 0; (i < wordsInQ + 1); ++i) {
            temp |= q.at((wordsInQ - i) * sizeof(SData) + 1);
            temp |= q.at((wordsInQ - i) * sizeof(SData)) << 16;
            nequal |= (temp ^ rwp[i]);
            temp = 0;
        }
    } else if (sizeof(T) == 4) {
        for (int i = 0; (i < wordsInQ + 1); ++i) { nequal |= (q.at(wordsInQ - i) ^ rwp[i]); }
    } else if (sizeof(T) == 8) {
        int qSize = q.size() - 1;
        for (int i = 0; (i < qSize); i += 2) {
            nequal |= (static_cast<QData>(q.at(qSize - i)) >> 32 ^ rwp[i + 1]);
            nequal |= (static_cast<QData>(q.at(qSize - i)) ^ rwp[i]);
        }
    }
    return (nequal == 0);
}

template <std::size_t N_Words, std::size_t N_Stride>
inline IData VL_EQ_R(int words, const VlQueue<VlWide<N_Words>>& q,
                     WXDataInP<N_Stride> const rwp) VL_PURE {
    EData nequal = 0;
    if ((q.size() * N_Words) != words) { return false; }
    int count = 0;
    for (int qIndex = q.size() - 1; qIndex >= 0; qIndex--) {
        for (int wordInElement = 0; wordInElement < N_Words; wordInElement++) {
            nequal |= (q.at(qIndex).at(wordInElement) ^ rwp[count]);
            count++;
        }
    }

    return (nequal == 0);
}

// Internal usage
template <std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline int _vl_cmp_w(int words, WXDataInP<N_StrideLeft> const lwp,
                     WXDataInP<N_StrideRight> const rwp) VL_PURE {
    for (int i = words - 1; i >= 0; --i) {
        if (lwp[i] > rwp[i]) return 1;
        if (lwp[i] < rwp[i]) return -1;
    }
    return 0;  // ==
}

#define VL_LTS_IWW(lbits, lwp, rwp) (_vl_cmps_w(lbits, lwp, rwp) < 0)
#define VL_LTES_IWW(lbits, lwp, rwp) (_vl_cmps_w(lbits, lwp, rwp) <= 0)
#define VL_GTS_IWW(lbits, lwp, rwp) (_vl_cmps_w(lbits, lwp, rwp) > 0)
#define VL_GTES_IWW(lbits, lwp, rwp) (_vl_cmps_w(lbits, lwp, rwp) >= 0)

inline IData VL_GTS_III(int lbits, IData lhs, IData rhs) VL_PURE {
    // For lbits==32, this becomes just a single instruction, otherwise ~5.
    // GCC 3.3.4 sign extension bugs on AMD64 architecture force us to use quad logic
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);  // Q for gcc
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);  // Q for gcc
    return lhs_signed > rhs_signed;
}
inline IData VL_GTS_IQQ(int lbits, QData lhs, QData rhs) VL_PURE {
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);
    return lhs_signed > rhs_signed;
}

inline IData VL_GTES_III(int lbits, IData lhs, IData rhs) VL_PURE {
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);  // Q for gcc
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);  // Q for gcc
    return lhs_signed >= rhs_signed;
}
inline IData VL_GTES_IQQ(int lbits, QData lhs, QData rhs) VL_PURE {
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);
    return lhs_signed >= rhs_signed;
}

inline IData VL_LTS_III(int lbits, IData lhs, IData rhs) VL_PURE {
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);  // Q for gcc
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);  // Q for gcc
    return lhs_signed < rhs_signed;
}
inline IData VL_LTS_IQQ(int lbits, QData lhs, QData rhs) VL_PURE {
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);
    return lhs_signed < rhs_signed;
}

inline IData VL_LTES_III(int lbits, IData lhs, IData rhs) VL_PURE {
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);  // Q for gcc
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);  // Q for gcc
    return lhs_signed <= rhs_signed;
}
inline IData VL_LTES_IQQ(int lbits, QData lhs, QData rhs) VL_PURE {
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);
    return lhs_signed <= rhs_signed;
}

template <std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline int _vl_cmps_w(int lbits, WXDataInP<N_StrideLeft> const lwp,
                      WXDataInP<N_StrideRight> const rwp) VL_PURE {
    const int words = VL_WORDS_I(lbits);
    int i = words - 1;
    // We need to flip sense if negative comparison
    const EData lsign = VL_SIGN_E(lbits, lwp[i]);
    const EData rsign = VL_SIGN_E(lbits, rwp[i]);
    if (!lsign && rsign) return 1;  // + > -
    if (lsign && !rsign) return -1;  // - < +
    for (; i >= 0; --i) {
        if (lwp[i] > rwp[i]) return 1;
        if (lwp[i] < rwp[i]) return -1;
    }
    return 0;  // ==
}

//=========================================================================
// Expressions

// Output NOT clean
template <typename T_Destination, typename T_Source>
inline T_Destination _vl_negate_w(int words, T_Destination owp, T_Source lwp) VL_MT_SAFE {
    EData carry = 1;
    for (int i = 0; i < words; ++i) {
        owp[i] = ~lwp[i] + carry;
        carry = (owp[i] < ~lwp[i]);
    }
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_NEGATE_W(int words, WXDataOutP<N_StrideOut> owp,
                                           WXDataInP<N_StrideLeft> lwp) VL_MT_SAFE {
    return _vl_negate_w(words, owp, lwp);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_NEGATE_W(int words, WXDataOutP<N_Stride> owp,
                                        WDataInPAny lwp) VL_MT_SAFE {
    return _vl_negate_w(words, owp, lwp);
}
template <std::size_t N_Stride>
inline void VL_NEGATE_INPLACE_W(int words, WXDataOutP<N_Stride> owp_lwp) VL_MT_SAFE {
    EData carry = 1;
    for (int i = 0; i < words; ++i) {
        const EData word = ~owp_lwp[i] + carry;
        carry = (word < ~owp_lwp[i]);
        owp_lwp[i] = word;
    }
}

// EMIT_RULE: VL_MUL:    oclean=dirty; lclean==clean; rclean==clean;
// EMIT_RULE: VL_DIV:    oclean=dirty; lclean==clean; rclean==clean;
// EMIT_RULE: VL_MODDIV: oclean=dirty; lclean==clean; rclean==clean;
inline IData VL_DIV_III(int /*lbits*/, IData lhs, IData rhs) { return (rhs == 0) ? 0 : lhs / rhs; }
inline QData VL_DIV_QQQ(int /*lbits*/, QData lhs, QData rhs) { return (rhs == 0) ? 0 : lhs / rhs; }
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> _vl_moddiv_w_return(int lbits, WXDataOutP<N_Stride> owp,
                                                WDataInPAny lwp, WDataInPAny rwp,
                                                bool is_modulus) VL_MT_SAFE {
    _vl_moddiv_w(lbits, owp, lwp, rwp, is_modulus);
    return owp;
}
template <std::size_t N_Words>
inline WXDataOutP<> _vl_moddiv_w_return(int lbits, VlWide<N_Words>& owp, WDataInPAny lwp,
                                        WDataInPAny rwp, bool is_modulus) VL_MT_SAFE {
    const WXDataOutP<> outwp = owp.aval_mut();
    _vl_moddiv_w(lbits, outwp, lwp, rwp, is_modulus);
    return outwp;
}
#define VL_DIV_WWW(lbits, owp, lwp, rwp) (_vl_moddiv_w_return(lbits, owp, lwp, rwp, 0))
inline IData VL_MODDIV_III(int /*lbits*/, IData lhs, IData rhs) {
    return (rhs == 0) ? 0 : lhs % rhs;
}
inline QData VL_MODDIV_QQQ(int /*lbits*/, QData lhs, QData rhs) {
    return (rhs == 0) ? 0 : lhs % rhs;
}
#define VL_MODDIV_WWW(lbits, owp, lwp, rwp) (_vl_moddiv_w_return(lbits, owp, lwp, rwp, 1))

template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_ADD_W(int words, WXDataOutP<N_StrideOut> owp,
                                        WXDataInP<N_StrideLeft> const lwp,
                                        WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    QData carry = 0;
    for (int i = 0; i < words; ++i) {
        carry = carry + static_cast<QData>(lwp[i]) + static_cast<QData>(rwp[i]);
        owp[i] = (carry & 0xffffffffULL);
        carry = (carry >> 32ULL) & 0xffffffffULL;
    }
    // Last output word is dirty
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_SUB_W(int words, WXDataOutP<N_StrideOut> owp,
                                        WXDataInP<N_StrideLeft> const lwp,
                                        WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    QData carry = 0;
    for (int i = 0; i < words; ++i) {
        carry = (carry + static_cast<QData>(lwp[i])
                 + static_cast<QData>(static_cast<IData>(~rwp[i])));
        if (i == 0) ++carry;  // Negation of rwp
        owp[i] = (carry & 0xffffffffULL);
        carry = (carry >> 32ULL) & 0xffffffffULL;
    }
    // Last output word is dirty
    return owp;
}

template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_MUL_W(int words, WXDataOutP<N_StrideOut> owp,
                                        WXDataInP<N_StrideLeft> const lwp,
                                        WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    for (int i = 0; i < words; ++i) owp[i] = 0;
    for (int lword = 0; lword < words; ++lword) {
        for (int rword = 0; rword < words; ++rword) {
            QData mul = static_cast<QData>(lwp[lword]) * static_cast<QData>(rwp[rword]);
            for (int qword = lword + rword; qword < words; ++qword) {
                mul += static_cast<QData>(owp[qword]);
                owp[qword] = (mul & 0xffffffffULL);
                mul = (mul >> 32ULL) & 0xffffffffULL;
            }
        }
    }
    // Last output word is dirty
    return owp;
}
inline IData VL_MULS_III(int lbits, IData lhs, IData rhs) VL_PURE {
    const int32_t lhs_signed = VL_EXTENDS_II(32, lbits, lhs);
    const int32_t rhs_signed = VL_EXTENDS_II(32, lbits, rhs);
    // Signed int overflow is undefined behavior, so cast to unsigned first.
    return static_cast<uint32_t>(lhs_signed) * static_cast<uint32_t>(rhs_signed);
}
inline QData VL_MULS_QQQ(int lbits, QData lhs, QData rhs) VL_PURE {
    const int64_t lhs_signed = VL_EXTENDS_QQ(64, lbits, lhs);
    const int64_t rhs_signed = VL_EXTENDS_QQ(64, lbits, rhs);
    // Signed int overflow is undefined behavior, so cast to unsigned first.
    return static_cast<uint64_t>(lhs_signed) * static_cast<uint64_t>(rhs_signed);
}

template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_MULS_WWW(int lbits, WXDataOutP<N_StrideOut> owp,
                                           WXDataInP<N_StrideLeft> lwp,
                                           WXDataInP<N_StrideRight> rwp) VL_MT_SAFE {
    const int words = VL_WORDS_I(lbits);
    VL_DEBUG_IFDEF(assert(words <= VL_MULS_MAX_WORDS););
    VlWide<VL_MULS_MAX_WORDS> lwstore;
    VlWide<VL_MULS_MAX_WORDS> rwstore;
    const EData lneg = VL_SIGN_E(lbits, lwp[words - 1]);
    if (lneg) {  // Negate lhs
        VL_NEGATE_W(words, lwstore.aval_mut(), lwp);
        lwstore[words - 1] &= VL_MASK_E(lbits);  // Clean it
        lwp = lwstore;
    }
    const EData rneg = VL_SIGN_E(lbits, rwp[words - 1]);
    if (rneg) {  // Negate rhs
        VL_NEGATE_W(words, rwstore.aval_mut(), rwp);
        rwstore[words - 1] &= VL_MASK_E(lbits);  // Clean it
        rwp = rwstore;
    }
    VL_MUL_W(words, owp, lwp, rwp);
    owp[words - 1] &= VL_MASK_E(
        lbits);  // Clean.  Note it's ok for the multiply to overflow into the sign bit
    if ((lneg ^ rneg) & 1) {  // Negate output (not using NEGATE, as owp==lwp)
        QData carry = 0;
        for (int i = 0; i < words; ++i) {
            carry = carry + static_cast<QData>(static_cast<IData>(~owp[i]));
            if (i == 0) ++carry;  // Negation of temp2
            owp[i] = (carry & 0xffffffffULL);
            carry = (carry >> 32ULL) & 0xffffffffULL;
        }
        // Not needed: owp[words-1] |= 1<<VL_BITBIT_E(lbits-1);  // Set sign bit
    }
    // Last output word is dirty
    return owp;
}

inline IData VL_DIVS_III(int lbits, IData lhs, IData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs == 0)) return 0;
    // -MAX / -1 cannot be represented in twos complement, and will cause SIGFPE
    if (VL_UNLIKELY(lhs == 0x80000000 && rhs == 0xffffffff)) return lhs;
    const int32_t lhs_signed = VL_EXTENDS_II(VL_IDATASIZE, lbits, lhs);
    const int32_t rhs_signed = VL_EXTENDS_II(VL_IDATASIZE, lbits, rhs);
    return lhs_signed / rhs_signed;
}
inline QData VL_DIVS_QQQ(int lbits, QData lhs, QData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs == 0)) return 0;
    // -MAX / -1 cannot be represented in twos complement, and will cause SIGFPE
    if (VL_UNLIKELY(lhs == 0x8000000000000000ULL && rhs == 0xffffffffffffffffULL)) return lhs;
    const int64_t lhs_signed = VL_EXTENDS_QQ(VL_QUADSIZE, lbits, lhs);
    const int64_t rhs_signed = VL_EXTENDS_QQ(VL_QUADSIZE, lbits, rhs);
    return lhs_signed / rhs_signed;
}
inline IData VL_MODDIVS_III(int lbits, IData lhs, IData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs == 0)) return 0;
    if (VL_UNLIKELY(lhs == 0x80000000 && rhs == 0xffffffff)) return 0;
    const int32_t lhs_signed = VL_EXTENDS_II(VL_IDATASIZE, lbits, lhs);
    const int32_t rhs_signed = VL_EXTENDS_II(VL_IDATASIZE, lbits, rhs);
    return lhs_signed % rhs_signed;
}
inline QData VL_MODDIVS_QQQ(int lbits, QData lhs, QData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs == 0)) return 0;
    if (VL_UNLIKELY(lhs == 0x8000000000000000ULL && rhs == 0xffffffffffffffffULL)) return 0;
    const int64_t lhs_signed = VL_EXTENDS_QQ(VL_QUADSIZE, lbits, lhs);
    const int64_t rhs_signed = VL_EXTENDS_QQ(VL_QUADSIZE, lbits, rhs);
    return lhs_signed % rhs_signed;
}

template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_DIVS_WWW(int lbits, WXDataOutP<N_StrideOut> owp,
                                           WXDataInP<N_StrideLeft> lwp,
                                           WXDataInP<N_StrideRight> rwp) VL_MT_SAFE {
    const int lwords = VL_WORDS_I(lbits);
    const EData lsign = VL_SIGN_E(lbits, lwp[lwords - 1]);
    const EData rsign = VL_SIGN_E(lbits, rwp[lwords - 1]);
    VL_DEBUG_IFDEF(assert(lwords <= VL_MULS_MAX_WORDS););
    VlWide<VL_MULS_MAX_WORDS> lwstore;
    VlWide<VL_MULS_MAX_WORDS> rwstore;
    if (lsign) lwp = _vl_clean_inplace_w(lbits, VL_NEGATE_W(lwords, lwstore.aval_mut(), lwp));
    if (rsign) rwp = _vl_clean_inplace_w(lbits, VL_NEGATE_W(lwords, rwstore.aval_mut(), rwp));
    if ((lsign && !rsign) || (!lsign && rsign)) {
        VlWide<VL_MULS_MAX_WORDS> qNoSign;
        VL_DIV_WWW(lbits, qNoSign.aval_mut(), lwp, rwp);
        _vl_clean_inplace_w(lbits, VL_NEGATE_W(lwords, owp, qNoSign.aval()));
        return owp;
    }
    return VL_DIV_WWW(lbits, owp, lwp, rwp);
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_MODDIVS_WWW(int lbits, WXDataOutP<N_StrideOut> owp,
                                              WXDataInP<N_StrideLeft> lwp,
                                              WXDataInP<N_StrideRight> rwp) VL_MT_SAFE {
    const int lwords = VL_WORDS_I(lbits);
    const EData lsign = VL_SIGN_E(lbits, lwp[lwords - 1]);
    const EData rsign = VL_SIGN_E(lbits, rwp[lwords - 1]);
    VL_DEBUG_IFDEF(assert(lwords <= VL_MULS_MAX_WORDS););
    VlWide<VL_MULS_MAX_WORDS> lwstore;
    VlWide<VL_MULS_MAX_WORDS> rwstore;
    if (lsign) lwp = _vl_clean_inplace_w(lbits, VL_NEGATE_W(lwords, lwstore.aval_mut(), lwp));
    if (rsign) rwp = _vl_clean_inplace_w(lbits, VL_NEGATE_W(lwords, rwstore.aval_mut(), rwp));
    if (lsign) {  // Only dividend sign matters for modulus
        VlWide<VL_MULS_MAX_WORDS> qNoSign;
        VL_MODDIV_WWW(lbits, qNoSign.aval_mut(), lwp, rwp);
        _vl_clean_inplace_w(lbits, VL_NEGATE_W(lwords, owp, qNoSign.aval()));
        return owp;
    }
    return VL_MODDIV_WWW(lbits, owp, lwp, rwp);
}

#define VL_POW_IIQ(obits, lbits, rbits, lhs, rhs) VL_POW_QQQ(obits, lbits, rbits, lhs, rhs)
#define VL_POW_IIW(obits, lbits, rbits, lhs, rwp) VL_POW_QQW(obits, lbits, rbits, lhs, rwp)
#define VL_POW_QQI(obits, lbits, rbits, lhs, rhs) VL_POW_QQQ(obits, lbits, rbits, lhs, rhs)
#define VL_POW_WWI(obits, lbits, rbits, owp, lwp, rhs) \
    VL_POW_WWQ(obits, lbits, rbits, owp, lwp, rhs)

inline IData VL_POW_III(int, int, int rbits, IData lhs, IData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs == 0)) return 1;
    if (VL_UNLIKELY(lhs == 0)) return 0;
    IData power = lhs;
    IData out = 1;
    for (int i = 0; i < rbits; ++i) {
        if (i > 0) power = power * power;
        if (rhs & (1ULL << i)) out *= power;
    }
    return out;
}
inline QData VL_POW_QQQ(int, int, int rbits, QData lhs, QData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs == 0)) return 1;
    if (VL_UNLIKELY(lhs == 0)) return 0;
    QData power = lhs;
    QData out = 1ULL;
    for (int i = 0; i < rbits; ++i) {
        if (i > 0) power = power * power;
        if (rhs & (1ULL << i)) out *= power;
    }
    return out;
}
WXDataOutP<> VL_POW_WWW(int obits, int, int rbits, WXDataOutP<> owp, WXDataInP<> const lwp,
                        WXDataInP<> const rwp) VL_MT_SAFE;
WXDataOutP<> VL_POW_WWQ(int obits, int, int rbits, WXDataOutP<> owp, WXDataInP<> const lwp,
                        QData rhs) VL_MT_SAFE;
QData VL_POW_QQW(int obits, int, int rbits, QData lhs, WXDataInP<> const rwp) VL_MT_SAFE;
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_POW_WWW(int obits, int lbits, int rbits,
                                          WXDataOutP<N_StrideOut> owp, WXDataInP<N_StrideLeft> lwp,
                                          WXDataInP<N_StrideRight> rwp) VL_MT_SAFE {
    // obits==lbits, rbits can be different
    const int owords = VL_WORDS_I(obits);
    VL_DEBUG_IFDEF(assert(owords <= VL_MULS_MAX_WORDS););
    owp[0] = 1;
    for (int i = 1; i < owords; ++i) owp[i] = 0;
    VlWide<VL_MULS_MAX_WORDS> powstore;
    VlWide<VL_MULS_MAX_WORDS> lastpowstore;
    VlWide<VL_MULS_MAX_WORDS> lastoutstore;
    VL_ASSIGN_W(obits, powstore.aval_mut(), lwp);
    for (int bit = 0; bit < rbits; ++bit) {
        if (bit > 0) {
            VL_ASSIGN_W(obits, lastpowstore.aval_mut(), powstore.aval());
            VL_MUL_W(owords, powstore.aval_mut(), lastpowstore.aval(), lastpowstore.aval());
        }
        if (VL_BITISSET_W(rwp, bit)) {
            VL_ASSIGN_W(obits, lastoutstore.aval_mut(), WXDataInP<N_StrideOut>{owp});
            VL_MUL_W(owords, owp, lastoutstore.aval(), powstore.aval());
        }
    }
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_POW_WWQ(int obits, int lbits, int rbits,
                                          WXDataOutP<N_StrideOut> owp, WXDataInP<N_StrideLeft> lwp,
                                          QData rhs) VL_MT_SAFE {
    VlWide<VL_WQ_WORDS_E> rhsw;
    VL_SET_WQ(rhsw.aval_mut(), rhs);
    return VL_POW_WWW(obits, lbits, rbits, owp, lwp, rhsw.aval());
}
template <std::size_t N_Stride>
inline QData VL_POW_QQW(int obits, int lbits, int rbits, QData lhs,
                        WXDataInP<N_Stride> rwp) VL_MT_SAFE {
    const int rwords = VL_WORDS_I(rbits);
    EData rnz = rwp[0];
    for (int w = 1; w < rwords; ++w) rnz |= rwp[w];
    if (!rnz) return 1;
    if (VL_UNLIKELY(lhs == 0)) return 0;
    QData power = lhs;
    QData result = 1ULL;
    for (int bit = 0; bit < rbits; ++bit) {
        if (bit > 0) power = power * power;
        if (VL_BITISSET_W(rwp, bit)) result *= power;
    }
    return result;
}

#define VL_POWSS_IIQ(obits, lbits, rbits, lhs, rhs, lsign, rsign) \
    VL_POWSS_QQQ(obits, lbits, rbits, lhs, rhs, lsign, rsign)
#define VL_POWSS_IIQ(obits, lbits, rbits, lhs, rhs, lsign, rsign) \
    VL_POWSS_QQQ(obits, lbits, rbits, lhs, rhs, lsign, rsign)
#define VL_POWSS_IIW(obits, lbits, rbits, lhs, rwp, lsign, rsign) \
    VL_POWSS_QQW(obits, lbits, rbits, lhs, rwp, lsign, rsign)
#define VL_POWSS_QQI(obits, lbits, rbits, lhs, rhs, lsign, rsign) \
    VL_POWSS_QQQ(obits, lbits, rbits, lhs, rhs, lsign, rsign)
#define VL_POWSS_WWI(obits, lbits, rbits, owp, lwp, rhs, lsign, rsign) \
    VL_POWSS_WWQ(obits, lbits, rbits, owp, lwp, rhs, lsign, rsign)

inline IData VL_POWSS_III(int obits, int, int rbits, IData lhs, IData rhs, bool lsign,
                          bool rsign) VL_MT_SAFE {
    if (VL_UNLIKELY(rhs == 0)) return 1;
    if (rsign && VL_SIGN_I(rbits, rhs)) {
        if (lhs == 0) {
            return 0;  // "X"
        }
        if (lhs == 1) { return 1; }
        if (lsign && lhs == VL_MASK_I(obits)) {  // -1
            if (rhs & 1) return VL_MASK_I(obits);  // -1^odd=-1
            return 1;  // -1^even=1
        }
        return 0;
    }
    return VL_POW_III(obits, rbits, rbits, lhs, rhs);
}
inline QData VL_POWSS_QQQ(int obits, int, int rbits, QData lhs, QData rhs, bool lsign,
                          bool rsign) VL_MT_SAFE {
    if (VL_UNLIKELY(rhs == 0)) return 1;
    if (rsign && VL_SIGN_Q(rbits, rhs)) {
        if (lhs == 0) return 0;  // "X"

        if (lhs == 1) return 1;
        if (lsign && lhs == VL_MASK_Q(obits)) {  // -1
            if (rhs & 1) return VL_MASK_Q(obits);  // -1^odd=-1
            return 1;  // -1^even=1
        }
        return 0;
    }
    return VL_POW_QQQ(obits, rbits, rbits, lhs, rhs);
}
WXDataOutP<> VL_POWSS_WWW(int obits, int, int rbits, WXDataOutP<> owp, WXDataInP<> const lwp,
                          WXDataInP<> const rwp, bool lsign, bool rsign) VL_MT_SAFE;
WXDataOutP<> VL_POWSS_WWQ(int obits, int, int rbits, WXDataOutP<> owp, WXDataInP<> const lwp,
                          QData rhs, bool lsign, bool rsign) VL_MT_SAFE;
QData VL_POWSS_QQW(int obits, int, int rbits, QData lhs, WXDataInP<> const rwp, bool lsign,
                   bool rsign) VL_MT_SAFE;
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut>
VL_POWSS_WWW(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
             WXDataInP<N_StrideLeft> lwp, WXDataInP<N_StrideRight> rwp, bool lsign,
             bool rsign) VL_MT_SAFE {
    // obits==lbits, rbits can be different
    if (rsign && VL_SIGN_W(rbits, rwp)) {
        const int words = VL_WORDS_I(obits);
        VL_ZERO_W(obits, owp);
        EData lor = 0;
        for (int i = 1; i < (words - 1); ++i) lor |= lwp[i];
        lor |= ((lwp[words - 1] == VL_MASK_E(rbits)) ? ~VL_EUL(0) : 0);
        if (lor == 0 && lwp[0] == 0) return owp;
        if (lor == 0 && lwp[0] == 1) {
            owp[0] = 1;
            return owp;
        }
        if (lsign && lor == ~VL_EUL(0) && lwp[0] == ~VL_EUL(0)) {
            if (rwp[0] & 1) return VL_ALLONES_W(obits, owp);
            owp[0] = 1;
            return owp;
        }
        return owp;
    }
    return VL_POW_WWW(obits, lbits, rbits, owp, lwp, rwp);
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut>
VL_POWSS_WWQ(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
             WXDataInP<N_StrideLeft> lwp, QData rhs, bool lsign, bool rsign) VL_MT_SAFE {
    VlWide<VL_WQ_WORDS_E> rhsw;
    VL_SET_WQ(rhsw.aval_mut(), rhs);
    return VL_POWSS_WWW(obits, lbits, rbits, owp, lwp, rhsw.aval(), lsign, rsign);
}
template <std::size_t N_Stride>
inline QData VL_POWSS_QQW(int obits, int lbits, int rbits, QData lhs, WXDataInP<N_Stride> rwp,
                          bool lsign, bool rsign) VL_MT_SAFE {
    if (rsign && VL_SIGN_W(rbits, rwp)) {
        if (lhs == 0) return 0;
        if (lhs == 1) return 1;
        if (lsign && lhs == VL_MASK_Q(obits)) {
            if (rwp[0] & 1) return VL_MASK_Q(obits);
            return 1;
        }
        return 0;
    }
    return VL_POW_QQW(obits, lbits, rbits, lhs, rwp);
}

//===================================================================
// Concat/replication

// INTERNAL: Stuff LHS bit 0++ into OUTPUT at specified offset
// ld may be "dirty", output is clean
inline void _vl_insert_II(CData& lhsr, IData ld, int hbit, int lbit, int rbits) VL_PURE {
    const IData cleanmask = VL_MASK_I(rbits);
    const IData insmask = (VL_MASK_I(hbit - lbit + 1)) << lbit;
    lhsr = (lhsr & ~insmask) | ((ld << lbit) & (insmask & cleanmask));
}
inline void _vl_insert_II(SData& lhsr, IData ld, int hbit, int lbit, int rbits) VL_PURE {
    const IData cleanmask = VL_MASK_I(rbits);
    const IData insmask = (VL_MASK_I(hbit - lbit + 1)) << lbit;
    lhsr = (lhsr & ~insmask) | ((ld << lbit) & (insmask & cleanmask));
}
inline void _vl_insert_II(IData& lhsr, IData ld, int hbit, int lbit, int rbits) VL_PURE {
    const IData cleanmask = VL_MASK_I(rbits);
    const IData insmask = (VL_MASK_I(hbit - lbit + 1)) << lbit;
    lhsr = (lhsr & ~insmask) | ((ld << lbit) & (insmask & cleanmask));
}
inline void _vl_insert_QQ(QData& lhsr, QData ld, int hbit, int lbit, int rbits) VL_PURE {
    const QData cleanmask = VL_MASK_Q(rbits);
    const QData insmask = (VL_MASK_Q(hbit - lbit + 1)) << lbit;
    lhsr = (lhsr & ~insmask) | ((ld << lbit) & (insmask & cleanmask));
}
template <std::size_t N_Stride>
inline void _vl_insert_WI(WXDataOutP<N_Stride> iowp, IData ld, int hbit, int lbit,
                          int rbits = 0) VL_MT_SAFE {
    // Insert value ld into iowp at bit slice [hbit:lbit]. iowp is rbits wide.
    const int hoffset = VL_BITBIT_E(hbit);
    const int loffset = VL_BITBIT_E(lbit);
    const int roffset = VL_BITBIT_E(rbits);
    const int hword = VL_BITWORD_E(hbit);
    const int lword = VL_BITWORD_E(lbit);
    const int rword = VL_BITWORD_E(rbits);
    const EData cleanmask = hword == rword ? VL_MASK_E(roffset) : VL_MASK_E(0);

    if (hoffset == VL_SIZEBITS_E && loffset == 0) {
        // Fast and common case, word based insertion
        iowp[lword] = ld & cleanmask;
    } else {
        const EData lde = static_cast<EData>(ld);
        if (hword == lword) {  // know < EData bits because above checks it
            // Assignment is contained within one word of destination
            const EData insmask = (VL_MASK_E(hoffset - loffset + 1)) << loffset;
            iowp[lword] = (iowp[lword] & ~insmask) | ((lde << loffset) & (insmask & cleanmask));
        } else {
            // Assignment crosses a word boundary in destination
            const EData hinsmask = (VL_MASK_E(hoffset - 0 + 1)) << 0;
            const EData linsmask = (VL_MASK_E((VL_EDATASIZE - 1) - loffset + 1)) << loffset;
            const int nbitsonright = VL_EDATASIZE - loffset;  // bits that end up in lword
            iowp[lword] = (iowp[lword] & ~linsmask) | ((lde << loffset) & linsmask);
            // Prevent unsafe write where lword was final writable location and hword is
            // out-of-bounds.  rbits==0 means the caller guarantees bounds.
            if (VL_LIKELY(!(rbits && hword >= VL_WORDS_I(rbits)))) {
                iowp[hword]
                    = (iowp[hword] & ~hinsmask) | ((lde >> nbitsonright) & (hinsmask & cleanmask));
            }
        }
    }
}
template <std::size_t N_Words>
inline void _vl_insert_WI(VlWide<N_Words>& iowp, IData ld, int hbit, int lbit,
                          int rbits = 0) VL_MT_SAFE {
    _vl_insert_WI(iowp.aval_mut(), ld, hbit, lbit, rbits);
}

// Copy bits from lwp[hbit:lbit] to low bits of lhsr. rbits is real width of lshr
template <std::size_t N_Stride>
inline void _vl_insert_IW(IData& lhsr, WXDataInP<N_Stride> const lwp, int hbit, int lbit,
                          int rbits = 0) VL_MT_SAFE {
    const int hoffset = VL_BITBIT_E(hbit);
    const int loffset = VL_BITBIT_E(lbit);
    const int hword = VL_BITWORD_E(hbit);
    const int lword = VL_BITWORD_E(lbit);
    const IData cleanmask = VL_MASK_I(rbits);
    if (hword == lword) {
        const IData insmask = (VL_MASK_I(hoffset - loffset + 1));
        lhsr = (lhsr & ~insmask) | ((lwp[lword] >> loffset) & (insmask & cleanmask));
    } else {
        const int nbitsonright = VL_IDATASIZE - loffset;  // bits that filled by lword
        const IData hinsmask = (VL_MASK_E(hoffset - 0 + 1)) << nbitsonright;
        const IData linsmask = VL_MASK_E(VL_EDATASIZE - loffset);
        lhsr = (lhsr & ~linsmask) | ((lwp[lword] >> loffset) & (linsmask & cleanmask));
        lhsr = (lhsr & ~hinsmask) | ((lwp[hword] << nbitsonright) & (hinsmask & cleanmask));
    }
}

// INTERNAL: Stuff large LHS bit 0++ into OUTPUT at specified offset
// lwp may be "dirty"
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline void _vl_insert_WW(WXDataOutP<N_StrideOut> iowp, WXDataInP<N_StrideLeft> const lwp,
                          int hbit, int lbit, int rbits = 0) VL_MT_SAFE {
    const int hoffset = VL_BITBIT_E(hbit);
    const int loffset = VL_BITBIT_E(lbit);
    const int roffset = VL_BITBIT_E(rbits);
    const int lword = VL_BITWORD_E(lbit);
    const int hword = VL_BITWORD_E(hbit);
    const int rword = VL_BITWORD_E(rbits);
    const int words = VL_WORDS_I(hbit - lbit + 1);
    // Cleaning mask, only applied to top word of the assignment.  Is a no-op
    // if we don't assign to the top word of the destination.
    const EData cleanmask = hword == rword ? VL_MASK_E(roffset) : VL_MASK_E(0);

    if (hoffset == VL_SIZEBITS_E && loffset == 0) {
        // Fast and common case, word based insertion
        for (int i = 0; i < (words - 1); ++i) iowp[lword + i] = lwp[i];
        iowp[hword] = lwp[words - 1] & cleanmask;
    } else if (loffset == 0) {
        // Non-32bit, but nicely aligned, so stuff all but the last word
        for (int i = 0; i < (words - 1); ++i) iowp[lword + i] = lwp[i];
        // Know it's not a full word as above fast case handled it
        const EData hinsmask = (VL_MASK_E(hoffset - 0 + 1));
        iowp[hword] = (iowp[hword] & ~hinsmask) | (lwp[words - 1] & (hinsmask & cleanmask));
    } else {
        const EData hinsmask = (VL_MASK_E(hoffset - 0 + 1)) << 0;
        const EData linsmask = (VL_MASK_E((VL_EDATASIZE - 1) - loffset + 1)) << loffset;
        const int nbitsonright
            = VL_EDATASIZE - loffset;  // bits that end up in lword (know loffset!=0)
        // Middle words
        for (int i = 0; i < words; ++i) {
            {  // Lower word
                const int oword = lword + i;
                const EData d = lwp[i] << loffset;
                const EData od = (iowp[oword] & ~linsmask) | (d & linsmask);
                if (oword == hword) {
                    iowp[oword] = (iowp[oword] & ~hinsmask) | (od & (hinsmask & cleanmask));
                } else {
                    iowp[oword] = od;
                }
            }
            {  // Upper word
                const int oword = lword + i + 1;
                if (oword <= hword) {
                    const EData d = lwp[i] >> nbitsonright;
                    const EData od = (d & ~linsmask) | (iowp[oword] & linsmask);
                    if (oword == hword) {
                        iowp[oword] = (iowp[oword] & ~hinsmask) | (od & (hinsmask & cleanmask));
                    } else {
                        iowp[oword] = od;
                    }
                }
            }
        }
    }
}
template <std::size_t N_Stride, std::size_t N_Words>
inline void _vl_insert_WW(WXDataOutP<N_Stride> iowp, const VlWide<N_Words>& lwp, int hbit,
                          int lbit, int rbits = 0) VL_MT_SAFE {
    _vl_insert_WW(iowp, lwp.aval(), hbit, lbit, rbits);
}
template <std::size_t N_Words, std::size_t N_Stride>
inline void _vl_insert_WW(VlWide<N_Words>& iowp, WXDataInP<N_Stride> lwp, int hbit, int lbit,
                          int rbits = 0) VL_MT_SAFE {
    _vl_insert_WW(iowp.aval_mut(), lwp, hbit, lbit, rbits);
}
template <std::size_t N_WordsOut, std::size_t N_WordsLeft>
inline void _vl_insert_WW(VlWide<N_WordsOut>& iowp, const VlWide<N_WordsLeft>& lwp, int hbit,
                          int lbit, int rbits = 0) VL_MT_SAFE {
    _vl_insert_WW(iowp.aval_mut(), lwp.aval(), hbit, lbit, rbits);
}

template <std::size_t N_Stride>
inline void _vl_insert_WQ(WXDataOutP<N_Stride> iowp, QData ld, int hbit, int lbit,
                          int rbits = 0) VL_MT_SAFE {
    VlWide<VL_WQ_WORDS_E> lwp;
    VL_SET_WQ(lwp.aval_mut(), ld);
    _vl_insert_WW(iowp, lwp.aval(), hbit, lbit, rbits);
}

// EMIT_RULE: VL_REPLICATE:  oclean=clean>width32, dirty<=width32; lclean=clean; rclean==clean;
// RHS MUST BE CLEAN CONSTANT.
#define VL_REPLICATE_IOI(lbits, ld, rep) (-(ld))  // Iff lbits==1
#define VL_REPLICATE_QOI(lbits, ld, rep) (-(static_cast<QData>(ld)))  // Iff lbits==1

inline IData VL_REPLICATE_III(int lbits, IData ld, IData rep) VL_PURE {
    IData returndata = ld;
    for (unsigned i = 1; i < rep; ++i) {
        returndata = returndata << lbits;
        returndata |= ld;
    }
    return returndata;
}
inline QData VL_REPLICATE_QII(int lbits, IData ld, IData rep) VL_PURE {
    QData returndata = ld;
    for (unsigned i = 1; i < rep; ++i) {
        returndata = returndata << lbits;
        returndata |= static_cast<QData>(ld);
    }
    return returndata;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_REPLICATE_WII(int lbits, WXDataOutP<N_Stride> owp, IData ld,
                                             IData rep) VL_MT_SAFE {
    owp[0] = ld;
    // Zeroing all words isn't strictly needed but allows compiler to know
    // it does not need to preserve data in word(s) not being written
    for (unsigned i = 1; i < VL_WORDS_I(static_cast<unsigned>(lbits) * rep); ++i) owp[i] = 0;
    for (unsigned i = 1; i < rep; ++i) {
        _vl_insert_WI(owp, ld, i * lbits + lbits - 1, i * lbits);
    }
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_REPLICATE_WQI(int lbits, WXDataOutP<N_Stride> owp, QData ld,
                                             IData rep) VL_MT_SAFE {
    VL_SET_WQ(owp, ld);
    // Zeroing all words isn't strictly needed but allows compiler to know
    // it does not need to preserve data in word(s) not being written
    for (unsigned i = 2; i < VL_WORDS_I(static_cast<unsigned>(lbits) * rep); ++i) owp[i] = 0;
    for (unsigned i = 1; i < rep; ++i) {
        _vl_insert_WQ(owp, ld, i * lbits + lbits - 1, i * lbits);
    }
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_REPLICATE_WWI(int lbits, WXDataOutP<N_StrideOut> owp,
                                                WXDataInP<N_StrideLeft> const lwp,
                                                IData rep) VL_MT_SAFE {
    for (unsigned i = 0; i < VL_WORDS_I(static_cast<unsigned>(lbits)); ++i) owp[i] = lwp[i];
    // Zeroing all words isn't strictly needed but allows compiler to know
    // it does not need to preserve data in word(s) not being written
    for (unsigned i = VL_WORDS_I(static_cast<unsigned>(lbits));
         i < VL_WORDS_I(static_cast<unsigned>(lbits * rep)); ++i)
        owp[i] = 0;
    for (unsigned i = 1; i < rep; ++i) {
        _vl_insert_WW(owp, lwp, i * lbits + lbits - 1, i * lbits);
    }
    return owp;
}

// Left stream operator. Output will always be clean. LHS and RHS must be clean.
// Special "fast" versions for slice sizes that are a power of 2. These use
// shifts and masks to execute faster than the slower for-loop approach where a
// subset of bits is copied in during each iteration.
inline IData VL_STREAML_FAST_III(int lbits, IData ld, IData rd_log2) VL_PURE {
    // Pre-shift bits in most-significant slice:
    //
    // If lbits is not a multiple of the slice size (i.e., lbits % rd != 0),
    // then we end up with a "gap" in our reversed result. For example, if we
    // have a 5-bit Verilog signal (lbits=5) in an 8-bit C data type:
    //
    //   ld = ---43210
    //
    // (where numbers are the Verilog signal bit numbers and '-' is an unused bit).
    // Executing the switch statement below with a slice size of two (rd=2,
    // rd_log2=1) produces:
    //
    //   ret = 1032-400
    //
    // Pre-shifting the bits in the most-significant slice allows us to avoid
    // this gap in the shuffled data:
    //
    //   ld_adjusted = --4-3210
    //   ret = 10324---
    IData ret = ld;
    if (rd_log2) {
        const uint32_t lbitsFloor = lbits & ~VL_MASK_I(rd_log2);  // max multiple of rd <= lbits
        const uint32_t lbitsRem = lbits - lbitsFloor;  // number of bits in most-sig slice (MSS)
        const IData msbMask = lbitsFloor == 32 ? 0UL : VL_MASK_I(lbitsRem) << lbitsFloor;
        ret = (ret & ~msbMask) | ((ret & msbMask) << ((VL_UL(1) << rd_log2) - lbitsRem));
    }
    switch (rd_log2) {
    case 0: ret = ((ret >> 1) & VL_UL(0x55555555)) | ((ret & VL_UL(0x55555555)) << 1);  // FALLTHRU
    case 1: ret = ((ret >> 2) & VL_UL(0x33333333)) | ((ret & VL_UL(0x33333333)) << 2);  // FALLTHRU
    case 2: ret = ((ret >> 4) & VL_UL(0x0f0f0f0f)) | ((ret & VL_UL(0x0f0f0f0f)) << 4);  // FALLTHRU
    case 3: ret = ((ret >> 8) & VL_UL(0x00ff00ff)) | ((ret & VL_UL(0x00ff00ff)) << 8);  // FALLTHRU
    case 4: ret = ((ret >> 16) | (ret << 16));  // FALLTHRU
    default:;
    }
    return ret >> (VL_IDATASIZE - lbits);
}

inline QData VL_STREAML_FAST_QQI(int lbits, QData ld, IData rd_log2) VL_PURE {
    // Pre-shift bits in most-significant slice (see comment in VL_STREAML_FAST_III)
    QData ret = ld;
    if (rd_log2) {
        const uint32_t lbitsFloor = lbits & ~VL_MASK_I(rd_log2);
        const uint32_t lbitsRem = lbits - lbitsFloor;
        const QData msbMask = lbitsFloor == 64 ? 0ULL : VL_MASK_Q(lbitsRem) << lbitsFloor;
        ret = (ret & ~msbMask) | ((ret & msbMask) << ((1ULL << rd_log2) - lbitsRem));
    }
    switch (rd_log2) {
    case 0:
        ret = (((ret >> 1) & 0x5555555555555555ULL)
               | ((ret & 0x5555555555555555ULL) << 1));  // FALLTHRU
    case 1:
        ret = (((ret >> 2) & 0x3333333333333333ULL)
               | ((ret & 0x3333333333333333ULL) << 2));  // FALLTHRU
    case 2:
        ret = (((ret >> 4) & 0x0f0f0f0f0f0f0f0fULL)
               | ((ret & 0x0f0f0f0f0f0f0f0fULL) << 4));  // FALLTHRU
    case 3:
        ret = (((ret >> 8) & 0x00ff00ff00ff00ffULL)
               | ((ret & 0x00ff00ff00ff00ffULL) << 8));  // FALLTHRU
    case 4:
        ret = (((ret >> 16) & 0x0000ffff0000ffffULL)
               | ((ret & 0x0000ffff0000ffffULL) << 16));  // FALLTHRU
    case 5: ret = ((ret >> 32) | (ret << 32));  // FALLTHRU
    default:;
    }
    return ret >> (VL_QUADSIZE - lbits);
}

template <typename T>
inline void VL_STREAML_FAST_RQI(int lbits, VlQueue<T>& q, QData ld, IData rd_log2) VL_PURE {
    const QData ret = VL_STREAML_FAST_QQI(lbits, ld, rd_log2);
    q.clear();
    const int numQData = 8 / sizeof(T);
    const bool needsMask = sizeof(T) < 8;
    for (int ii = numQData - 1; ii >= 0; ii--) {
        if VL_CONSTEXPR_CXX17 (needsMask) {
            VL_CONSTEXPR_CXX17 uint64_t mask = VL_MASK_Q(sizeof(T) * 8);
            q.push_back(static_cast<T>(ret >> (ii * sizeof(T) * 8)) & mask);
        } else {
            q.push_back(static_cast<T>(ret));
        }
    }
}

template <std::size_t N_Words>
inline void VL_STREAML_FAST_RQI(int lbits, VlQueue<VlWide<N_Words>>& q, QData ld,
                                IData rd_log2) VL_PURE {
    const QData ret = VL_STREAML_FAST_QQI(lbits, ld, rd_log2);
    q.clear();
    VlWide<N_Words> value;
    value[N_Words - 1] = static_cast<EData>(ret >> 32);
    value[N_Words - 2] = static_cast<EData>(ret);
    for (int i = N_Words - 3; i >= 0; i--) value[i] = 0;
    q.push_back(value);
}

template <typename T>
inline void VL_STREAMR_RII(int lbits, VlQueue<T>& q, IData ld, IData rd_log2) VL_PURE {
    q.clear();
    VL_CONSTEXPR_CXX17 int valueSize = sizeof(T);
    if VL_CONSTEXPR_CXX17 (valueSize < 4) {
        VL_CONSTEXPR_CXX17 int mask = VL_MASK_I(valueSize * 8);
        // Push all bytes of the 32-bit integer, MSB first (Big-Endian)
        VL_CONSTEXPR_CXX17 int qElementsPerWord = 4 / valueSize;
        for (int i = 0; i < qElementsPerWord; i++) {
            q.push_back(
                static_cast<T>(((ld >> (qElementsPerWord - i - 1) * 8 * valueSize)) & mask));
        }
    } else {
        q.push_back(static_cast<T>(ld));
    }
}

template <std::size_t N_Words>
inline void VL_STREAMR_RII(int lbits, VlQueue<VlWide<N_Words>>& q, IData ld,
                           IData rd_log2) VL_PURE {
    q.clear();
    VlWide<N_Words> value;
    VL_SET_WI(value, ld);
    q.push_back(value);
}

template <typename T>
inline void VL_STREAMR_RQI(int lbits, VlQueue<T>& q, QData ld, IData rd_log2) VL_PURE {
    q.clear();  // Empty the queue first
    // If this is a queue of bytes (unsigned char)
    if VL_CONSTEXPR_CXX17 (sizeof(T) == 1) {
        // Push all 8 bytes of the 64-bit integer, MSB first (Big-Endian)
        q.push_back(static_cast<T>((ld >> 56) & 0xFF));
        q.push_back(static_cast<T>((ld >> 48) & 0xFF));
        q.push_back(static_cast<T>((ld >> 40) & 0xFF));
        q.push_back(static_cast<T>((ld >> 32) & 0xFF));
        q.push_back(static_cast<T>((ld >> 24) & 0xFF));
        q.push_back(static_cast<T>((ld >> 16) & 0xFF));
        q.push_back(static_cast<T>((ld >> 8) & 0xFF));
        q.push_back(static_cast<T>(ld & 0xFF));
    } else {
        const int numQData = 8 / sizeof(T);
        for (int ii = numQData - 1; ii >= 0; ii--) {
            q.push_back(static_cast<T>(ld >> (ii * sizeof(T) * 8)));
        }
    }
}

template <typename T>
inline IData VL_STREAMR_IRI(int lbits, VlQueue<T>& q, IData rd_log2) VL_PURE {
    IData value = 0;  // Starts at 0. Out-of-range bits will remain 0.
    const size_t len = q.size();

    if VL_CONSTEXPR_CXX17 (sizeof(T) == 1) {  // If it is a queue of bytes
        if (len > 0) value |= static_cast<IData>(q.at(0)) << 24;
        if (len > 1) value |= static_cast<IData>(q.at(1)) << 16;
        if (len > 2) value |= static_cast<IData>(q.at(2)) << 8;
        if (len > 3) value |= static_cast<IData>(q.at(3));
    } else if VL_CONSTEXPR_CXX17 (sizeof(T) == 2) {
        if (len > 0) value |= static_cast<IData>(q.at(0)) << 16;
        if (len > 1) value |= static_cast<IData>(q.at(1));
    } else if VL_CONSTEXPR_CXX17 (sizeof(T) == 8) {
        if (len > 0) value = static_cast<IData>(q.at(0));
    } else {  // If it is a queue of larger types (e.g. ints)
        VL_CONSTEXPR_CXX17 int shiftAmt = sizeof(T) > 4 ? 32 : 0;
        if (len > 0) value = static_cast<IData>(q.at(0) >> shiftAmt);
    }

    return value;
}

template <typename T>
inline IData VL_STREAMR_QRI(int lbits, VlQueue<T>& q, IData rd_log2) VL_PURE {
    QData value = 0;
    const size_t len = q.size();

    if VL_CONSTEXPR_CXX17 (sizeof(T) == 1) {
        // Must cast to QData BEFORE shifting to prevent 32-bit overflow!
        if (len > 0) value |= static_cast<QData>(q.at(0)) << 56;
        if (len > 1) value |= static_cast<QData>(q.at(1)) << 48;
        if (len > 2) value |= static_cast<QData>(q.at(2)) << 40;
        if (len > 3) value |= static_cast<QData>(q.at(3)) << 32;
        if (len > 4) value |= static_cast<QData>(q.at(4)) << 24;
        if (len > 5) value |= static_cast<QData>(q.at(5)) << 16;
        if (len > 6) value |= static_cast<QData>(q.at(6)) << 8;
        if (len > 7) value |= static_cast<QData>(q.at(7));
    } else {
        // If it is a queue of larger types (e.g. ints/longs)
        if (len > 0) value = static_cast<QData>(q.at(0));
    }

    return value;
}

template <std::size_t N_Words>
inline void VL_STREAMR_RQI(int lbits, VlQueue<VlWide<N_Words>>& q, QData ld,
                           IData rd_log2) VL_PURE {
    q.clear();  // Empty the queue first
    VlWide<N_Words> value;
    VL_SET_WQ(value, ld);
    q.push_back(value);
}

template <typename T, std::size_t N_Stride>
inline void VL_STREAMR_RWI(int lbits, int queueBits, VlQueue<T>& q, WXDataInP<N_Stride> const lwp,
                           IData rd_log2) VL_PURE {
    q.clear();  // Empty the queue first
    if (queueBits != 8 * static_cast<int>(sizeof(T))) {
        // Elements narrower than their storage type, push MSB first
        for (int msb = lbits - 1; msb - queueBits + 1 >= 0; msb -= queueBits) {
            QData value = 0;
            for (int bit = msb; bit > msb - queueBits; --bit)
                value = (value << 1) | ((lwp[VL_BITWORD_E(bit)] >> VL_BITBIT_E(bit)) & 1);
            q.push_back(static_cast<T>(value));
        }
        return;
    }
    const int numWords = VL_BITWORD_E(lbits);
    QData qdataValue = 0;
    for (int word = numWords - 1; word >= 0; word--) {
        VL_CONSTEXPR_CXX17 int valueSize = sizeof(T);
        if VL_CONSTEXPR_CXX17 (valueSize < 4) {
            VL_CONSTEXPR_CXX17 int mask = VL_MASK_I(valueSize * 8);
            // Push all bytes of the 32-bit integer, MSB first (Big-Endian)
            VL_CONSTEXPR_CXX17 int qElementsPerWord = 4 / valueSize;
            for (int i = 0; i < qElementsPerWord; i++) {
                q.push_back(static_cast<T>(
                    ((lwp[word] >> (qElementsPerWord - i - 1) * 8 * valueSize)) & mask));
            }
        } else if VL_CONSTEXPR_CXX17 (sizeof(T) == 8) {
            const int shiftAmt = (word & 0x1) << 5;
            qdataValue |= static_cast<QData>(lwp[word]) << shiftAmt;
            if ((word & 0x1) == 0) {
                q.push_back(qdataValue);
                qdataValue = 0;
            }
        } else {
            q.push_back(static_cast<T>(lwp[word]));
        }
    }
}

template <std::size_t N_Words, std::size_t N_Stride>
inline void VL_STREAMR_RWI(int lbits, int queueBits, VlQueue<VlWide<N_Words>>& q,
                           WXDataInP<N_Stride> const lwp, IData rd_log2) VL_PURE {
    q.clear();  // Empty the queue first
    const int numWords = VL_BITWORD_E(lbits);
    VlWide<N_Words> value;
    for (int ii = 0; ii < N_Words; ii++) value.at(ii) = 0;
    for (int word = numWords - 1; word >= 0; word--) {
        value.at(word) = lwp[word];
        if ((word % N_Words) == 0) { q.push_back(value); }
    }
}

template <typename T>
inline VlQueue<T> VL_STREAMR_RRI(int lbits, const VlQueue<T> q, IData rd) VL_MT_SAFE {
    return q;
}

inline VlQueue<std::string> VL_STREAMR_NRI(int lbits, const VlQueue<std::string>& q,
                                           IData rd) VL_MT_SAFE {
    return q;
}

template <typename T_Value, typename T_Other>
inline void VL_STREAMR_RRI(int lbits, VlQueue<T_Value>& to_q, const VlQueue<T_Other>& from_q,
                           IData rd) VL_MT_SAFE {
    to_q.clear();
    VL_CONSTEXPR_CXX17 size_t otherSize = sizeof(T_Other);
    VL_CONSTEXPR_CXX17 size_t sizeOfThis = sizeof(T_Value);
    T_Value temp = 0;
    if (otherSize > sizeOfThis) {
        for (auto val : from_q) {
            for (int ii = otherSize / sizeOfThis - 1; ii >= 0; ii--) {
                temp = (static_cast<T_Value>(val >> (ii * 8 * sizeOfThis)));
                to_q.push_back(temp);
            }
        }
    } else {
        // How many of the other element fits in this element.
        size_t otherInElement = sizeOfThis / otherSize - 1;
        for (auto val : from_q) {
            // Shift the element into the correct position and merge
            temp |= (static_cast<T_Value>(val) << (otherInElement * 8 * otherSize));
            otherInElement--;
            if (otherInElement == -1) {
                to_q.push_back(temp);
                temp = 0;
                otherInElement = sizeOfThis - 1;
            }
        }
        // Push any remaining leftover elements (upper bits will remain zero-padded)
        if (otherInElement < sizeOfThis - 1) { to_q.push_back(temp); }
    }
}

template <typename T_Other, std::size_t N_Words>
inline void VL_STREAMR_RRI(int lbits, VlQueue<VlWide<N_Words>>& to_q,
                           const VlQueue<T_Other>& from_q, IData rd) VL_MT_SAFE {
    to_q.clear();

    VL_CONSTEXPR_CXX17 size_t otherSize = sizeof(T_Other);
    VL_CONSTEXPR_CXX17 size_t sizeOfThis = 4 * N_Words;
    VL_CONSTEXPR_CXX17 int numOtherInWord = 4 / otherSize;
    VlWide<N_Words> temp;
    for (int ii = 0; ii < N_Words; ii++) { temp.at(ii) = 0; }
    if VL_CONSTEXPR_CXX17 (numOtherInWord > 0) {
        size_t elementCount = sizeOfThis - 1;
        for (auto val : from_q) {
            temp.at((elementCount / numOtherInWord) % N_Words)
                |= (static_cast<EData>(val) << (elementCount * 8 * otherSize));
            elementCount--;
            // If we've collected enough elements for the target type, push and reset
            if (elementCount == -1) {
                to_q.push_back(temp);
                for (int ii = 0; ii < N_Words; ii++) { temp.at(ii) = 0; }
                elementCount = sizeOfThis - 1;
            }
        }
        // Push any remaining leftover elements (upper bits will remain zero-padded)
        if (elementCount < sizeOfThis - 1) { to_q.push_back(temp); }
    } else {  //QData
        size_t wordCount = N_Words - 1;
        for (auto val : from_q) {
            temp.at(wordCount % N_Words) = (static_cast<EData>(static_cast<QData>(val) >> 32));
            wordCount--;
            if (wordCount == -1) {
                to_q.push_back(temp);
                for (int ii = 0; ii < N_Words; ii++) { temp.at(ii) = 0; }
                wordCount = N_Words - 1;
            }
            temp.at(wordCount % N_Words) = (static_cast<EData>(val));
            wordCount--;
            if (wordCount == -1) {
                to_q.push_back(temp);
                for (int ii = 0; ii < N_Words; ii++) { temp.at(ii) = 0; }
                wordCount = N_Words - 1;
            }
        }
        // Push any remaining leftover elements (upper bits will remain zero-padded)
        if (wordCount < N_Words - 1) { to_q.push_back(temp); }
    }
}

template <typename T_Value, std::size_t N_Words>
inline void VL_STREAMR_RRI(int lbits, VlQueue<T_Value>& to_q,
                           const VlQueue<VlWide<N_Words>>& from_q, IData rd) VL_MT_SAFE {
    to_q.clear();

    VL_CONSTEXPR_CXX17 size_t sizeOfThis = sizeof(T_Value);
    T_Value temp = 0;
    for (auto val : from_q) {
        if VL_CONSTEXPR_CXX17 (sizeof(T_Value) == 8) {
            // iterate backwards because queues are msb first
            for (int wordIndex = N_Words - 1; wordIndex >= 0; wordIndex -= 2) {
                temp |= (static_cast<T_Value>(val.at(wordIndex)) << 32);
                if (wordIndex - 1 >= 0) { temp |= (static_cast<T_Value>(val.at(wordIndex - 1))); }
                to_q.push_back(temp);
                temp = 0;
            }
        } else {
            //iterate backwards because queues are msb first
            for (int wordIndex = N_Words - 1; wordIndex >= 0; wordIndex--) {
                for (int elemInWord = sizeof(EData) / sizeOfThis - 1; elemInWord >= 0;
                     elemInWord--) {
                    temp
                        = (static_cast<T_Value>(val.at(wordIndex) >> elemInWord * 8 * sizeOfThis));
                    to_q.push_back(temp);
                }
            }
        }
    }
}

// Regular "slow" streaming operators
inline IData VL_STREAML_III(int lbits, IData ld, IData rd) VL_PURE {
    IData ret = 0;
    // Slice size should never exceed the lhs width
    const IData mask = VL_MASK_I(rd);
    for (int istart = 0; istart < lbits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        ret |= ((ld >> istart) & mask) << ostart;
    }
    return ret;
}

template <typename T>
inline VlQueue<T> VL_STREAML_RRI(int lbitsIn, const VlQueue<T> q, IData rd) VL_MT_SAFE {
    // TODO this function needs to have a temp variable made in verilator and passed in.
    // dynamicly make our "temp variable"
    // lbitsIn is always 0
    VlQueue<T> out_queue;
    const int lbits = q.size() * 8 * sizeof(T);
    out_queue.renew(q.size());
    VL_CONSTEXPR_CXX17 unsigned int moduloMask = 8 * sizeof(T) - 1;
    const int ssize = (rd < static_cast<IData>(lbits)) ? rd : (static_cast<IData>(lbits));
    for (int istart = 0; istart < lbits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        for (int sbit = 0; sbit < ssize && sbit < lbits - istart; ++sbit) {

            const int qIndex = (ostart + sbit) / (8 * sizeof(T));
            const int shiftLeft = (istart + sbit) & moduloMask;
            const int shiftRight = ((ostart + sbit) & moduloMask);
            const T bit = ((q.at(qIndex)) >> shiftRight & 1) << shiftLeft;
            const int writeIndx = (istart + sbit) / (8 * sizeof(T));
            out_queue.atWrite(writeIndx) |= bit;
        }
    }

    return out_queue;
}

template <std::size_t N_Words>
inline VlQueue<VlWide<N_Words>> VL_STREAML_RRI(int lbitsIn, const VlQueue<VlWide<N_Words>> q,
                                               IData rd) VL_MT_SAFE {
    // TODO this function needs to have a temp variable.
    // dynamicly make our "temp variable"
    // lbitsIn is always zero
    const int lbits = q.size() * 8 * sizeof(IData) * N_Words;
    VL_CONSTEXPR_CXX17 int sizeOfElement = 8 * sizeof(IData) * N_Words;
    VlQueue<VlWide<N_Words>> out_queue;
    out_queue.renew(q.size());
    VL_CONSTEXPR_CXX17 unsigned int moduloMask = sizeOfElement - 1;
    const int ssize = (rd < static_cast<IData>(lbits)) ? rd : (static_cast<IData>(lbits));
    for (int istart = 0; istart < lbits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        for (int sbit = 0; sbit < ssize && sbit < lbits - istart; ++sbit) {

            const int qIndex = (ostart + sbit) / (sizeOfElement);
            const int shiftLeftTotal = (istart + sbit) & moduloMask;
            const int shiftRightTotal = ((ostart + sbit) & moduloMask);
            const int shiftRight = VL_MASK_I(shiftRightTotal);
            const int wordIn = VL_BITWORD_E(shiftRightTotal);
            const int shiftLeft = VL_MASK_I(shiftLeftTotal);
            const int wordOut = VL_BITWORD_E(shiftLeftTotal);
            const EData bit = ((q.at(qIndex).at(wordIn)) >> shiftRight & 1) << shiftLeft;
            const int writeIndx = (istart + sbit) / (sizeOfElement);
            out_queue.atWrite(writeIndx).at(wordOut) |= bit;
        }
    }

    return out_queue;
}

template <typename T>
inline void VL_STREAML_RII(int lbits, int queueBits, VlQueue<T>& q, IData ld,
                           IData rd) VL_MT_SAFE {

    IData ret = 0;
    if (lbits < queueBits) lbits = queueBits;
    // Slice size should never exceed the lhs width
    const IData mask = VL_MASK_I(rd);
    for (int istart = 0; istart < lbits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        ret |= ((ld >> istart) & mask) << ostart;
    }
    q.clear();
    VL_CONSTEXPR_CXX17 int numBitsPerQElem = sizeof(T) * 8;
    const bool needsMask = sizeof(T) < 4;
    VL_CONSTEXPR_CXX17 int elementMask = VL_MASK_I(numBitsPerQElem * needsMask);
    VL_CONSTEXPR_CXX17 int qElementPerWord = numBitsPerQElem < 32 ? 32 / numBitsPerQElem : 1;
    for (int i = 0; i < qElementPerWord; i++) {
        if VL_CONSTEXPR_CXX17 (needsMask) {
            q.push_back(static_cast<T>(((ret >> (qElementPerWord - i - 1) * numBitsPerQElem))
                                       & elementMask));
        } else {
            q.push_back(static_cast<T>((ret)));
        }
    }
}

template <std::size_t N_Words>
inline void VL_STREAML_RII(int lbits, int queueBits, VlQueue<VlWide<N_Words>>& q, IData ld,
                           IData rd) VL_MT_SAFE {
    if (lbits < queueBits) lbits = queueBits;
    IData ret = 0;
    // Slice size should never exceed the lhs width
    const IData mask = VL_MASK_I(rd);
    for (int istart = 0; istart < lbits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        ret |= ((ld >> istart) & mask) << ostart;
    }
    q.clear();
    VlWide<N_Words> value;
    value[0] = ret;
    VL_MEMSET_ZERO_W(value + 1, N_Words - 1);
    q.push_back(value);
}

inline QData VL_STREAML_QQI(int lbits, QData ld, IData rd) VL_PURE {
    QData ret = 0;
    // Slice size should never exceed the lhs width
    const QData mask = VL_MASK_Q(rd);
    for (int istart = 0; istart < lbits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        ret |= ((ld >> istart) & mask) << ostart;
    }
    return ret;
}

template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_STREAML_WWI(int lbits, WXDataOutP<N_StrideOut> owp,
                                              WXDataInP<N_StrideLeft> const lwp,
                                              IData rd) VL_MT_SAFE {
    VL_ZERO_W(lbits, owp);
    // Slice size should never exceed the lhs width
    const int ssize = (rd < static_cast<IData>(lbits)) ? rd : (static_cast<IData>(lbits));
    for (int istart = 0; istart < lbits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        for (int sbit = 0; sbit < ssize && sbit < lbits - istart; ++sbit) {
            // Extract a single bit from lwp and shift it to the correct
            // location for owp.
            const EData bit = (VL_BITRSHIFT_W(lwp, (istart + sbit)) & 1)
                              << VL_BITBIT_E(ostart + sbit);
            owp[VL_BITWORD_E(ostart + sbit)] |= bit;
        }
    }
    return owp;
}

template <typename T, std::size_t N_Stride>
inline void VL_STREAML_RWI(int lbits, int queueBits, VlQueue<T>& q, WXDataInP<N_Stride> const lwp,
                           IData rd) VL_MT_SAFE {
    const bool needsMask = sizeof(T) < 4;
    VL_CONSTEXPR_CXX17 int numBitsInT = 8 * sizeof(T);
    VL_CONSTEXPR_CXX17 int mask = VL_MASK_I(numBitsInT * needsMask);
    q.renew(lbits / numBitsInT);
    // Bits are OR-ed in below, but renew() fills with the possibly randomized default
    for (int i = 0; i < lbits / numBitsInT; ++i) q.atWrite(i) = 0;
    const int ssize = (rd < static_cast<IData>(lbits)) ? rd : (static_cast<IData>(lbits));
    for (int istart = 0; istart < lbits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        for (int sbit = 0; sbit < ssize && sbit < lbits - istart; ++sbit) {
            const EData bit = (VL_BITRSHIFT_W(lwp, (istart + sbit)) & 1)
                              << VL_BITBIT_E(ostart + sbit);
            int qIndex = istart / numBitsInT;
            if VL_CONSTEXPR_CXX17 (needsMask) {
                int elementInWord = VL_BITBIT_I(ostart + sbit) / numBitsInT;
                elementInWord *= numBitsInT;
                q.atWrite(qIndex) |= (bit >> elementInWord) & mask;
            } else if VL_CONSTEXPR_CXX17 (sizeof(T) > 4) {
                int wordInElement = VL_BITBIT_Q(ostart) > 32;
                wordInElement *= 32;
                q.atWrite(qIndex) |= static_cast<T>(bit) << wordInElement;
            } else {
                q.atWrite(qIndex) |= (bit);
            }
        }
    }
}

template <std::size_t N_Words, std::size_t N_Stride>
inline void VL_STREAML_RWI(int lbits, int queueBits, VlQueue<VlWide<N_Words>>& q,
                           WXDataInP<N_Stride> const lwp, IData rd) VL_MT_SAFE {
    VL_CONSTEXPR_CXX17 int numBitsInT = 4 * N_Words * 8;
    const int ibits = lbits;  // Padding the destination must not extend source reads
    if (lbits < queueBits) lbits = queueBits;  // If queue is larger than the rhs
    const int leftOver = (lbits % numBitsInT) > 0;
    q.renew(lbits / numBitsInT + leftOver);
    // Bits are OR-ed in below, but renew() fills with the possibly randomized default
    for (int i = 0; i < lbits / numBitsInT + leftOver; ++i) {
        for (int w = 0; w < N_Words; ++w) q.atWrite(i).at(w) = 0;
    }
    const int ssize = (rd < static_cast<IData>(lbits)) ? rd : (static_cast<IData>(lbits));
    for (int istart = 0; istart < ibits; istart += rd) {
        int ostart = lbits - rd - istart;
        ostart = ostart > 0 ? ostart : 0;
        for (int sbit = 0; sbit < ssize && sbit < ibits - istart; ++sbit) {
            const EData bit = (VL_BITRSHIFT_W(lwp, (istart + sbit)) & 1)
                              << VL_BITBIT_E(ostart + sbit);
            int qIndex = istart / numBitsInT;
            int wordInWide = VL_BITWORD_E(ostart % numBitsInT);
            q.atWrite(qIndex).at(wordInWide) |= (bit);
        }
    }
}

// The first obits bits of a queue or dynamic array of lbits wide elements, left-aligned and
// filled with zero bits on the right (IEEE 1800-2023 11.4.14, 11.4.14.3)
template <typename T_Ret, typename T_Elem>
inline T_Ret _vl_pack_r(int obits, int lbits, const VlQueue<T_Elem>& q) {
    T_Ret ret = 0;
    for (int i = 0; i < q.size() && i * lbits < obits; ++i) {
        // Lowest bit of the element in the result, negative if only its upper bits fit
        const int lsb = obits - (i + 1) * lbits;
        const QData elem = q.at(i);
        ret |= static_cast<T_Ret>(lsb >= 0 ? elem << lsb : elem >> -lsb);
    }
    return ret;
}
template <typename T_Elem, std::size_t N_Stride>
inline WXDataOutP<N_Stride> _vl_pack_w_r(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlQueue<T_Elem>& q) {
    VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
    for (int i = 0; i < q.size() && i * lbits < obits; ++i) {
        const int lsb = obits - (i + 1) * lbits;
        const QData elem = q.at(i);
        if (lsb >= 0) {
            _vl_insert_WQ(owp, elem, lsb + lbits - 1, lsb);
        } else {
            _vl_insert_WQ(owp, elem >> -lsb, lsb + lbits - 1, 0);
        }
    }
    return owp;
}

template <typename T>
inline IData VL_PACK_I_RI(int obits, int lbits, const VlQueue<T>& q) {
    return _vl_pack_r<IData>(obits, lbits, q);
}

template <typename T>
struct VlUnpackedElements final {
    static constexpr size_t count = 1;
};

template <typename T, size_t N>
struct VlUnpackedElements<VlUnpacked<T, N>> final {
    static constexpr size_t count = N * VlUnpackedElements<T>::count;
};

template <std::size_t N_Depth>
inline IData VL_PACK_I_UI(int /*obits*/, int lbits, const VlUnpacked<CData, N_Depth>& q) {
    IData ret = 0;
    for (size_t i = 0; i < N_Depth; ++i)
        ret |= static_cast<IData>(q[N_Depth - 1 - i]) << (i * lbits);
    return ret;
}

template <std::size_t N_Depth>
inline IData VL_PACK_I_UI(int /*obits*/, int lbits, const VlUnpacked<SData, N_Depth>& q) {
    IData ret = 0;
    for (size_t i = 0; i < N_Depth; ++i)
        ret |= static_cast<IData>(q[N_Depth - 1 - i]) << (i * lbits);
    return ret;
}

template <std::size_t N_Depth>
inline IData VL_PACK_I_UI(int /*obits*/, int lbits, const VlUnpacked<IData, N_Depth>& q) {
    IData ret = 0;
    for (size_t i = 0; i < N_Depth; ++i) ret |= q[N_Depth - 1 - i] << (i * lbits);
    return ret;
}

template <typename T_Sub, std::size_t N_Sub, std::size_t N_Depth>
inline IData VL_PACK_I_UI(const int obits, const int lbits,
                          const VlUnpacked<VlUnpacked<T_Sub, N_Sub>, N_Depth>& q) {
    IData ret = 0;
    const int sub_bits = VlUnpackedElements<VlUnpacked<T_Sub, N_Sub>>::count * lbits;
    for (size_t i = 0; i < N_Depth; ++i) {
        const IData sub_val = VL_PACK_I_UI(sub_bits, lbits, q[N_Depth - 1 - i]);
        ret |= sub_val << (i * sub_bits);
    }
    return ret;
}

template <typename T>
inline QData VL_PACK_Q_RI(int obits, int lbits, const VlQueue<T>& q) {
    return _vl_pack_r<QData>(obits, lbits, q);
}

template <std::size_t N_Depth>
inline QData VL_PACK_Q_UI(int /*obits*/, int lbits, const VlUnpacked<CData, N_Depth>& q) {
    QData ret = 0;
    for (size_t i = 0; i < N_Depth; ++i)
        ret |= static_cast<QData>(q[N_Depth - 1 - i]) << (i * lbits);
    return ret;
}

template <std::size_t N_Depth>
inline QData VL_PACK_Q_UI(int /*obits*/, int lbits, const VlUnpacked<SData, N_Depth>& q) {
    QData ret = 0;
    for (size_t i = 0; i < N_Depth; ++i)
        ret |= static_cast<QData>(q[N_Depth - 1 - i]) << (i * lbits);
    return ret;
}

template <std::size_t N_Depth>
inline QData VL_PACK_Q_UI(int /*obits*/, int lbits, const VlUnpacked<IData, N_Depth>& q) {
    QData ret = 0;
    for (size_t i = 0; i < N_Depth; ++i)
        ret |= static_cast<QData>(q[N_Depth - 1 - i]) << (i * lbits);
    return ret;
}

inline QData VL_PACK_Q_RQ(int obits, int lbits, const VlQueue<QData>& q) {
    return _vl_pack_r<QData>(obits, lbits, q);
}

inline IData VL_PACK_I_RQ(int obits, int lbits, const VlQueue<QData>& q) {
    return _vl_pack_r<IData>(obits, lbits, q);
}

// A wide element is wider than the result, so only the first one contributes
template <std::size_t N_Words>
inline IData VL_PACK_I_RW(int obits, int lbits, const VlQueue<VlWide<N_Words>>& q) {
    return VL_SEL_IWII(lbits, q.at(0).aval(), lbits - obits, obits) & VL_MASK_I(obits);
}

template <std::size_t N_Words>
inline QData VL_PACK_Q_RW(int obits, int lbits, const VlQueue<VlWide<N_Words>>& q) {
    return VL_SEL_QWII(lbits, q.at(0).aval(), lbits - obits, obits) & VL_MASK_Q(obits);
}

template <std::size_t N_Depth>
inline QData VL_PACK_Q_UQ(int /*obits*/, int lbits, const VlUnpacked<QData, N_Depth>& q) {
    QData ret = 0;
    for (size_t i = 0; i < N_Depth; ++i) ret |= q[N_Depth - 1 - i] << (i * lbits);
    return ret;
}

template <typename T, std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_PACK_W_RI(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlQueue<T>& q) {
    return _vl_pack_w_r(obits, lbits, owp, q);
}

template <std::size_t N_Depth, std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_PACK_W_UI(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlUnpacked<CData, N_Depth>& q) {
    VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
    for (size_t i = 0; i < N_Depth; ++i)
        _vl_insert_WI(owp, q[N_Depth - 1 - i], i * lbits + lbits - 1, i * lbits);
    return owp;
}

template <std::size_t N_Depth, std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_PACK_W_UI(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlUnpacked<SData, N_Depth>& q) {
    VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
    for (size_t i = 0; i < N_Depth; ++i)
        _vl_insert_WI(owp, q[N_Depth - 1 - i], i * lbits + lbits - 1, i * lbits);
    return owp;
}

template <std::size_t N_Depth, std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_PACK_W_UI(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlUnpacked<IData, N_Depth>& q) {
    VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
    for (size_t i = 0; i < N_Depth; ++i)
        _vl_insert_WI(owp, q[N_Depth - 1 - i], i * lbits + lbits - 1, i * lbits);
    return owp;
}

template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_PACK_W_RQ(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlQueue<QData>& q) {
    return _vl_pack_w_r(obits, lbits, owp, q);
}

template <std::size_t N_Depth, std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_PACK_W_UQ(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlUnpacked<QData, N_Depth>& q) {
    VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
    for (size_t i = 0; i < N_Depth; ++i)
        _vl_insert_WQ(owp, q[N_Depth - 1 - i], i * lbits + lbits - 1, i * lbits);
    return owp;
}

template <std::size_t N_Words, std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_PACK_W_RW(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlQueue<VlWide<N_Words>>& q) {
    VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
    for (int i = 0; i < q.size() && i * lbits < obits; ++i) {
        const int lsb = obits - (i + 1) * lbits;
        if (lsb >= 0) {
            _vl_insert_WW(owp, q.at(i).aval(), lsb + lbits - 1, lsb);
        } else {
            VlWide<N_Words> upper;
            VL_SEL_WWII(lbits + lsb, lbits, upper.aval_mut(), q.at(i).aval(), -lsb, lbits + lsb);
            _vl_insert_WW(owp, upper.aval(), lsb + lbits - 1, 0);
        }
    }
    return owp;
}

template <std::size_t N_Depth, std::size_t N_Words, std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_PACK_W_UW(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                         const VlUnpacked<VlWide<N_Words>, N_Depth>& q) {
    VL_MEMSET_ZERO_W(owp, VL_WORDS_I(obits));
    if (VL_UNLIKELY(obits < q.size() * lbits)) return owp;  // Though is illegal for q to be larger
    const int offset = obits - q.size() * lbits;
    for (size_t i = 0; i < N_Depth; ++i)
        _vl_insert_WW(owp, q[N_Depth - 1 - i], i * lbits + lbits - 1 + offset, i * lbits + offset);
    return owp;
}

// Because concats are common and wide, it's valuable to always have a clean output.
// Thus we specify inputs must be clean, so we don't need to clean the output.
// Note the bit shifts are always constants, so the adds in these constify out.
// Casts required, as args may be 8 bit entities, and need to shift to appropriate output size
#define VL_CONCAT_III(obits, lbits, rbits, ld, rd) \
    (static_cast<IData>(ld) << (rbits) | static_cast<IData>(rd))
#define VL_CONCAT_QII(obits, lbits, rbits, ld, rd) \
    (static_cast<QData>(ld) << (rbits) | static_cast<QData>(rd))
#define VL_CONCAT_QIQ(obits, lbits, rbits, ld, rd) \
    (static_cast<QData>(ld) << (rbits) | static_cast<QData>(rd))
#define VL_CONCAT_QQI(obits, lbits, rbits, ld, rd) \
    (static_cast<QData>(ld) << (rbits) | static_cast<QData>(rd))
#define VL_CONCAT_QQQ(obits, lbits, rbits, ld, rd) \
    (static_cast<QData>(ld) << (rbits) | static_cast<QData>(rd))

template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONCAT_WII(int obits, int lbits, int rbits,
                                          WXDataOutP<N_Stride> owp, IData ld,
                                          IData rd) VL_MT_SAFE {
    owp[0] = rd;
    VL_MEMSET_ZERO_W(owp + 1, VL_WORDS_I(obits) - 1);
    _vl_insert_WI(owp, ld, rbits + lbits - 1, rbits);
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut>
VL_CONCAT_WWI(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
              WXDataInP<N_StrideLeft> const lwp, IData rd) VL_MT_SAFE {
    owp[0] = rd;
    VL_MEMSET_ZERO_W(owp + 1, VL_WORDS_I(obits) - 1);
    _vl_insert_WW(owp, lwp, rbits + lbits - 1, rbits);
    return owp;
}

template <std::size_t N_StrideOut, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_CONCAT_WIW(int obits, int lbits, int rbits,
                                             WXDataOutP<N_StrideOut> owp, IData ld,
                                             WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    const int rwords = VL_WORDS_I(rbits);
    VL_MEMCPY_W(owp, rwp, rwords);
    VL_MEMSET_ZERO_W(owp + rwords, VL_WORDS_I(obits) - rwords);
    _vl_insert_WI(owp, ld, rbits + lbits - 1, rbits);
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONCAT_WIQ(int obits, int lbits, int rbits,
                                          WXDataOutP<N_Stride> owp, IData ld,
                                          QData rd) VL_MT_SAFE {
    VL_SET_WQ(owp, rd);
    VL_MEMSET_ZERO_W(owp + VL_WQ_WORDS_E, VL_WORDS_I(obits) - VL_WQ_WORDS_E);
    _vl_insert_WI(owp, ld, rbits + lbits - 1, rbits);
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONCAT_WQI(int obits, int lbits, int rbits,
                                          WXDataOutP<N_Stride> owp, QData ld,
                                          IData rd) VL_MT_SAFE {
    owp[0] = rd;
    VL_MEMSET_ZERO_W(owp + 1, VL_WORDS_I(obits) - 1);
    _vl_insert_WQ(owp, ld, rbits + lbits - 1, rbits);
    return owp;
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONCAT_WQQ(int obits, int lbits, int rbits,
                                          WXDataOutP<N_Stride> owp, QData ld,
                                          QData rd) VL_MT_SAFE {
    VL_SET_WQ(owp, rd);
    VL_MEMSET_ZERO_W(owp + VL_WQ_WORDS_E, VL_WORDS_I(obits) - VL_WQ_WORDS_E);
    _vl_insert_WQ(owp, ld, rbits + lbits - 1, rbits);
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut>
VL_CONCAT_WWQ(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
              WXDataInP<N_StrideLeft> const lwp, QData rd) VL_MT_SAFE {
    VL_SET_WQ(owp, rd);
    VL_MEMSET_ZERO_W(owp + VL_WQ_WORDS_E, VL_WORDS_I(obits) - VL_WQ_WORDS_E);
    _vl_insert_WW(owp, lwp, rbits + lbits - 1, rbits);
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut> VL_CONCAT_WQW(int obits, int lbits, int rbits,
                                             WXDataOutP<N_StrideOut> owp, QData ld,
                                             WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    const int rwords = VL_WORDS_I(rbits);
    VL_MEMCPY_W(owp, rwp, rwords);
    VL_MEMSET_ZERO_W(owp + rwords, VL_WORDS_I(obits) - rwords);
    _vl_insert_WQ(owp, ld, rbits + lbits - 1, rbits);
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut>
VL_CONCAT_WWW(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
              WXDataInP<N_StrideLeft> const lwp, WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    const int rwords = VL_WORDS_I(rbits);
    VL_MEMCPY_W(owp, rwp, rwords);
    VL_MEMSET_ZERO_W(owp + rwords, VL_WORDS_I(obits) - rwords);
    _vl_insert_WW(owp, lwp, rbits + lbits - 1, rbits);
    return owp;
}

//===================================================================
// Shifts

// Static shift, used by internal functions
// The output is the same as the input - it overlaps!
template <std::size_t N_Stride>
inline void _vl_shiftl_inplace_w(int obits, WXDataOutP<N_Stride> iowp,
                                 IData rd /*1 or 4*/) VL_MT_SAFE {
    const int words = VL_WORDS_I(obits);
    const EData linsmask = VL_MASK_E(rd);
    for (int i = words - 1; i >= 1; --i) {
        iowp[i]
            = ((iowp[i] << rd) & ~linsmask) | ((iowp[i - 1] >> (VL_EDATASIZE - rd)) & linsmask);
    }
    iowp[0] = ((iowp[0] << rd) & ~linsmask);
    iowp[VL_WORDS_I(obits) - 1] &= VL_MASK_E(obits);
}

// EMIT_RULE: VL_SHIFTL:  oclean=lclean; rclean==clean;
// Important: Unlike most other funcs, the shift might well be a computed
// expression.  Thus consider this when optimizing.  (And perhaps have 2 funcs?)
// If RHS (rd/rwp) is larger than the output, zeros (or all ones for >>>) must be returned
// (This corresponds to AstShift*Ovr Ast nodes)
inline IData VL_SHIFTL_III(int /*obits*/, int, int, IData lhs, IData rhs) VL_MT_SAFE {
    if (VL_UNLIKELY(rhs >= VL_IDATASIZE)) return 0;
    return lhs << rhs;  // Small is common so not clean return
}
inline IData VL_SHIFTL_IIQ(int obits, int, int, IData lhs, QData rhs) VL_MT_SAFE {
    if (VL_UNLIKELY(rhs >= VL_IDATASIZE)) return 0;
    return VL_CLEAN_II(obits, obits, lhs << rhs);
}
inline QData VL_SHIFTL_QQI(int /*obits*/, int, int, QData lhs, IData rhs) VL_MT_SAFE {
    if (VL_UNLIKELY(rhs >= VL_QUADSIZE)) return 0;
    return lhs << rhs;  // Small is common so not clean return
}
inline QData VL_SHIFTL_QQQ(int obits, int, int, QData lhs, QData rhs) VL_MT_SAFE {
    if (VL_UNLIKELY(rhs >= VL_QUADSIZE)) return 0;
    return VL_CLEAN_QQ(obits, obits, lhs << rhs);
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_SHIFTL_WWI(int obits, int, int, WXDataOutP<N_StrideOut> owp,
                                             WXDataInP<N_StrideLeft> const lwp,
                                             IData rd) VL_MT_SAFE {
    const int word_shift = VL_BITWORD_E(rd);
    const int bit_shift = VL_BITBIT_E(rd);
    if (rd >= static_cast<IData>(obits)) {  // rd may be huge with MSB set
        for (int i = 0; i < VL_WORDS_I(obits); ++i) owp[i] = 0;
    } else if (bit_shift == 0) {  // Aligned word shift (<<0,<<32,<<64 etc)
        for (int i = 0; i < word_shift; ++i) owp[i] = 0;
        for (int i = word_shift; i < VL_WORDS_I(obits); ++i) owp[i] = lwp[i - word_shift];
    } else {
        for (int i = 0; i < VL_WORDS_I(obits); ++i) owp[i] = 0;
        _vl_insert_WW(owp, lwp, obits - 1, rd);
    }
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut>
VL_SHIFTL_WWW(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
              WXDataInP<N_StrideLeft> const lwp, WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) {
        if (VL_UNLIKELY(rwp[i])) {  // Huge shift 1>>32 or more
            return VL_ZERO_W(obits, owp);
        }
    }
    return VL_SHIFTL_WWI(obits, lbits, 32, owp, lwp, rwp[0]);
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut>
VL_SHIFTL_WWQ(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
              WXDataInP<N_StrideLeft> const lwp, QData rd) VL_MT_SAFE {
    VlWide<VL_WQ_WORDS_E> rwp;
    VL_SET_WQ(rwp.aval_mut(), rd);
    return VL_SHIFTL_WWW(obits, lbits, rbits, owp, lwp, rwp.aval());
}
template <std::size_t N_Stride>
inline IData VL_SHIFTL_IIW(int obits, int, int rbits, IData lhs,
                           WXDataInP<N_Stride> const rwp) VL_MT_SAFE {
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) {
        if (VL_UNLIKELY(rwp[i])) {  // Huge shift 1>>32 or more
            return 0;
        }
    }
    return VL_SHIFTL_III(obits, obits, 32, lhs, rwp[0]);
}
template <std::size_t N_Stride>
inline QData VL_SHIFTL_QQW(int obits, int, int rbits, QData lhs,
                           WXDataInP<N_Stride> const rwp) VL_MT_SAFE {
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) {
        if (VL_UNLIKELY(rwp[i])) {  // Huge shift 1>>32 or more
            return 0;
        }
    }
    // Above checks rwp[1]==0 so not needed in below shift
    return VL_SHIFTL_QQI(obits, obits, 32, lhs, rwp[0]);
}

// EMIT_RULE: VL_SHIFTR:  oclean=lclean; rclean==clean;
// Important: Unlike most other funcs, the shift might well be a computed
// expression.  Thus consider this when optimizing.  (And perhaps have 2 funcs?)
inline IData VL_SHIFTR_III(int /*obits*/, int, int, IData lhs, IData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs >= VL_IDATASIZE)) return 0;
    return lhs >> rhs;
}
inline IData VL_SHIFTR_IIQ(int /*obits*/, int, int, IData lhs, QData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs >= VL_IDATASIZE)) return 0;
    return lhs >> rhs;
}
inline QData VL_SHIFTR_QQI(int /*obits*/, int, int, QData lhs, IData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs >= VL_QUADSIZE)) return 0;
    return lhs >> rhs;
}
inline QData VL_SHIFTR_QQQ(int /*obits*/, int, int, QData lhs, QData rhs) VL_PURE {
    if (VL_UNLIKELY(rhs >= VL_QUADSIZE)) return 0;
    return lhs >> rhs;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_SHIFTR_WWI(int obits, int, int, WXDataOutP<N_StrideOut> owp,
                                             WXDataInP<N_StrideLeft> const lwp,
                                             IData rd) VL_MT_SAFE {
    const int word_shift = VL_BITWORD_E(rd);  // Maybe 0
    const int bit_shift = VL_BITBIT_E(rd);
    if (rd >= static_cast<IData>(obits)) {  // rd may be huge with MSB set
        for (int i = 0; i < VL_WORDS_I(obits); ++i) owp[i] = 0;
    } else if (bit_shift == 0) {  // Aligned word shift (>>0,>>32,>>64 etc)
        const int copy_words = (VL_WORDS_I(obits) - word_shift);
        for (int i = 0; i < copy_words; ++i) owp[i] = lwp[i + word_shift];
        for (int i = copy_words; i < VL_WORDS_I(obits); ++i) owp[i] = 0;
    } else {
        const int loffset = rd & VL_SIZEBITS_E;
        const int nbitsonright = VL_EDATASIZE - loffset;  // bits that end up in lword (know
                                                          // loffset!=0) Middle words
        const int words = VL_WORDS_I(obits - rd);
        for (int i = 0; i < words; ++i) {
            owp[i] = lwp[i + word_shift] >> loffset;
            const int upperword = i + word_shift + 1;
            if (upperword < VL_WORDS_I(obits)) owp[i] |= lwp[upperword] << nbitsonright;
        }
        for (int i = words; i < VL_WORDS_I(obits); ++i) owp[i] = 0;
    }
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut>
VL_SHIFTR_WWW(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
              WXDataInP<N_StrideLeft> const lwp, WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) {
        if (VL_UNLIKELY(rwp[i])) {  // Huge shift 1>>32 or more
            return VL_ZERO_W(obits, owp);
        }
    }
    return VL_SHIFTR_WWI(obits, lbits, 32, owp, lwp, rwp[0]);
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut>
VL_SHIFTR_WWQ(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
              WXDataInP<N_StrideLeft> const lwp, QData rd) VL_MT_SAFE {
    VlWide<VL_WQ_WORDS_E> rwp;
    VL_SET_WQ(rwp.aval_mut(), rd);
    return VL_SHIFTR_WWW(obits, lbits, rbits, owp, lwp, rwp.aval());
}

template <std::size_t N_Stride>
inline IData VL_SHIFTR_IIW(int obits, int, int rbits, IData lhs,
                           WXDataInP<N_Stride> const rwp) VL_PURE {
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) {
        if (VL_UNLIKELY(rwp[i])) return 0;  // Huge shift 1>>32 or more
    }
    return VL_SHIFTR_III(obits, obits, 32, lhs, rwp[0]);
}
template <std::size_t N_Stride>
inline QData VL_SHIFTR_QQW(int obits, int, int rbits, QData lhs,
                           WXDataInP<N_Stride> const rwp) VL_PURE {
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) {
        if (VL_UNLIKELY(rwp[i])) return 0;  // Huge shift 1>>32 or more
    }
    return VL_SHIFTR_QQI(obits, obits, 32, lhs, rwp[0]);
}

// EMIT_RULE: VL_SHIFTRS:  oclean=false; lclean=clean, rclean==clean;
inline IData VL_SHIFTRS_III(int obits, int lbits, int, IData lhs, IData rhs) VL_PURE {
    // Note the C standard does not specify the >> operator as a arithmetic shift!
    // IEEE says signed if output signed, but bit position from lbits;
    // must use lbits for sign; lbits might != obits,
    // an EXTEND(SHIFTRS(...)) can became a SHIFTRS(...) within same 32/64 bit word length
    const IData sign = -(lhs >> (lbits - 1));  // ffff_ffff if negative
    if (VL_UNLIKELY(rhs >= VL_IDATASIZE)) return sign & VL_MASK_I(obits);
    const IData signext = ~(VL_MASK_I(lbits) >> rhs);  // One with bits where we've shifted "past"
    return (lhs >> rhs) | (sign & VL_CLEAN_II(obits, obits, signext));
}
inline QData VL_SHIFTRS_QQI(int obits, int lbits, int, QData lhs, IData rhs) VL_PURE {
    const QData sign = -(lhs >> (lbits - 1));
    if (VL_UNLIKELY(rhs >= VL_QUADSIZE)) return sign & VL_MASK_Q(obits);
    const QData signext = ~(VL_MASK_Q(lbits) >> rhs);
    return (lhs >> rhs) | (sign & VL_CLEAN_QQ(obits, obits, signext));
}
inline IData VL_SHIFTRS_IQI(int obits, int lbits, int rbits, QData lhs, IData rhs) VL_PURE {
    return static_cast<IData>(VL_SHIFTRS_QQI(obits, lbits, rbits, lhs, rhs));
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut>
VL_SHIFTRS_WWI(int obits, int lbits, int, WXDataOutP<N_StrideOut> owp,
               WXDataInP<N_StrideLeft> const lwp, IData rd) VL_MT_SAFE {
    const int word_shift = VL_BITWORD_E(rd);
    const int bit_shift = VL_BITBIT_E(rd);
    const int lmsw = VL_WORDS_I(obits) - 1;
    const EData sign = VL_SIGNONES_E(lbits, lwp[lmsw]);
    if (rd >= static_cast<IData>(obits)) {  // Shifting past end, sign in all of lbits
        for (int i = 0; i <= lmsw; ++i) owp[i] = sign;
        owp[lmsw] &= VL_MASK_E(lbits);
    } else if (bit_shift == 0) {  // Aligned word shift (>>0,>>32,>>64 etc)
        const int copy_words = (VL_WORDS_I(obits) - word_shift);
        for (int i = 0; i < copy_words; ++i) owp[i] = lwp[i + word_shift];
        if (copy_words >= 0) owp[copy_words - 1] |= ~VL_MASK_E(obits) & sign;
        for (int i = copy_words; i < VL_WORDS_I(obits); ++i) owp[i] = sign;
        owp[lmsw] &= VL_MASK_E(lbits);
    } else {
        const int loffset = rd & VL_SIZEBITS_E;
        const int nbitsonright
            = VL_EDATASIZE - loffset;  // bits that end up in lword (know loffset!=0)
        // Middle words
        const int words = VL_WORDS_I(obits - rd);
        for (int i = 0; i < words; ++i) {
            owp[i] = lwp[i + word_shift] >> loffset;
            const int upperword = i + word_shift + 1;
            if (upperword < VL_WORDS_I(obits)) owp[i] |= lwp[upperword] << nbitsonright;
        }
        if (words) owp[words - 1] |= sign & ~VL_MASK_E(obits - loffset);
        for (int i = words; i < VL_WORDS_I(obits); ++i) owp[i] = sign;
        owp[lmsw] &= VL_MASK_E(lbits);
    }
    return owp;
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft, std::size_t N_StrideRight>
inline WXDataOutP<N_StrideOut>
VL_SHIFTRS_WWW(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
               WXDataInP<N_StrideLeft> const lwp, WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    EData overshift = 0;  // Huge shift 1>>32 or more
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) overshift |= rwp[i];
    if (VL_UNLIKELY(overshift || rwp[0] >= static_cast<IData>(obits))) {
        const int owords = VL_WORDS_I(obits);
        if (VL_SIGN_E(lbits, lwp[owords - 1])) {
            VL_MEMSET_ONES_W(owp, owords);
            owp[owords - 1] &= VL_MASK_E(lbits);
        } else {
            VL_MEMSET_ZERO_W(owp, owords);
        }
        return owp;
    }
    return VL_SHIFTRS_WWI(obits, lbits, 32, owp, lwp, rwp[0]);
}
template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut>
VL_SHIFTRS_WWQ(int obits, int lbits, int rbits, WXDataOutP<N_StrideOut> owp,
               WXDataInP<N_StrideLeft> const lwp, QData rd) VL_MT_SAFE {
    VlWide<VL_WQ_WORDS_E> rwp;
    VL_SET_WQ(rwp.aval_mut(), rd);
    return VL_SHIFTRS_WWW(obits, lbits, rbits, owp, lwp, rwp.aval());
}
template <std::size_t N_Stride>
inline IData VL_SHIFTRS_IIW(int obits, int lbits, int rbits, IData lhs,
                            WXDataInP<N_Stride> const rwp) VL_PURE {
    EData overshift = 0;  // Huge shift 1>>32 or more
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) overshift |= rwp[i];
    if (VL_UNLIKELY(overshift || rwp[0] >= static_cast<IData>(lbits))) {
        const IData sign = -(lhs >> (lbits - 1));  // ffff_ffff if negative
        return VL_CLEAN_II(obits, obits, sign);
    }
    return VL_SHIFTRS_III(obits, lbits, 32, lhs, rwp[0]);
}
template <std::size_t N_Stride>
inline QData VL_SHIFTRS_QQW(int obits, int lbits, int rbits, QData lhs,
                            WXDataInP<N_Stride> const rwp) VL_PURE {
    EData overshift = 0;  // Huge shift 1>>32 or more
    for (int i = 1; i < VL_WORDS_I(rbits); ++i) overshift |= rwp[i];
    if (VL_UNLIKELY(overshift || rwp[0] >= static_cast<IData>(lbits))) {
        const QData sign = -(lhs >> (lbits - 1));  // ffff_ffff if negative
        return VL_CLEAN_QQ(obits, obits, sign);
    }
    return VL_SHIFTRS_QQI(obits, lbits, 32, lhs, rwp[0]);
}
inline IData VL_SHIFTRS_IIQ(int obits, int lbits, int rbits, IData lhs, QData rhs) VL_PURE {
    VlWide<VL_WQ_WORDS_E> rwp;
    VL_SET_WQ(rwp.aval_mut(), rhs);
    return VL_SHIFTRS_IIW(obits, lbits, rbits, lhs, rwp.aval());
}
inline QData VL_SHIFTRS_QQQ(int obits, int lbits, int rbits, QData lhs, QData rhs) VL_PURE {
    VlWide<VL_WQ_WORDS_E> rwp;
    VL_SET_WQ(rwp.aval_mut(), rhs);
    return VL_SHIFTRS_QQW(obits, lbits, rbits, lhs, rwp.aval());
}

//===================================================================
// Bit selection

// EMIT_RULE: VL_BITSEL:  oclean=dirty; rclean==clean;
#define VL_BITSEL_IIII(lbits, lhs, rhs) ((lhs) >> (rhs))
#define VL_BITSEL_QIII(lbits, lhs, rhs) ((lhs) >> (rhs))
#define VL_BITSEL_QQII(lbits, lhs, rhs) ((lhs) >> (rhs))
#define VL_BITSEL_IQII(lbits, lhs, rhs) (static_cast<IData>((lhs) >> (rhs)))

template <std::size_t N_Stride>
inline IData VL_BITSEL_IWII(int lbits, WXDataInP<N_Stride> const lwp, IData rd) VL_MT_SAFE {
    const int word = VL_BITWORD_E(rd);
    if (VL_UNLIKELY(rd > static_cast<IData>(lbits))) {
        return ~0;  // Spec says you can go outside the range of a array.  Don't coredump if so.
        // We return all 1's as that's more likely to find bugs (?) than 0's.
    }
    return (lwp[word] >> VL_BITBIT_E(rd));
}
template <std::size_t N_Words>
inline IData VL_BITSEL_IWII(int lbits, const VlWide<N_Words>& lwp, IData rd) VL_MT_SAFE {
    return VL_BITSEL_IWII(lbits, lwp.aval(), rd);
}

// EMIT_RULE: VL_RANGE:  oclean=lclean;  out=dirty
// <msb> & <lsb> MUST BE CLEAN (currently constant)
#define VL_SEL_IIII(lbits, lhs, lsb, width) ((lhs) >> (lsb))
#define VL_SEL_QQII(lbits, lhs, lsb, width) ((lhs) >> (lsb))
#define VL_SEL_IQII(lbits, lhs, lsb, width) (static_cast<IData>((lhs) >> (lsb)))

// #define VL_SEL_IRII(lbits, lhs, lsb, width) ((lhs) >> (lsb))
template <typename T>
inline IData VL_SEL_IRII(int lbits, const VlQueue<T>& lhs, IData lsb, IData width) VL_MT_SAFE {
    IData val = 0;
    if (sizeof(T) == 8) {
        const int offset = lhs.size() * sizeof(T) / sizeof(IData) - VL_BITWORD_E(lsb) - 1;
        const int wordIndex = VL_BITWORD_E(VL_BITBIT_Q(lsb));
        const int shiftAmt = wordIndex << 5;
        const int index = offset / 2;
        val |= static_cast<IData>(lhs.at(index) >> shiftAmt);
        return val;
    }
    const int qElemPerWord = 4 / sizeof(T);
    const int shiftAmt = qElemPerWord > 1 ? sizeof(T) * 8 : 0;
    for (int ii = 0; ii < qElemPerWord; ii++) {
        const int offset = lhs.size() * sizeof(T) / sizeof(IData) - VL_BITWORD_E(lsb) - 1;
        const int index = offset * qElemPerWord + (qElemPerWord - 1 - ii);
        val |= static_cast<IData>(lhs.at(index)) << (shiftAmt * ii);
    }
    return val;
}

template <std::size_t N_Words>
inline IData VL_SEL_IRII(int lbits, const VlQueue<VlWide<N_Words>>& lhs, IData lsb,
                         IData width) VL_MT_SAFE {
    IData val = 0;

    const int offset = lhs.size() * N_Words - VL_BITWORD_E(lsb) - 1;
    const int wordIndex = VL_BITWORD_E(lsb % (N_Words * 32));
    const int shiftAmt = VL_BITBIT_I(lsb);
    const int index = offset / N_Words;
    val = lhs.at(index).at(wordIndex) >> shiftAmt;

    return val;
}

template <std::size_t N_Stride>
inline IData VL_SEL_IWII(int lbits, WXDataInP<N_Stride> const lwp, IData lsb,
                         IData width) VL_MT_SAFE {
    const int msb = lsb + width - 1;
    if (VL_UNLIKELY(msb >= lbits)) {
        return ~0;  // Spec says you can go outside the range of a array.  Don't coredump if so.
    }
    if (VL_BITWORD_E(msb) == VL_BITWORD_E(static_cast<int>(lsb))) {
        return VL_BITRSHIFT_W(lwp, lsb);
    }
    // 32 bit extraction may span two words
    const int nbitsfromlow = VL_EDATASIZE - VL_BITBIT_E(lsb);  // bits that come from low word
    return ((lwp[VL_BITWORD_E(msb)] << nbitsfromlow) | VL_BITRSHIFT_W(lwp, lsb));
}
template <std::size_t N_Words>
inline IData VL_SEL_IWII(int lbits, const VlWide<N_Words>& lwp, IData lsb,
                         IData width) VL_MT_SAFE {
    return VL_SEL_IWII(lbits, lwp.aval(), lsb, width);
}

template <std::size_t N_Stride>
inline QData VL_SEL_QWII(int lbits, WXDataInP<N_Stride> const lwp, IData lsb,
                         IData width) VL_MT_SAFE {
    const int msb = lsb + width - 1;
    if (VL_UNLIKELY(msb > lbits)) {
        return ~0;  // Spec says you can go outside the range of a array.  Don't coredump if so.
    }
    if (VL_BITWORD_E(msb) == VL_BITWORD_E(static_cast<int>(lsb))) {
        return VL_BITRSHIFT_W(lwp, lsb);
    }
    if (VL_BITWORD_E(msb) == 1 + VL_BITWORD_E(static_cast<int>(lsb))) {
        const int nbitsfromlow = VL_EDATASIZE - VL_BITBIT_E(lsb);
        const QData hi = (lwp[VL_BITWORD_E(msb)]);
        const QData lo = VL_BITRSHIFT_W(lwp, lsb);
        return (hi << nbitsfromlow) | lo;
    }
    // 64 bit extraction may span three words
    const int nbitsfromlow = VL_EDATASIZE - VL_BITBIT_E(lsb);
    const QData hi = (lwp[VL_BITWORD_E(msb)]);
    const QData mid = (lwp[VL_BITWORD_E(lsb) + 1]);
    const QData lo = VL_BITRSHIFT_W(lwp, lsb);
    return (hi << (nbitsfromlow + VL_EDATASIZE)) | (mid << nbitsfromlow) | lo;
}

template <std::size_t N_StrideOut, std::size_t N_StrideLeft>
inline WXDataOutP<N_StrideOut> VL_SEL_WWII(int obits, int lbits, WXDataOutP<N_StrideOut> owp,
                                           WXDataInP<N_StrideLeft> const lwp, IData lsb,
                                           IData width) VL_MT_SAFE {
    const int msb = lsb + width - 1;
    const int word_shift = VL_BITWORD_E(lsb);
    if (VL_UNLIKELY(msb > lbits)) {  // Outside bounds,
        for (int i = 0; i < VL_WORDS_I(obits) - 1; ++i) owp[i] = ~0;
        owp[VL_WORDS_I(obits) - 1] = VL_MASK_E(obits);
    } else if (VL_BITBIT_E(lsb) == 0) {
        if VL_CONSTEXPR_CXX17 (N_StrideOut == 1 && N_StrideLeft == 1) {
            // Just a word extract use a memmove (should never overlap, but same speed as memcpy)
            std::memmove(owp.datap(), lwp.datap() + word_shift, VL_WORDS_I(obits) * sizeof(EData));
        } else {
            VL_MEMCPY_W(owp, lwp + word_shift, VL_WORDS_I(obits));
        }
    } else {
        // Not a _vl_insert because the bits come from any bit number and goto bit 0
        const int loffset = lsb & VL_SIZEBITS_E;
        const int nbitsfromlow = VL_EDATASIZE - loffset;  // bits that end up in lword (know
                                                          // loffset!=0) Middle words
        const int words = VL_WORDS_I(msb - lsb + 1);
        for (int i = 0; i < words; ++i) {
            owp[i] = lwp[i + word_shift] >> loffset;
            const int upperword = i + word_shift + 1;
            if (upperword <= static_cast<int>(VL_BITWORD_E(msb))) {
                owp[i] |= lwp[upperword] << nbitsfromlow;
            }
        }
        for (int i = words; i < VL_WORDS_I(obits); ++i) owp[i] = 0;
    }
    return owp;
}
template <std::size_t N_Words, std::size_t N_Stride>
inline WXDataOutP<> VL_SEL_WWII(int obits, int lbits, VlWide<N_Words>& owp,
                                WXDataInP<N_Stride> const lwp, IData lsb, IData width) VL_MT_SAFE {
    return VL_SEL_WWII(obits, lbits, owp.aval_mut(), lwp, lsb, width);
}
template <std::size_t N_Stride, std::size_t N_Words>
inline WXDataOutP<N_Stride> VL_SEL_WWII(int obits, int lbits, WXDataOutP<N_Stride> owp,
                                        const VlWide<N_Words>& lwp, IData lsb,
                                        IData width) VL_MT_SAFE {
    return VL_SEL_WWII(obits, lbits, owp, lwp.aval(), lsb, width);
}
template <std::size_t N_WordsOut, std::size_t N_WordsLeft>
inline WXDataOutP<> VL_SEL_WWII(int obits, int lbits, VlWide<N_WordsOut>& owp,
                                const VlWide<N_WordsLeft>& lwp, IData lsb,
                                IData width) VL_MT_SAFE {
    return VL_SEL_WWII(obits, lbits, owp.aval_mut(), lwp.aval(), lsb, width);
}

template <typename T>
inline VlQueue<T> VL_CLONE_Q(const VlQueue<T>& from, int lbits, int srcElementBits,
                             int dstElementBits) {
    VlQueue<T> ret;
    VL_COPY_Q(ret, from, lbits, srcElementBits, dstElementBits);
    return ret;
}

template <typename T>
inline VlQueue<T> VL_REVCLONE_Q(const VlQueue<T>& from, int lbits, int srcElementBits,
                                int dstElementBits) {
    VlQueue<T> ret;
    VL_REVCOPY_Q(ret, from, lbits, srcElementBits, dstElementBits);
    return ret;
}

// Helper function to get a bit from a queue at a specific bit index
template <typename T>
inline bool VL_GET_QUEUE_BIT(const VlQueue<T>& queue, int srcElementBits, size_t bitIndex) {
    const size_t elemIdx = bitIndex / srcElementBits;
    if (VL_UNLIKELY(elemIdx >= queue.size())) return false;

    const T element = queue.at(elemIdx);
    if (srcElementBits == 1) return element & 1;

    const size_t bitInElem = bitIndex % srcElementBits;
    const size_t actualBitPos = srcElementBits - 1 - bitInElem;
    return (element >> actualBitPos) & 1;
}

// Helper function to set a bit in the destination queue
template <typename T>
inline void VL_SET_QUEUE_BIT(VlQueue<T>& queue, int dstElementBits, size_t bitIndex, bool value) {
    if (dstElementBits == 1) {
        if (VL_UNLIKELY(bitIndex >= queue.size())) return;
        queue.atWrite(bitIndex) = value ? 1 : 0;
    } else {
        const size_t elemIdx = bitIndex / dstElementBits;
        if (VL_UNLIKELY(elemIdx >= queue.size())) return;
        const size_t bitInElem = bitIndex % dstElementBits;
        const size_t actualBitPos = dstElementBits - 1 - bitInElem;
        if (value) {
            queue.atWrite(elemIdx) |= (static_cast<T>(1) << actualBitPos);
        } else {
            queue.atWrite(elemIdx) &= ~(static_cast<T>(1) << actualBitPos);
        }
    }
}

// Helper function to get a bit from a VlWide queue at a specific bit index
template <std::size_t N_Words>
inline bool VL_GET_QUEUE_BIT(const VlQueue<VlWide<N_Words>>& queue, int srcElementBits,
                             size_t bitIndex) {
    const size_t elemIdx = bitIndex / srcElementBits;
    if (VL_UNLIKELY(elemIdx >= queue.size())) return false;

    const VlWide<N_Words>& element = queue.at(elemIdx);
    const size_t bitInElem = bitIndex % srcElementBits;
    const size_t actualBitPos = srcElementBits - 1 - bitInElem;

    return VL_BITISSET_W(element.data(), actualBitPos);
}

// Helper function to set a bit in a VlWide queue at a specific bit index
template <std::size_t N_Words>
inline void VL_SET_QUEUE_BIT(VlQueue<VlWide<N_Words>>& queue, int dstElementBits, size_t bitIndex,
                             bool value) {
    const size_t elemIdx = bitIndex / dstElementBits;
    if (VL_UNLIKELY(elemIdx >= queue.size())) return;

    const size_t bitInElem = bitIndex % dstElementBits;
    const size_t actualBitPos = dstElementBits - 1 - bitInElem;

    VlWide<N_Words>& element = queue.atWrite(elemIdx);
    if (value) {
        VL_ASSIGNBIT_WO(actualBitPos, element);
    } else {
        VL_ASSIGNBIT_WI(actualBitPos, element, 0);
    }
}

template <typename T>
inline void VL_ZERO_INIT_QUEUE_ELEM(T& elem) {
    elem = 0;
}

template <std::size_t N_Words>
inline void VL_ZERO_INIT_QUEUE_ELEM(VlWide<N_Words>& elem) {
    for (size_t j = 0; j < N_Words; ++j) { elem.at(j) = 0; }
}

// These overloads work for both VlQueue<CData> (and similar) as well
// as VlQueue<VlWide<N>>, including queues with different element types.
template <typename T>
inline void VL_COPY_Q(VlQueue<T>& q, const VlQueue<T>& from, int /*lbits*/, int srcElementBits,
                      int dstElementBits) {
    if (srcElementBits == dstElementBits) {
        // Simple case: same element bit width, direct copy of each element
        if (VL_UNLIKELY(&q == &from)) return;  // Skip self-assignment when it's truly a no-op
        q = from;
    } else {
        // Different element bit widths: use streaming conversion
        VlQueue<T> srcCopy = from;
        const size_t srcTotalBits = from.size() * srcElementBits;
        const size_t dstSize = (srcTotalBits + dstElementBits - 1) / dstElementBits;
        q.renew(dstSize);
        for (size_t i = 0; i < dstSize; ++i) { VL_ZERO_INIT_QUEUE_ELEM(q.atWrite(i)); }
        for (size_t bitIndex = 0; bitIndex < srcTotalBits; ++bitIndex) {
            VL_SET_QUEUE_BIT(q, dstElementBits, bitIndex,
                             VL_GET_QUEUE_BIT(srcCopy, srcElementBits, bitIndex));
        }
    }
}

// Keep the same-type overload separate for its direct-copy optimization and alias handling;
// differently typed queues cannot alias.
template <typename T_Dst, typename T_Src>
inline typename std::enable_if<!std::is_same<T_Dst, T_Src>::value>::type
VL_COPY_Q(VlQueue<T_Dst>& q, const VlQueue<T_Src>& from, int /*lbits*/, int srcElementBits,
          int dstElementBits) {
    const size_t srcTotalBits = from.size() * srcElementBits;
    const size_t dstSize = (srcTotalBits + dstElementBits - 1) / dstElementBits;
    q.renew(dstSize);
    for (size_t i = 0; i < dstSize; ++i) { VL_ZERO_INIT_QUEUE_ELEM(q.atWrite(i)); }
    for (size_t bitIndex = 0; bitIndex < srcTotalBits; ++bitIndex) {
        VL_SET_QUEUE_BIT(q, dstElementBits, bitIndex,
                         VL_GET_QUEUE_BIT(from, srcElementBits, bitIndex));
    }
}

// This works for both VlQueue<CData> (and similar) as well as VlQueue<VlWide<N>>,
// including queues with different element types.
template <typename T_Dst, typename T_Src>
inline void VL_REVCOPY_Q(VlQueue<T_Dst>& q, const VlQueue<T_Src>& from, int lbits,
                         int srcElementBits, int dstElementBits) {
    const size_t srcTotalBits = from.size() * srcElementBits;
    const size_t dstSize = (srcTotalBits + dstElementBits - 1) / dstElementBits;

    // Always make a copy to handle the case where q and from are the same queue
    VlQueue<T_Src> srcCopy = from;

    // Initialize all elements to zero using appropriate method
    q.renew(dstSize);
    for (size_t i = 0; i < dstSize; ++i) VL_ZERO_INIT_QUEUE_ELEM(q.atWrite(i));

    if (lbits == 1) {
        // Simple bit reversal: write directly to destination
        for (int i = srcTotalBits - 1; i >= 0; --i) {
            VL_SET_QUEUE_BIT(q, dstElementBits, srcTotalBits - 1 - i,
                             VL_GET_QUEUE_BIT(srcCopy, srcElementBits, i));
        }
    } else {
        // Generalized block-reversal for lbits > 1:
        // 1. Reverse all bits using 1-bit blocks
        // 2. Split into lbits-sized blocks and pad incomplete blocks on the left
        // 3. Reverse each lbits-sized block using 1-bit blocks
        const size_t numCompleteBlocks = srcTotalBits / lbits;
        const size_t remainderBits = srcTotalBits % lbits;
        const size_t srcBlocks = numCompleteBlocks + (remainderBits > 0 ? 1 : 0);

        size_t dstBitIndex = 0;

        for (size_t block = 0; block < srcBlocks; ++block) {
            const size_t blockStart = block * lbits;
            const int bitsToProcess = VL_LIKELY(block < numCompleteBlocks) ? lbits : remainderBits;
            for (int bit = bitsToProcess - 1; bit >= 0; --bit) {
                const size_t reversedBitIndex = blockStart + bit;
                const size_t originalBitIndex = srcTotalBits - 1 - reversedBitIndex;
                VL_SET_QUEUE_BIT(q, dstElementBits, dstBitIndex++,
                                 VL_GET_QUEUE_BIT(srcCopy, srcElementBits, originalBitIndex));
            }
            dstBitIndex += lbits - bitsToProcess;
        }
    }
}

// Reverse element order of an unpacked array in-place.
// Used by emitter for descending-range arrays after VL_UNPACK_*.
template <typename T_Value, std::size_t N_Depth>
inline void VL_UNPACK_REVERSED(VlUnpacked<T_Value, N_Depth>& q) {
    for (size_t i = 0; i < N_Depth / 2; ++i) {
        const T_Value tmp = q[i];
        q[i] = q[N_Depth - 1 - i];
        q[N_Depth - 1 - i] = tmp;
    }
}

// Return a reversed copy of an unpacked array.
// Used by emitter for descending-range arrays before VL_PACK_*.
template <typename T_Value, std::size_t N_Depth>
inline VlUnpacked<T_Value, N_Depth> VL_PACK_REVERSED(const VlUnpacked<T_Value, N_Depth>& q) {
    VlUnpacked<T_Value, N_Depth> ret;
    for (size_t i = 0; i < N_Depth; ++i) ret[i] = q[N_Depth - 1 - i];
    return ret;
}

// Overloads for VlUnpacked source -> VlQueue destination
template <typename T, std::size_t N_Depth>
inline void VL_COPY_Q(VlQueue<T>& q, const VlUnpacked<T, N_Depth>& from, int lbits,
                      int srcElementBits, int dstElementBits) {
    VlQueue<T> srcQ;
    srcQ.renew(N_Depth);
    for (size_t i = 0; i < N_Depth; ++i) srcQ.atWrite(i) = from[i];
    VL_COPY_Q(q, srcQ, lbits, srcElementBits, dstElementBits);
}

template <typename T, std::size_t N_Depth>
inline void VL_REVCOPY_Q(VlQueue<T>& q, const VlUnpacked<T, N_Depth>& from, int lbits,
                         int srcElementBits, int dstElementBits) {
    VlQueue<T> srcQ;
    srcQ.renew(N_Depth);
    for (size_t i = 0; i < N_Depth; ++i) srcQ.atWrite(i) = from[N_Depth - 1 - i];
    VL_COPY_Q(q, srcQ, lbits, srcElementBits, dstElementBits);
}

//======================================================================
// Expressions needing insert/select

inline void VL_UNPACK_RI_I(int lbits, int rbits, VlQueue<CData>& q, IData from) {
    const size_t size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) q.atWrite(size - 1 - i) = (from >> (i * lbits)) & mask;
}

inline void VL_UNPACK_RI_I(int lbits, int rbits, VlQueue<SData>& q, IData from) {
    const size_t size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) q.atWrite(size - 1 - i) = (from >> (i * lbits)) & mask;
}

inline void VL_UNPACK_RI_I(int lbits, int rbits, VlQueue<IData>& q, IData from) {
    const size_t size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) q.atWrite(size - 1 - i) = (from >> (i * lbits)) & mask;
}

inline void VL_UNPACK_RI_Q(int lbits, int rbits, VlQueue<CData>& q, QData from) {
    const size_t size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) q.atWrite(size - 1 - i) = (from >> (i * lbits)) & mask;
}

inline void VL_UNPACK_RI_Q(int lbits, int rbits, VlQueue<SData>& q, QData from) {
    const size_t size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) q.atWrite(size - 1 - i) = (from >> (i * lbits)) & mask;
}

inline void VL_UNPACK_RI_Q(int lbits, int rbits, VlQueue<IData>& q, QData from) {
    const size_t size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) q.atWrite(size - 1 - i) = (from >> (i * lbits)) & mask;
}

inline void VL_UNPACK_RQ_Q(int lbits, int rbits, VlQueue<QData>& q, QData from) {
    const size_t size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const QData mask = VL_MASK_Q(lbits);
    for (size_t i = 0; i < size; ++i) q.atWrite(size - 1 - i) = (from >> (i * lbits)) & mask;
}

template <std::size_t N_Stride>
inline void VL_UNPACK_RI_W(int lbits, int rbits, VlQueue<CData>& q, WXDataInP<N_Stride> rwp) {
    const int size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) {
        // Extract from MSB to LSB: MSB goes to index 0
        const int bitPos = rbits - (i + 1) * lbits;
        const int actualBitPos = (bitPos < 0) ? 0 : bitPos;
        const int actualWidth = (bitPos < 0) ? (lbits + bitPos) : lbits;
        q.atWrite(i) = VL_SEL_IWII(rbits, rwp, actualBitPos, actualWidth) & mask;
    }
}

template <std::size_t N_Stride>
inline void VL_UNPACK_RI_W(int lbits, int rbits, VlQueue<SData>& q, WXDataInP<N_Stride> rwp) {
    const int size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) {
        // Extract from MSB to LSB: MSB goes to index 0
        const int bitPos = rbits - (i + 1) * lbits;
        const int actualBitPos = (bitPos < 0) ? 0 : bitPos;
        const int actualWidth = (bitPos < 0) ? (lbits + bitPos) : lbits;
        q.atWrite(i) = VL_SEL_IWII(rbits, rwp, actualBitPos, actualWidth) & mask;
    }
}

template <std::size_t N_Stride>
inline void VL_UNPACK_RI_W(int lbits, int rbits, VlQueue<IData>& q, WXDataInP<N_Stride> rwp) {
    const int size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < size; ++i) {
        // Extract from MSB to LSB: MSB goes to index 0
        const int bitPos = rbits - (i + 1) * lbits;
        const int actualBitPos = (bitPos < 0) ? 0 : bitPos;
        const int actualWidth = (bitPos < 0) ? (lbits + bitPos) : lbits;
        q.atWrite(i) = VL_SEL_IWII(rbits, rwp, actualBitPos, actualWidth) & mask;
    }
}

template <std::size_t N_Stride>
inline void VL_UNPACK_RQ_W(int lbits, int rbits, VlQueue<QData>& q, WXDataInP<N_Stride> rwp) {
    const int size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    const QData mask = VL_MASK_Q(lbits);
    for (size_t i = 0; i < size; ++i) {
        // Extract from MSB to LSB: MSB goes to index 0
        const int bitPos = rbits - (i + 1) * lbits;
        const int actualBitPos = (bitPos < 0) ? 0 : bitPos;
        const int actualWidth = (bitPos < 0) ? (lbits + bitPos) : lbits;
        q.atWrite(i) = VL_SEL_QWII(rbits, rwp, actualBitPos, actualWidth) & mask;
    }
}

template <std::size_t N_Words, std::size_t N_Stride>
inline void VL_UNPACK_RW_W(int lbits, int rbits, VlQueue<VlWide<N_Words>>& q,
                           WXDataInP<N_Stride> rwp) {
    const int size = (rbits + lbits - 1) / lbits;
    q.renew(size);
    for (size_t i = 0; i < size; ++i) {
        // Extract from MSB to LSB: MSB goes to index 0
        const int bitPos = rbits - (i + 1) * lbits;
        const int actualBitPos = (bitPos < 0) ? 0 : bitPos;
        const int actualWidth = (bitPos < 0) ? (lbits + bitPos) : lbits;
        VL_SEL_WWII(actualWidth, rbits, q.atWrite(i).aval_mut(), rwp, actualBitPos, actualWidth);
        q.atWrite(i).at(VL_WORDS_I(lbits) - 1) &= VL_MASK_E(lbits);  // Clean it
    }
}

template <std::size_t N_Depth>
inline void VL_UNPACK_UI_I(int lbits, int /*rbits*/, VlUnpacked<CData, N_Depth>& q, IData from) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i) q[i] = (from >> ((N_Depth - 1 - i) * lbits)) & mask;
}

template <std::size_t N_Depth>
inline void VL_UNPACK_UI_I(int lbits, int /*rbits*/, VlUnpacked<SData, N_Depth>& q, IData from) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i) q[i] = (from >> ((N_Depth - 1 - i) * lbits)) & mask;
}

template <std::size_t N_Depth>
inline void VL_UNPACK_UI_I(int lbits, int /*rbits*/, VlUnpacked<IData, N_Depth>& q, IData from) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i) q[i] = (from >> ((N_Depth - 1 - i) * lbits)) & mask;
}

template <typename T_Sub, std::size_t N_Sub, std::size_t N_Depth>
inline void VL_UNPACK_UI_I(const int lbits, const int rbits,
                           VlUnpacked<VlUnpacked<T_Sub, N_Sub>, N_Depth>& q, const IData from) {
    const int sub_bits = VlUnpackedElements<VlUnpacked<T_Sub, N_Sub>>::count * lbits;
    for (size_t i = 0; i < N_Depth; ++i) {
        const IData sub_from = (from >> ((N_Depth - 1 - i) * sub_bits));
        VL_UNPACK_UI_I(lbits, sub_bits, q[i], sub_from);
    }
}

template <std::size_t N_Depth>
inline void VL_UNPACK_UI_Q(int lbits, int /*rbits*/, VlUnpacked<CData, N_Depth>& q, QData from) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i) q[i] = (from >> ((N_Depth - 1 - i) * lbits)) & mask;
}

template <std::size_t N_Depth>
inline void VL_UNPACK_UI_Q(int lbits, int /*rbits*/, VlUnpacked<SData, N_Depth>& q, QData from) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i) q[i] = (from >> ((N_Depth - 1 - i) * lbits)) & mask;
}

template <std::size_t N_Depth>
inline void VL_UNPACK_UI_Q(int lbits, int /*rbits*/, VlUnpacked<IData, N_Depth>& q, QData from) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i) q[i] = (from >> ((N_Depth - 1 - i) * lbits)) & mask;
}

template <typename T_Sub, std::size_t N_Sub, std::size_t N_Depth>
inline void VL_UNPACK_UI_Q(const int lbits, const int rbits,
                           VlUnpacked<VlUnpacked<T_Sub, N_Sub>, N_Depth>& q, const QData from) {
    const int sub_bits = VlUnpackedElements<VlUnpacked<T_Sub, N_Sub>>::count * lbits;
    for (size_t i = 0; i < N_Depth; ++i) {
        const QData sub_from = (from >> ((N_Depth - 1 - i) * sub_bits));
        VL_UNPACK_UI_Q(lbits, sub_bits, q[i], sub_from);
    }
}

template <std::size_t N_Depth>
inline void VL_UNPACK_UQ_Q(int lbits, int /*rbits*/, VlUnpacked<QData, N_Depth>& q, QData from) {
    const QData mask = VL_MASK_Q(lbits);
    for (size_t i = 0; i < N_Depth; ++i) q[i] = (from >> ((N_Depth - 1 - i) * lbits)) & mask;
}

template <typename T_Sub, std::size_t N_Sub, std::size_t N_Depth, std::size_t N_Stride>
inline void VL_UNPACK_UI_W(const int lbits, const int rbits,
                           VlUnpacked<VlUnpacked<T_Sub, N_Sub>, N_Depth>& q,
                           WXDataInP<N_Stride> rwp, const int bit_offset = 0) {
    const int sub_bits = VlUnpackedElements<VlUnpacked<T_Sub, N_Sub>>::count * lbits;
    for (size_t i = 0; i < N_Depth; ++i) {
        VL_UNPACK_UI_W(lbits, rbits, q[i], rwp, bit_offset + (N_Depth - 1 - i) * sub_bits);
    }
}

template <typename T_Sub, std::size_t N_Sub, std::size_t N_Depth, std::size_t N_Stride>
inline void VL_UNPACK_UQ_W(const int lbits, const int rbits,
                           VlUnpacked<VlUnpacked<T_Sub, N_Sub>, N_Depth>& q,
                           WXDataInP<N_Stride> rwp, const int bit_offset = 0) {
    const int sub_bits = VlUnpackedElements<VlUnpacked<T_Sub, N_Sub>>::count * lbits;
    for (size_t i = 0; i < N_Depth; ++i) {
        VL_UNPACK_UQ_W(lbits, rbits, q[i], rwp, bit_offset + (N_Depth - 1 - i) * sub_bits);
    }
}

template <typename T_Sub, std::size_t N_Sub, std::size_t N_Depth, std::size_t N_Stride>
inline void VL_UNPACK_UW_W(const int lbits, const int rbits,
                           VlUnpacked<VlUnpacked<T_Sub, N_Sub>, N_Depth>& q,
                           WXDataInP<N_Stride> rwp, const int bit_offset = 0) {
    const int sub_bits = VlUnpackedElements<VlUnpacked<T_Sub, N_Sub>>::count * lbits;
    for (size_t i = 0; i < N_Depth; ++i) {
        VL_UNPACK_UW_W(lbits, rbits, q[i], rwp, bit_offset + (N_Depth - 1 - i) * sub_bits);
    }
}

template <std::size_t N_Depth, std::size_t N_Stride>
inline void VL_UNPACK_UI_W(int lbits, int rbits, VlUnpacked<CData, N_Depth>& q,
                           WXDataInP<N_Stride> rwp, const int bit_offset = 0) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i)
        q[i] = VL_SEL_IWII(rbits, rwp, bit_offset + (N_Depth - 1 - i) * lbits, lbits) & mask;
}

template <std::size_t N_Depth, std::size_t N_Stride>
inline void VL_UNPACK_UI_W(int lbits, int rbits, VlUnpacked<SData, N_Depth>& q,
                           WXDataInP<N_Stride> rwp, const int bit_offset = 0) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i)
        q[i] = VL_SEL_IWII(rbits, rwp, bit_offset + (N_Depth - 1 - i) * lbits, lbits) & mask;
}

template <std::size_t N_Depth, std::size_t N_Stride>
inline void VL_UNPACK_UI_W(int lbits, int rbits, VlUnpacked<IData, N_Depth>& q,
                           WXDataInP<N_Stride> rwp, const int bit_offset = 0) {
    const IData mask = VL_MASK_I(lbits);
    for (size_t i = 0; i < N_Depth; ++i)
        q[i] = VL_SEL_IWII(rbits, rwp, bit_offset + (N_Depth - 1 - i) * lbits, lbits) & mask;
}

template <std::size_t N_Depth, std::size_t N_Stride>
inline void VL_UNPACK_UQ_W(int lbits, int rbits, VlUnpacked<QData, N_Depth>& q,
                           WXDataInP<N_Stride> rwp, const int bit_offset = 0) {
    const QData mask = VL_MASK_Q(lbits);
    for (size_t i = 0; i < N_Depth; ++i)
        q[i] = VL_SEL_QWII(rbits, rwp, bit_offset + (N_Depth - 1 - i) * lbits, lbits) & mask;
}

template <std::size_t N_Depth, std::size_t N_Words, std::size_t N_Stride>
inline void VL_UNPACK_UW_W(int lbits, int rbits, VlUnpacked<VlWide<N_Words>, N_Depth>& q,
                           WXDataInP<N_Stride> rwp, const int bit_offset = 0) {
    for (size_t i = 0; i < N_Depth; ++i)
        VL_SEL_WWII(lbits, rbits, q[i], rwp, bit_offset + (N_Depth - 1 - i) * lbits, lbits);
}

// Return QData from double (numeric)
// EMIT_RULE: VL_RTOIROUND_Q_D:  oclean=dirty; lclean==clean/real
inline QData VL_RTOIROUND_Q_D(double lhs) VL_PURE {
    // IEEE format: [63]=sign [62:52]=exp+1023 [51:0]=mantissa
    // This does not need to support subnormals as they are sub-integral
    lhs = VL_ROUND(lhs);
    if (lhs == 0.0) return 0;
    const QData q = VL_CVT_Q_D(lhs);
    const int lsb = static_cast<int>((q >> 52ULL) & VL_MASK_Q(11)) - 1023 - 52;
    const uint64_t mantissa = (q & VL_MASK_Q(52)) | (1ULL << 52);
    uint64_t out = 0;
    if (lsb < 0) {
        out = mantissa >> -lsb;
    } else if (lsb < 64) {
        out = mantissa << lsb;
    }
    if (lhs < 0) out = -out;
    return out;
}
inline IData VL_RTOIROUND_I_D(double lhs) VL_PURE {
    return static_cast<IData>(VL_RTOIROUND_Q_D(lhs));
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_RTOIROUND_W_D(int obits, WXDataOutP<N_Stride> owp,
                                             double lhs) VL_MT_SAFE {
    // IEEE format: [63]=sign [62:52]=exp+1023 [51:0]=mantissa
    // This does not need to support subnormals as they are sub-integral
    lhs = VL_ROUND(lhs);
    VL_ZERO_W(obits, owp);
    if (lhs == 0.0) return owp;
    const QData q = VL_CVT_Q_D(lhs);
    const int lsb = static_cast<int>((q >> 52ULL) & VL_MASK_Q(11)) - 1023 - 52;
    const uint64_t mantissa = (q & VL_MASK_Q(52)) | (1ULL << 52);
    if (lsb < 0) {
        VL_SET_WQ(owp, mantissa >> -lsb);
    } else if (lsb < obits) {
        _vl_insert_WQ(owp, mantissa, lsb + 52, lsb);
    }
    if (lhs < 0) VL_NEGATE_INPLACE_W(VL_WORDS_I(obits), owp);
    return owp;
}

//======================================================================
// Range assignments

// EMIT_RULE: VL_ASSIGNRANGE:  rclean=dirty;
inline void VL_ASSIGNSEL_II(int rbits, int obits, int lsb, CData& lhsr, IData rhs) VL_PURE {
    _vl_insert_II(lhsr, rhs, lsb + obits - 1, lsb, rbits);
}
inline void VL_ASSIGNSEL_II(int rbits, int obits, int lsb, SData& lhsr, IData rhs) VL_PURE {
    _vl_insert_II(lhsr, rhs, lsb + obits - 1, lsb, rbits);
}
inline void VL_ASSIGNSEL_II(int rbits, int obits, int lsb, IData& lhsr, IData rhs) VL_PURE {
    _vl_insert_II(lhsr, rhs, lsb + obits - 1, lsb, rbits);
}
inline void VL_ASSIGNSEL_QI(int rbits, int obits, int lsb, QData& lhsr, IData rhs) VL_PURE {
    _vl_insert_QQ(lhsr, rhs, lsb + obits - 1, lsb, rbits);
}
inline void VL_ASSIGNSEL_QQ(int rbits, int obits, int lsb, QData& lhsr, QData rhs) VL_PURE {
    _vl_insert_QQ(lhsr, rhs, lsb + obits - 1, lsb, rbits);
}
// inline void VL_ASSIGNSEL_IIIW(int obits, int lsb, IData& lhsr, WXDataInP<> const rwp)
// VL_MT_SAFE { Illegal, as lhs width >= rhs width
template <std::size_t N_Stride>
inline void VL_ASSIGNSEL_WI(int rbits, int obits, int lsb, WXDataOutP<N_Stride> iowp,
                            IData rhs) VL_MT_SAFE {
    _vl_insert_WI(iowp, rhs, lsb + obits - 1, lsb, rbits);
}
template <std::size_t N_Words>
inline void VL_ASSIGNSEL_WI(int rbits, int obits, int lsb, VlWide<N_Words>& iowp,
                            IData rhs) VL_MT_SAFE {
    VL_ASSIGNSEL_WI(rbits, obits, lsb, iowp.aval_mut(), rhs);
}
template <std::size_t N_Stride>
inline void VL_ASSIGNSEL_WQ(int rbits, int obits, int lsb, WXDataOutP<N_Stride> iowp,
                            QData rhs) VL_MT_SAFE {
    _vl_insert_WQ(iowp, rhs, lsb + obits - 1, lsb, rbits);
}
template <std::size_t N_Words>
inline void VL_ASSIGNSEL_WQ(int rbits, int obits, int lsb, VlWide<N_Words>& iowp,
                            QData rhs) VL_MT_SAFE {
    VL_ASSIGNSEL_WQ(rbits, obits, lsb, iowp.aval_mut(), rhs);
}
template <std::size_t N_StrideOut, std::size_t N_StrideRight>
inline void VL_ASSIGNSEL_WW(int rbits, int obits, int lsb, WXDataOutP<N_StrideOut> iowp,
                            WXDataInP<N_StrideRight> const rwp) VL_MT_SAFE {
    _vl_insert_WW(iowp, rwp, lsb + obits - 1, lsb, rbits);
}
template <std::size_t N_WordsOut, std::size_t N_WordsRight>
inline void VL_ASSIGNSEL_WW(int rbits, int obits, int lsb, VlWide<N_WordsOut>& iowp,
                            const VlWide<N_WordsRight>& rwp) VL_MT_SAFE {
    VL_ASSIGNSEL_WW(rbits, obits, lsb, iowp.aval_mut(), rwp.aval());
}

//====================================================
// Range assignments

// These additional functions copy bits range [obis+roffset-1:roffset] from rhs to lower bits
// of lhs(select before assigning). Rhs should always be wider than lhs.
inline void VL_SELASSIGN_II(int rbits, int obits, CData& lhsr, IData rhs, int roffset) VL_PURE {
    _vl_insert_II(lhsr, rhs >> roffset, obits - 1, 0, rbits);
}
inline void VL_SELASSIGN_II(int rbits, int obits, SData& lhsr, IData rhs, int roffset) VL_PURE {
    _vl_insert_II(lhsr, rhs >> roffset, obits - 1, 0, rbits);
}
inline void VL_SELASSIGN_II(int rbits, int obits, IData& lhsr, IData rhs, int roffset) VL_PURE {
    _vl_insert_II(lhsr, rhs >> roffset, obits - 1, 0, rbits);
}
inline void VL_SELASSIGN_IQ(int rbits, int obits, CData& lhsr, QData rhs, int roffset) VL_PURE {
    // it will be truncated to right CData mask
    const CData cleanmask = VL_MASK_I(rbits);
    const CData insmask = VL_MASK_I(obits);
    lhsr = (lhsr & ~insmask) | (static_cast<CData>(rhs >> roffset) & (insmask & cleanmask));
}
inline void VL_SELASSIGN_IQ(int rbits, int obits, SData& lhsr, QData rhs, int roffset) VL_PURE {
    // it will be truncated to right CData mask
    const SData cleanmask = VL_MASK_I(rbits);
    const SData insmask = VL_MASK_I(obits);
    lhsr = (lhsr & ~insmask) | (static_cast<SData>(rhs >> roffset) & (insmask & cleanmask));
}
inline void VL_SELASSIGN_IQ(int rbits, int obits, IData& lhsr, QData rhs, int roffset) VL_PURE {
    const IData cleanmask = VL_MASK_I(rbits);
    const IData insmask = VL_MASK_I(obits);
    lhsr = (lhsr & ~insmask) | (static_cast<IData>(rhs >> roffset) & (insmask & cleanmask));
}

inline void VL_SELASSIGN_QQ(int rbits, int obits, QData& lhsr, QData rhs, int roffset) VL_PURE {
    _vl_insert_QQ(lhsr, rhs >> roffset, obits - 1, 0, rbits);
}

template <std::size_t N_Stride>
inline void VL_SELASSIGN_IW(int rbits, int obits, CData& lhsr, WXDataInP<N_Stride> const rhs,
                            int roffset) VL_MT_SAFE {
    IData l = static_cast<IData>(lhsr);
    _vl_insert_IW(l, rhs, roffset + obits - 1, roffset, rbits);
    lhsr = static_cast<CData>(l);
}
template <std::size_t N_Stride>
inline void VL_SELASSIGN_IW(int rbits, int obits, SData& lhsr, WXDataInP<N_Stride> const rhs,
                            int roffset) VL_MT_SAFE {
    IData l = static_cast<IData>(lhsr);
    _vl_insert_IW(l, rhs, roffset + obits - 1, roffset, rbits);
    lhsr = static_cast<SData>(l);
}
template <std::size_t N_Stride>
inline void VL_SELASSIGN_IW(int rbits, int obits, IData& lhsr, WXDataInP<N_Stride> const rhs,
                            int roffset) VL_MT_SAFE {
    _vl_insert_IW(lhsr, rhs, roffset + obits - 1, roffset, rbits);
}
template <typename T, std::size_t N_Words>
inline void VL_SELASSIGN_IW(int rbits, int obits, T& lhsr, const VlWide<N_Words>& rhs,
                            int roffset) VL_MT_SAFE {
    VL_SELASSIGN_IW(rbits, obits, lhsr, rhs.aval(), roffset);
}
template <std::size_t N_Stride>
inline void VL_SELASSIGN_QW(int rbits, int obits, QData& lhsr, WXDataInP<N_Stride> const rhs,
                            int roffset) VL_MT_SAFE {
    // assert VL_QDATASIZE >= rbits > VL_IDATASIZE;
    IData low = static_cast<IData>(lhsr);
    IData high = static_cast<IData>(lhsr >> VL_IDATASIZE);
    if (obits <= VL_IDATASIZE) {
        _vl_insert_IW(low, rhs, obits + roffset - 1, roffset, VL_IDATASIZE);
    } else {
        _vl_insert_IW(low, rhs, roffset + VL_IDATASIZE - 1, roffset, VL_IDATASIZE);
        _vl_insert_IW(high, rhs, roffset + obits - 1, roffset + VL_IDATASIZE,
                      rbits - VL_IDATASIZE);
    }
    lhsr = (static_cast<QData>(high) << VL_IDATASIZE) | low;
}
template <std::size_t N_Words>
inline void VL_SELASSIGN_QW(int rbits, int obits, QData& lhsr, const VlWide<N_Words>& rhs,
                            int roffset) VL_MT_SAFE {
    VL_SELASSIGN_QW(rbits, obits, lhsr, rhs.aval(), roffset);
}

template <std::size_t N_StrideOut, std::size_t N_StrideRight>
inline void VL_SELASSIGN_WW(int rbits, int obits, WXDataOutP<N_StrideOut> iowp,
                            WXDataInP<N_StrideRight> const rwp, int roffset) VL_MT_SAFE {
    // assert rbits > VL_QDATASIZE
    const int wordoff = roffset / VL_EDATASIZE;
    const int lsb = roffset & VL_SIZEBITS_E;
    const int upperbits = lsb == 0 ? 0 : VL_EDATASIZE - lsb;
    // If roffset is not aligned, we copy some bits to align it.
    if (lsb != 0) {
        const int w = obits < upperbits ? obits : upperbits;
        const int insmask = VL_MASK_E(w);
        iowp[0] = (iowp[0] & ~insmask) | ((rwp[wordoff] >> lsb) & insmask);
        // cppcheck-suppress knownConditionTrueFalse
        if (w == obits) return;
        obits -= w;
    }
    _vl_insert_WW(iowp, rwp + static_cast<size_t>(wordoff + (lsb != 0)), upperbits + obits - 1,
                  upperbits, rbits);
}
template <std::size_t N_WordsOut, std::size_t N_WordsRight>
inline void VL_SELASSIGN_WW(int rbits, int obits, VlWide<N_WordsOut>& iowp,
                            const VlWide<N_WordsRight>& rwp, int roffset) VL_MT_SAFE {
    VL_SELASSIGN_WW(rbits, obits, iowp.aval_mut(), rwp.aval(), roffset);
}

//======================================================================
// Triops

// This must be a macro in order for short-circuiting of the values to work.
#define VL_COND_WIWW(obits, owp, cond, w1p, w2p) \
    VL_MEMCPY_W(owp, (cond) ? (w1p) : (w2p), VL_WORDS_I(obits))

//======================================================================
// Constification

// VL_CONST_W_#X(int obits, WXDataOutP<> owp, IData data0, .... IData data(#-1))
// Sets wide vector words to specified constant words.
// These macros are used when o might represent more words then are given as constants,
// hence all upper words must be zeroed.
// If changing the number of functions here, also change EMITCINLINES_NUM_CONSTW

#define VL_C_END_(obits, wordsSet) \
    VL_MEMSET_ZERO_W(o + (wordsSet), VL_WORDS_I(obits) - (wordsSet)); \
    return o

// clang-format off
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONST_W_1X(int obits, WXDataOutP<N_Stride> o, EData d0) VL_MT_SAFE {
    o[0] = d0;
    VL_C_END_(obits, 1);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONST_W_2X(int obits, WXDataOutP<N_Stride> o, EData d1, EData d0) VL_MT_SAFE {
    o[0] = d0;  o[1] = d1;
    VL_C_END_(obits, 2);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONST_W_3X(int obits, WXDataOutP<N_Stride> o, EData d2, EData d1,
                                      EData d0) VL_MT_SAFE {
    o[0] = d0;  o[1] = d1;  o[2] = d2;
    VL_C_END_(obits, 3);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONST_W_4X(int obits, WXDataOutP<N_Stride> o,
                                      EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    o[0] = d0;  o[1] = d1;  o[2] = d2;  o[3] = d3;
    VL_C_END_(obits, 4);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONST_W_5X(int obits, WXDataOutP<N_Stride> o,
                                      EData d4,
                                      EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    o[0] = d0;  o[1] = d1;  o[2] = d2;  o[3] = d3;
    o[4] = d4;
    VL_C_END_(obits, 5);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONST_W_6X(int obits, WXDataOutP<N_Stride> o,
                                      EData d5, EData d4,
                                      EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    o[0] = d0;  o[1] = d1;  o[2] = d2;  o[3] = d3;
    o[4] = d4;  o[5] = d5;
    VL_C_END_(obits, 6);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONST_W_7X(int obits, WXDataOutP<N_Stride> o,
                                      EData d6, EData d5, EData d4,
                                      EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    o[0] = d0;  o[1] = d1;  o[2] = d2;  o[3] = d3;
    o[4] = d4;  o[5] = d5;  o[6] = d6;
    VL_C_END_(obits, 7);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONST_W_8X(int obits, WXDataOutP<N_Stride> o,
                                      EData d7, EData d6, EData d5, EData d4,
                                      EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    o[0] = d0;  o[1] = d1;  o[2] = d2;  o[3] = d3;
    o[4] = d4;  o[5] = d5;  o[6] = d6;  o[7] = d7;
    VL_C_END_(obits, 8);
}
//
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONSTHI_W_1X(int obits, int lsb, WXDataOutP<N_Stride> o,
                                        EData d0) VL_MT_SAFE {
    const auto ohi = o + VL_WORDS_I(lsb);
    ohi[0] = d0;
    VL_C_END_(obits, VL_WORDS_I(lsb) + 1);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONSTHI_W_2X(int obits, int lsb, WXDataOutP<N_Stride> o,
                                        EData d1, EData d0) VL_MT_SAFE {
    const auto ohi = o + VL_WORDS_I(lsb);
    ohi[0] = d0;  ohi[1] = d1;
    VL_C_END_(obits, VL_WORDS_I(lsb) + 2);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONSTHI_W_3X(int obits, int lsb, WXDataOutP<N_Stride> o,
                                        EData d2, EData d1, EData d0) VL_MT_SAFE {
    const auto ohi = o + VL_WORDS_I(lsb);
    ohi[0] = d0;  ohi[1] = d1;  ohi[2] = d2;
    VL_C_END_(obits, VL_WORDS_I(lsb) + 3);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONSTHI_W_4X(int obits, int lsb, WXDataOutP<N_Stride> o,
                                        EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    const auto ohi = o + VL_WORDS_I(lsb);
    ohi[0] = d0;  ohi[1] = d1;  ohi[2] = d2;  ohi[3] = d3;
    VL_C_END_(obits, VL_WORDS_I(lsb) + 4);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONSTHI_W_5X(int obits, int lsb, WXDataOutP<N_Stride> o,
                                        EData d4,
                                        EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    const auto ohi = o + VL_WORDS_I(lsb);
    ohi[0] = d0;  ohi[1] = d1;  ohi[2] = d2;  ohi[3] = d3;
    ohi[4] = d4;
    VL_C_END_(obits, VL_WORDS_I(lsb) + 5);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONSTHI_W_6X(int obits, int lsb, WXDataOutP<N_Stride> o,
                                        EData d5, EData d4,
                                        EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    const auto ohi = o + VL_WORDS_I(lsb);
    ohi[0] = d0;  ohi[1] = d1;  ohi[2] = d2;  ohi[3] = d3;
    ohi[4] = d4;  ohi[5] = d5;
    VL_C_END_(obits, VL_WORDS_I(lsb) + 6);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONSTHI_W_7X(int obits, int lsb, WXDataOutP<N_Stride> o,
                                        EData d6, EData d5, EData d4,
                                        EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    const auto ohi = o + VL_WORDS_I(lsb);
    ohi[0] = d0;  ohi[1] = d1;  ohi[2] = d2;  ohi[3] = d3;
    ohi[4] = d4;  ohi[5] = d5;  ohi[6] = d6;
    VL_C_END_(obits, VL_WORDS_I(lsb) + 7);
}
template <std::size_t N_Stride>
inline WXDataOutP<N_Stride> VL_CONSTHI_W_8X(int obits, int lsb, WXDataOutP<N_Stride> o,
                                        EData d7, EData d6, EData d5, EData d4,
                                        EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    const auto ohi = o + VL_WORDS_I(lsb);
    ohi[0] = d0;  ohi[1] = d1;  ohi[2] = d2;  ohi[3] = d3;
    ohi[4] = d4;  ohi[5] = d5;  ohi[6] = d6;  ohi[7] = d7;
    VL_C_END_(obits, VL_WORDS_I(lsb) + 8);
}

#undef VL_C_END_

// Partial constant, lower words of vector wider than 8*32, starting at bit number lsb
template <std::size_t N_Stride>
inline void VL_CONSTLO_W_8X(int lsb, WXDataOutP<N_Stride> obase,
                                   EData d7, EData d6, EData d5, EData d4,
                                   EData d3, EData d2, EData d1, EData d0) VL_MT_SAFE {
    const auto o = obase + VL_WORDS_I(lsb);
    o[0] = d0; o[1] = d1; o[2] = d2; o[3] = d3; o[4] = d4; o[5] = d5; o[6] = d6; o[7] = d7;
}
// clang-format on

//======================================================================
// Strings

extern std::string VL_PUTC_N(const std::string& lhs, IData rhs, CData ths) VL_PURE;
extern CData VL_GETC_N(const std::string& lhs, IData rhs) VL_PURE;
extern std::string VL_SUBSTR_N(const std::string& lhs, IData rhs, IData ths) VL_PURE;

inline IData VL_CMP_NN(const std::string& lhs, const std::string& rhs, bool ignoreCase) VL_PURE {
    // SystemVerilog does not allow a string variable to contain '\0'.
    // So C functions such as strcmp() can correctly compare strings.
    if (ignoreCase) { return VL_STRCASECMP(lhs.c_str(), rhs.c_str()); }
    return std::strcmp(lhs.c_str(), rhs.c_str());
}

extern IData VL_ATOI_N(const std::string& str, int base) VL_PURE;
extern double VL_ATOREAL_N(const std::string& str) VL_PURE;
extern IData VL_NTOI_I(int obits, const std::string& str) VL_PURE;
extern QData VL_NTOI_Q(int obits, const std::string& str) VL_PURE;
extern void VL_NTOI_W(int obits, WDataOutPAny owp, const std::string& str,
                      int truncFront = 0) VL_PURE;

extern IData VL_FGETS_NI(std::string& dest, IData fpi) VL_MT_SAFE;

//======================================================================
// Dist functions

extern IData VL_DIST_CHI_SQUARE(IData& seedr, IData udeg_of_free) VL_MT_SAFE;
extern IData VL_DIST_ERLANG(IData& seedr, IData uk, IData umean) VL_MT_SAFE;
extern IData VL_DIST_EXPONENTIAL(IData& seedr, IData umean) VL_MT_SAFE;
extern IData VL_DIST_NORMAL(IData& seedr, IData umean, IData udeviation) VL_MT_SAFE;
extern IData VL_DIST_POISSON(IData& seedr, IData umean) VL_MT_SAFE;
extern IData VL_DIST_T(IData& seedr, IData udeg_of_free) VL_MT_SAFE;
extern IData VL_DIST_UNIFORM(IData& seedr, IData ustart, IData uend) VL_MT_SAFE;

//======================================================================
// Conversion functions

extern std::string VL_CVT_PACK_STR_NW(int lwords, WDataInPAny lwp) VL_PURE;
extern std::string VL_CVT_PACK_STR_ND(const VlQueue<std::string>& q) VL_PURE;
inline std::string VL_CVT_PACK_STR_NQ(QData lhs) VL_PURE {
    VlWide<VL_WQ_WORDS_E> lw;
    VL_SET_WQ(lw.aval_mut(), lhs);
    return VL_CVT_PACK_STR_NW(VL_WQ_WORDS_E, lw.aval());
}
// Insert a queue element into a wide value
template <typename T>
inline void _vl_insert_W_elem(WXDataOutP<> owp, T ld, int hbit, int lbit) VL_MT_SAFE {
    _vl_insert_WQ(owp, ld, hbit, lbit);
}
template <std::size_t N_Words>
inline void _vl_insert_W_elem(WXDataOutP<> owp, const VlWide<N_Words>& ld, int hbit,
                              int lbit) VL_MT_SAFE {
    _vl_insert_WW(owp, ld.aval(), hbit, lbit);
}
// Convert the stream of a queue or dynamic array to a string, '<<' if rd is nonzero
template <typename T, size_t N_MaxSize>
inline std::string VL_CVT_PACK_STR_NR(int lbits, IData rd,
                                      const VlQueue<T, N_MaxSize>& q) VL_MT_SAFE {
    QData streamBits = static_cast<QData>(q.size()) * lbits;
    // A slice at least as wide as the stream does not reorder it
    const bool reorder = rd && rd < streamBits;
    // The stream rounded to words, and an index a slice past it, must fit the int bit counts
    // below
    if (VL_UNLIKELY(streamBits + (reorder ? rd : 0) > static_cast<QData>(
                        std::numeric_limits<int>::max() - VL_EDATASIZE - VL_BYTESIZE))) {
        const std::string msg = "Streaming concatenation of " + std::to_string(streamBits)
                                + " bits into a string exceeds the supported size";
        streamBits = 0;  // Converts to an empty string if the fatal error is deferred
        VL_FATAL_MT("", 0, "", msg.c_str());
    }
    const int obits = static_cast<int>(streamBits);
    if (VL_UNLIKELY(!obits)) return "";
    // A string is a dynamic array of bytes, so the stream is filled with zero bits on the
    // right to whole bytes (IEEE 1800-2023 11.4.14, 6.24.3)
    const int pbits = VL_BYTES_I(obits) * VL_BYTESIZE;
    // Pack the elements, the first one most significant, as for a packed value
    const int offset = reorder ? 0 : pbits - obits;
    std::vector<EData> packed(VL_WORDS_I(pbits));
    for (int i = 0; i < q.size(); ++i) {
        const int lsb = offset + obits - (i + 1) * lbits;
        _vl_insert_W_elem(WXDataOutP<>::external(packed.data()), q.at(i), lsb + lbits - 1, lsb);
    }
    if (reorder) {
        std::vector<EData> streamed(packed.size());
        VL_STREAML_WWI(obits, WXDataOutP<>::external(streamed.data()),
                       WXDataInP<>::external(packed.data()), rd);
        VL_SHIFTL_WWI(pbits, pbits, 32, WXDataOutP<>::external(packed.data()),
                      WXDataInP<>::external(streamed.data()), pbits - obits);
    }
    return VL_CVT_PACK_STR_NW(packed.size(), WXDataInP<>::external(packed.data()));
}
inline std::string VL_CVT_PACK_STR_NN(const std::string& lhs) VL_PURE { return lhs; }
inline std::string& VL_CVT_PACK_STR_NN(std::string& lhs) VL_PURE { return lhs; }
inline std::string VL_CVT_PACK_STR_NI(IData lhs) VL_PURE {
    VlWide<VL_WQ_WORDS_E> lw;
    VL_SET_WI(lw.aval_mut(), lhs);
    return VL_CVT_PACK_STR_NW(1, lw.aval());
}
inline std::string VL_CONCATN_NNN(const std::string& lhs, const std::string& rhs) VL_PURE {
    return lhs + rhs;
}
// Append in place, unlike 'lhs = VL_CONCATN_NNN(lhs, rhs)', which copies 'lhs'
inline void VL_APPENDN_NN(std::string& lhsr, const std::string& rhs) VL_PURE { lhsr += rhs; }
inline std::string VL_REPLICATEN_NNQ(const std::string& lhs, IData rep) VL_PURE {
    std::string result;
    result.reserve(lhs.length() * rep);
    for (unsigned times = 0; times < rep; ++times) result += lhs;
    return result;
}
inline std::string VL_REPLICATEN_NNI(const std::string& lhs, IData rep) VL_PURE {
    return VL_REPLICATEN_NNQ(lhs, rep);
}

inline IData VL_LEN_IN(const std::string& ld) { return static_cast<IData>(ld.length()); }
extern std::string VL_TOLOWER_NN(const std::string& ld) VL_PURE;
extern std::string VL_TOUPPER_NN(const std::string& ld) VL_PURE;

extern IData VL_FERROR_IN(IData fpi, std::string& outputr) VL_MT_SAFE;
extern IData VL_FERROR_IW(IData fpi, int obits, WDataOutPAny outwp) VL_MT_SAFE;
extern IData VL_FOPEN_NN(const std::string& filename, const std::string& mode) VL_MT_SAFE;
extern IData VL_FOPEN_MCD_N(const std::string& filename) VL_MT_SAFE;
extern void VL_READMEM_N(bool hex, int bits, QData depth, int array_lsb,
                         const std::string& filename, void* memp, QData start,
                         QData end) VL_MT_SAFE;
extern void VL_WRITEMEM_N(bool hex, int bits, QData depth, int array_lsb,
                          const std::string& filename, const void* memp, QData start,
                          QData end) VL_MT_SAFE;
extern IData VL_SSCANF_INNX(int lbits, const std::string& ld, const std::string& format, int argc,
                            ...) VL_MT_SAFE;
extern void VL_TIMEFORMAT_IINI(bool hasUnits, int units, bool hasPrecision, int precision,
                               bool hasSuffix, const std::string& suffix, bool hasWidth, int width,
                               VerilatedContext* contextp) VL_MT_SAFE;
extern IData VL_VALUEPLUSARGS_INW(int rbits, const std::string& ld, WDataOutPAny rwp) VL_MT_SAFE;
inline IData VL_VALUEPLUSARGS_IND(int rbits, const std::string& ld, double& rdr) VL_MT_SAFE {
    VlWide<2> rwp;
    const IData got = VL_VALUEPLUSARGS_INW(rbits, ld, rwp);
    if (got) rdr = VL_CVT_D_Q(VL_SET_QW(rwp.aval()));
    return got;
}
inline IData VL_VALUEPLUSARGS_INI(int rbits, const std::string& ld, CData& rdr) VL_MT_SAFE {
    VlWide<2> rwp;
    const IData got = VL_VALUEPLUSARGS_INW(rbits, ld, rwp);
    if (got) rdr = rwp[0];
    return got;
}
inline IData VL_VALUEPLUSARGS_INI(int rbits, const std::string& ld, SData& rdr) VL_MT_SAFE {
    VlWide<2> rwp;
    const IData got = VL_VALUEPLUSARGS_INW(rbits, ld, rwp);
    if (got) rdr = rwp[0];
    return got;
}
inline IData VL_VALUEPLUSARGS_INI(int rbits, const std::string& ld, IData& rdr) VL_MT_SAFE {
    VlWide<2> rwp;
    const IData got = VL_VALUEPLUSARGS_INW(rbits, ld, rwp);
    if (got) rdr = rwp[0];
    return got;
}
inline IData VL_VALUEPLUSARGS_INQ(int rbits, const std::string& ld, QData& rdr) VL_MT_SAFE {
    VlWide<2> rwp;
    const IData got = VL_VALUEPLUSARGS_INW(rbits, ld, rwp);
    if (got) rdr = VL_SET_QW(rwp.aval());
    return got;
}
inline IData VL_VALUEPLUSARGS_INQ(int rbits, const std::string& ld, double& rdr) VL_MT_SAFE {
    VlWide<2> rwp;
    const IData got = VL_VALUEPLUSARGS_INW(rbits, ld, rwp);
    if (got) rdr = VL_CVT_D_Q(VL_SET_QW(rwp.aval()));
    return got;
}
extern IData VL_VALUEPLUSARGS_INN(int, const std::string& ld, std::string& rdr) VL_MT_SAFE;

uint64_t VL_MURMUR64_HASH(const char* key) VL_PURE;

//======================================================================

#endif  // Guard
