// -*- mode: C++; c-file-style: "cc-mode" -*-
//=============================================================================
//
// Code available from: https://verilator.org
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2001-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//=============================================================================
//
// Verilated tracing implementation code template common to all formats.
// This file is included by the format-specific implementations and
// should not be used otherwise.
//
//=============================================================================

// clang-format off

#ifndef VL_CPPCHECK
// Calling .h files must define before including this:
//  VL_SUB_T as the sub-class e.g. VerilatedVcd
//  VL_BUF_T as the buffer class e.g. VerilatedVcdBuffer
#if !defined(VL_SUB_T) || !defined(VL_BUF_T)
# error "This file should be included in trace format implementations"
#endif

#include "verilated_intrinsics.h"
#include "verilated_threads.h"
#include "verilated_trace.h"
#include <algorithm>
#include <cstring>

// clang-format on

// Values, and slices of packed values, are located assuming a little endian host
#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "Tracing requires a little endian host");
#endif

//=============================================================================
// Static utility functions

// Return filename with each "$VERILATOR_FORMAT" replaced by the trace format name.
static std::string expandFilename(const char* filenamep, const char* formatp) VL_PURE {
    static constexpr const char* const FMT = "$VERILATOR_FORMAT";
    std::string filename = filenamep;
    size_t pos = 0;
    while ((pos = filename.find(FMT, pos)) != std::string::npos) {
        const size_t endPos = pos + std::strlen(FMT);
        if (endPos < filename.size()
            && (std::isalnum(static_cast<unsigned char>(filename[endPos]))
                || filename[endPos] == '_')) {
            pos = endPos;
        } else {
            filename.replace(pos, std::strlen(FMT), formatp);
            pos += std::strlen(formatp);
        }
    }
    return filename;
}

// Must match a whole prefix of hierarchy levels, e.g. "t" does not match "top"
static bool isHierPrefix(const std::string& hier, const std::string& name) VL_PURE {
    if (name.compare(0, hier.size(), hier) != 0) return false;
    if (name.size() > hier.size() && name[hier.size()] != '.') return false;
    return true;
}

static double timescaleToDouble(const char* unitp) VL_PURE {
    char* endp = nullptr;
    double value = std::strtod(unitp, &endp);
    // On error so we allow just "ns" to return 1e-9.
    if (value == 0.0 && endp == unitp) value = 1;
    unitp = endp;
    for (; *unitp && std::isspace(*unitp); ++unitp) {}
    switch (*unitp) {
    case 's': value *= 1e0; break;
    case 'm': value *= 1e-3; break;
    case 'u': value *= 1e-6; break;
    case 'n': value *= 1e-9; break;
    case 'p': value *= 1e-12; break;
    case 'f': value *= 1e-15; break;
    case 'a': value *= 1e-18; break;
    }
    return value;
}

#ifdef VL_HAVE_SSE2
static inline unsigned vlTraceCtz32(uint32_t mask) VL_PURE {
#if defined(__GNUC__) || defined(__clang__)
    return static_cast<unsigned>(__builtin_ctz(mask));
#else
    return static_cast<unsigned>(VL_COUNTONES_I((mask & (~mask + 1U)) - 1U));
#endif
}
#endif

static inline unsigned vlTraceCtz64(uint64_t mask) VL_PURE {
#if defined(__GNUC__) || defined(__clang__)
    return static_cast<unsigned>(__builtin_ctzll(mask));
#else
    return static_cast<unsigned>(VL_COUNTONES_Q((mask & (~mask + 1ULL)) - 1ULL));
#endif
}

//=========================================================================
// Hierarchy building

template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::addSignal(const char* namep, const VlRtmdVarType& varType,
                                                   const VlRtmdDataType& dtype,
                                                   const VlRtmdActSet& actSet, const void* datap,
                                                   uint32_t lsb) VL_MT_UNSAFE {
    const uint32_t bits = dtype.width();

    // Aliases of the same value share the same code
    const auto pair = m_codes.emplace(std::make_tuple(datap, lsb, bits), m_nextCode);
    const uint32_t code = pair.first->second;

    // If the value is not already in the map, it is a new signal, allocate it
    if (pair.second) {
        // Need one code per word
        m_nextCode += VL_WORDS_I(bits);
        // Need to know max bits for buffer sizing
        m_maxBits = std::max(m_maxBits, bits);
        // Record the value to dump, with the others of the same activity set, stored the same
        // way. Slices are grouped by the storage kind of their enclosing packed value.
        const StorageKind storage = dtype.storageKind();
        const DumpKind dumpKind = dumpKindOf(storage, bits);
        const auto makeWhole = [&](const void* addrp) -> Whole {
            Whole w{};
            w.m_datap = addrp;
            w.m_code = code;
            if (dumpKind == DumpKind::BIT1 || dumpKind == DumpKind::CDATA
                || dumpKind == DumpKind::SDATA) {
                w.m_small.m_old = 0;
                w.m_small.m_bits = static_cast<uint8_t>(bits);
            } else {
                w.m_bits = bits;
            }
            return w;
        };
        // If a slice exactly fills its storage, which is aligned, then extraction is pointer math
        const auto sliceIsWhole = [bits, lsb]() {
            // A wide slice of whole words, starting on a word
            if (bits > VL_QUADSIZE) return (bits % VL_EDATASIZE == 0) && (lsb % VL_EDATASIZE == 0);
            // A narrow slice exactly filling its storage, starting on a byte. Loaded unaligned.
            const bool fills = bits == VL_BYTESIZE || bits == VL_SHORTSIZE || bits == VL_IDATASIZE
                               || bits == VL_QUADSIZE;
            return fills && lsb % VL_BYTESIZE == 0;
        };
        if (lsb == NOLSB) {
            m_groupMap[actSet][dumpKind].m_wholes.push_back(makeWhole(datap));
        } else if (sliceIsWhole()) {
            // Dumped as the whole value at the byte holding its lowest bit (little endian)
            const uint8_t* const bytep = static_cast<const uint8_t*>(datap) + lsb / VL_BYTESIZE;
            m_groupMap[actSet][dumpKind].m_wholes.push_back(makeWhole(bytep));
        } else {
            const StorageKind valueStorage = VlRtmdDataType::storageKind(m_packedBits);
            m_groupMap[actSet][sliceDumpKindOf(valueStorage)].m_slices.push_back(
                {datap, code, bits, lsb, m_packedBits, dumpKind});
        }
    }

    self()->declareSignal(code, namep, varType, dtype);
}

template <>
bool VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpvarsMatch(const std::string& name,
                                                       bool isScope) const {
    for (const auto& item : m_dumpvars) {
        const int dumpvarsLevel = item.first;
        const std::string& hier = item.second;
        if (isScope && isHierPrefix(name, hier)) return true;
        if (!isHierPrefix(hier, name)) continue;
        // A signal inside a scope needs one more level
        const int levels = std::count(name.begin() + hier.size(), name.end(), '.');
        if (levels + isScope > dumpvarsLevel) continue;
        return true;
    }
    return false;
}

template <>
bool VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpvarsReachable() const {
    if (m_dumpvars.empty()) return true;  // Everything is selected
    const std::string path = pathName();
    return path.empty() || dumpvarsMatch(path, true);
}

template <>
bool VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpvarsSelected(const char* namep) const {
    if (m_dumpvars.empty()) return true;  // Everything is selected
    const std::string path = pathName();
    const std::string name = path.empty() ? namep : path + '.' + namep;
    return dumpvarsMatch(name, false);
}

template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::traceInit() VL_MT_UNSAFE {
    // Without VerilatedContext::trace, trace the context of the opening thread
    if (!m_contextp) m_contextp = Verilated::threadContextp();

    // Context needs to be set to calculate unused signals
    if (!m_contextp->calcUnusedSigs()) {
        VL_FATAL_MT("", 0, "",
                    "Turning on wave traces requires VerilatedContext::traceEverOn(true) call "
                    "before time 0.");
    }

    // Note: It is possible to re-open a trace file (VCD in particular),
    // so we must reset the next code here, but it must have the same number
    // of codes on re-open
    const uint32_t expectedCodes = m_nextCode;
    m_nextCode = 1;
    m_maxBits = 0;

    m_groupVec.clear();
    m_modelps.clear();

    // Declare all enum types, in all models, before the signals that reference them
    bool anyTraced = false;
    bool anyParallel = false;
    for (const std::pair<const std::string, VerilatedModel*>& pair : m_contextp->models()) {
        const VlRtmd* const rtmdp = pair.second->rtmd();
        if (!rtmdp) continue;
        anyTraced |= rtmdp->m_opt.m_trace;
        anyParallel |= rtmdp->m_opt.m_traceParallel;
        m_modelps.push_back(pair.second);
        for (uint32_t i = 0;; ++i) {
            const VlRtmdDataTypeRow& typeRow = rtmdp->dataTypeRow(i);
            if (typeRow.isEnd()) break;
            if (typeRow.enump()) self()->declareEnum(rtmdp->dataType(i));
        }
    }
    // At least one model must be Verilated for tracing (though technically could still trace
    // whatever is available via the RTMD at this point, if present). If at least one model
    // requests parallel tracing, then use it, if the format can.
    if (!anyTraced) {
        VL_FATAL_MT("", 0, "",
                    "Testbench C call to 'VerilatedContext::trace()' requires model(s) "
                    "Verilated with a '--trace-*' option");
    }

    // Declare the hierarchy of all models, see the VlRtmdHierListener methods in verilated_trace.h
    walkContext(*m_contextp);
    m_codes.clear();

    // If reopen, check that the number of codes is the same as the previous dump
    if (expectedCodes && m_nextCode != expectedCodes) {
        VL_FATAL_MT(__FILE__, __LINE__, "",
                    "Reopening trace file with different number of signals");
    }

    // Keep the groups in the order of their activity sets, then how they are dumped
    for (auto& actSetPair : m_groupMap) {
        for (auto& kindPair : actSetPair.second) {
            Group& group = kindPair.second;
            group.m_dumpKind = kindPair.first;
            m_groupVec.emplace_back(actSetPair.first, std::move(group));
        }
    }
    m_groupMap.clear();

    // Dump the values of a group in address order, for better locality
    for (auto& group : m_groupVec) {
        std::vector<Whole>& wholes = group.second.m_wholes;
        std::sort(wholes.begin(), wholes.end(), [](const Whole& a, const Whole& b) {  //
            return a.m_datap < b.m_datap;
        });
        std::vector<Slice>& slices = group.second.m_slices;
        std::sort(slices.begin(), slices.end(), [](const Slice& a, const Slice& b) {
            if (a.m_datap != b.m_datap) return a.m_datap < b.m_datap;
            if (a.m_valueBits != b.m_valueBits) return a.m_valueBits < b.m_valueBits;
            return a.m_lsb < b.m_lsb;
        });
    }

    // Dump in parallel using each thread of the context, one shard each
    const uint32_t nShards
        = anyParallel && parallelCapable()
              ? static_cast<uint32_t>(
                    static_cast<VlThreadPool*>(m_contextp->threadPoolp())->numThreads())
                    + 1
              : 1;

    // Split the groups into contiguous shards of about the same number of codes, splitting
    // groups at shard boundaries (keeping all slices of a packed value together). Codes start
    // from 1.
    const uint32_t maxCodes = std::max((m_nextCode - 1 + nShards - 1) / nShards, 1U);
    // Codes of the value 'i' of a group, the whole values first, then the slices
    const auto valueCodes = [](const Group& group, size_t i) -> uint32_t {
        const size_t nWholes = group.m_wholes.size();
        const uint32_t bits = i < nWholes ? wholeBits(group.m_wholes[i], group.m_dumpKind)
                                          : group.m_slices[i - nWholes].m_bits;
        return VL_WORDS_I(bits);
    };
    std::vector<std::pair<VlRtmdActSet, Group>> groupVec;
    m_shards.clear();
    m_shards.emplace_back();
    uint32_t shardCodes = 0;  // Codes in the last shard
    for (std::pair<VlRtmdActSet, Group>& pair : m_groupVec) {
        Group& group = pair.second;
        while (true) {
            // The number of values of the group that fit in the last shard, which holds at
            // least one value, or all of them if no more shards can be added
            const size_t nValues = group.m_wholes.size() + group.m_slices.size();
            size_t n = 0;
            if (m_shards.size() == nShards) {
                n = nValues;
            } else {
                for (; n < nValues; ++n) {
                    const uint32_t codes = valueCodes(group, n);
                    if (shardCodes && shardCodes + codes > maxCodes) break;
                    shardCodes += codes;
                }
                // Keep all slices of a packed value together in one shard
                const size_t nWholes = group.m_wholes.size();
                if (n > nWholes && n < nValues) {
                    const size_t sIdx = n - nWholes;
                    const void* const splitDatap = group.m_slices[sIdx].m_datap;
                    const uint32_t splitBits = group.m_slices[sIdx].m_valueBits;
                    while (n < nValues && group.m_slices[n - nWholes].m_datap == splitDatap
                           && group.m_slices[n - nWholes].m_valueBits == splitBits) {
                        shardCodes += valueCodes(group, n);
                        ++n;
                    }
                }
            }
            // All fit, continue with the next group
            if (n == nValues) {
                groupVec.emplace_back(pair.first, std::move(group));
                break;
            }
            // Move the values that fit to a group of their own, in the last shard
            if (n) {
                const size_t nWholes = std::min(n, group.m_wholes.size());
                const auto wholesEnd = group.m_wholes.begin() + nWholes;
                const auto slicesEnd = group.m_slices.begin() + (n - nWholes);
                Group first{};
                first.m_dumpKind = group.m_dumpKind;
                first.m_wholes.assign(group.m_wholes.begin(), wholesEnd);
                first.m_slices.assign(group.m_slices.begin(), slicesEnd);
                groupVec.emplace_back(pair.first, std::move(first));
                group.m_wholes.erase(group.m_wholes.begin(), wholesEnd);
                group.m_slices.erase(group.m_slices.begin(), slicesEnd);
            }
            // Start the next shard
            m_shards.back().m_end = groupVec.size();
            m_shards.emplace_back();
            m_shards.back().m_begin = groupVec.size();
            shardCodes = 0;
        }
    }
    m_shards.back().m_end = groupVec.size();
    m_groupVec = std::move(groupVec);

    // Build ContigRuns, SliceBlocks, and sequential previous-value storage per group (disjoint per
    // shard)
    for (auto& pair : m_groupVec) {
        Group& group = pair.second;
        if (!group.m_wholes.empty()) {
            const size_t elemBytes
                = (group.m_dumpKind == DumpKind::BIT1 || group.m_dumpKind == DumpKind::CDATA) ? 1
                  : group.m_dumpKind == DumpKind::SDATA                                       ? 2
                  : group.m_dumpKind == DumpKind::IDATA                                       ? 4
                  : group.m_dumpKind == DumpKind::QDATA                                       ? 8
                                                                                              : 0;
            if (elemBytes) {
                const size_t minRunCount = std::max<size_t>(2, 8 / elemBytes);
                std::vector<Whole> scattered;
                const size_t nW = group.m_wholes.size();
                size_t i = 0;
                while (i < nW) {
                    const uint8_t* const basep
                        = static_cast<const uint8_t*>(group.m_wholes[i].m_datap);
                    size_t j = i + 1;
                    while (j < nW
                           && static_cast<const uint8_t*>(group.m_wholes[j].m_datap)
                                  == basep + (j - i) * elemBytes) {
                        ++j;
                    }
                    const size_t runLen = j - i;
                    if (runLen >= minRunCount) {
                        const uint32_t metaOff = static_cast<uint32_t>(group.m_contigCodes.size());
                        const uint32_t oldOff
                            = static_cast<uint32_t>(group.m_contigOldBytes.size());
                        group.m_contigRuns.push_back(
                            {basep, static_cast<uint32_t>(runLen), metaOff, oldOff});
                        for (size_t k = i; k < j; ++k) {
                            group.m_contigCodes.push_back(group.m_wholes[k].m_code);
                            if (group.m_dumpKind != DumpKind::BIT1) {
                                group.m_contigBits.push_back(static_cast<uint8_t>(
                                    wholeBits(group.m_wholes[k], group.m_dumpKind)));
                            }
                        }
                        group.m_contigOldBytes.resize(oldOff + runLen * elemBytes, 0);
                    } else {
                        for (size_t k = i; k < j; ++k) scattered.push_back(group.m_wholes[k]);
                    }
                    i = j;
                }
                if (!group.m_contigRuns.empty()) group.m_wholes = std::move(scattered);
            }
            switch (group.m_dumpKind) {
            case DumpKind::BIT1:
            case DumpKind::CDATA:
            case DumpKind::SDATA:
            case DumpKind::EVENT: break;
            case DumpKind::IDATA: group.m_wholeOld32.assign(group.m_wholes.size(), 0); break;
            case DumpKind::QDATA:
            case DumpKind::DOUBLE: group.m_wholeOld64.assign(group.m_wholes.size(), 0); break;
            case DumpKind::WDATA: {
                size_t totalWords = 0;
                for (const Whole& w : group.m_wholes) totalWords += VL_WORDS_I(w.m_bits);
                group.m_wholeOld32.assign(totalWords, 0);
                break;
            }
            default: break;
            }
        }
        if (!group.m_slices.empty()) {
            group.m_sliceItems.reserve(group.m_slices.size());
            size_t oldWords32 = 0;
            size_t oldWords64 = 0;
            size_t i = 0;
            while (i < group.m_slices.size()) {
                const void* const datap = group.m_slices[i].m_datap;
                const uint32_t valueBits = group.m_slices[i].m_valueBits;
                const uint32_t sliceBegin = static_cast<uint32_t>(group.m_sliceItems.size());
                while (i < group.m_slices.size() && group.m_slices[i].m_datap == datap
                       && group.m_slices[i].m_valueBits == valueBits) {
                    const Slice& s = group.m_slices[i];
                    group.m_sliceItems.push_back({s.m_code, s.m_bits, s.m_lsb, s.m_dumpKind});
                    ++i;
                }
                const uint32_t sliceEnd = static_cast<uint32_t>(group.m_sliceItems.size());
                uint32_t oldOff = 0;
                if (group.m_dumpKind == DumpKind::SLICE_WDATA) {
                    oldOff = static_cast<uint32_t>(oldWords32);
                    oldWords32 += VL_WORDS_I(valueBits);
                } else {
                    oldOff = static_cast<uint32_t>(oldWords64);
                    ++oldWords64;
                }
                group.m_sliceBlocks.push_back({datap, valueBits, sliceBegin, sliceEnd, oldOff});
            }
            if (oldWords32) group.m_wholeOld32.assign(oldWords32, 0);
            if (oldWords64) group.m_wholeOld64.assign(oldWords64, 0);
            std::vector<Slice>{}.swap(group.m_slices);
        }
    }

    // Build per-shard non-empty activity spans and per-model low-64 activity flag masks
    m_modelMaxFlags.assign(m_modelps.size(), 0);
    m_modelActMasks.assign(m_modelps.size(), 0);
    const auto findModelIdx = [&](const VlRtmd* rtmdp) -> uint32_t {
        for (size_t idx = 0; idx < m_modelps.size(); ++idx) {
            if (m_modelps[idx]->rtmd() == rtmdp) return static_cast<uint32_t>(idx);
        }
        return 0;
    };
    for (Shard& shard : m_shards) {
        // Room in each shard for extracting new + old wide slices
        shard.m_wideSlice.resize(2 * VL_WORDS_I(m_maxBits));
        shard.m_activeSpans.clear();
        size_t idx = shard.m_begin;
        while (idx < shard.m_end) {
            const VlRtmdActSet& actSet = m_groupVec[idx].first;
            size_t spanEnd = idx + 1;
            while (spanEnd < shard.m_end && m_groupVec[spanEnd].first == actSet) ++spanEnd;
            if (!actSet.isEmpty()) {
                ActSpan span{actSet, idx, spanEnd, 0, 0, actSet.isAlwaysActive()};
                if (!span.m_alwaysActive) {
                    const VlRtmd* const rtmdp = actSet.rtmdp();
                    span.m_modelIdx = findModelIdx(rtmdp);
                    const VlRtmdActSetRow::Range r = actSet.range();
                    uint64_t mask = 0;
                    bool allFit64 = true;
                    for (uint32_t k = r.m_begin; k != r.m_end; ++k) {
                        const uint32_t flag = rtmdp->m_actSetsTabp[k].flag().m_flag;
                        if (flag + 1 > m_modelMaxFlags[span.m_modelIdx]) {
                            m_modelMaxFlags[span.m_modelIdx] = flag + 1;
                        }
                        if (flag < 64) {
                            mask |= (uint64_t{1} << flag);
                        } else {
                            allFit64 = false;
                        }
                    }
                    span.m_flagMask = allFit64 ? mask : 0;
                }
                shard.m_activeSpans.push_back(span);
            }
            idx = spanEnd;
        }
    }

    // Pre-allocate parallel worker descriptors once
    m_workerData.clear();
    if (parallel()) {
        m_workerData.reserve(m_shards.size());
        for (Shard& shard : m_shards) {
            m_workerData.push_back(std::make_unique<ParallelWorkerData>(*this, shard));
        }
    }

    // Set callback so flush/abort will flush this file
    Verilated::addFlushCb(onFlush, this);
    Verilated::addExitCb(onExit, this);
}

//=========================================================================
// Internals available to format-specific implementations

template <>
std::string VerilatedTrace<VL_SUB_T, VL_BUF_T>::timeResStr() const {
    return vl_timescaled_double(m_timeRes);
}

//=========================================================================
// External interface to client code

template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::set_time_unit(const char*) VL_MT_SAFE {}
template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::set_time_unit(const std::string&) VL_MT_SAFE {}
template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::set_time_resolution(const char* unitp) VL_MT_SAFE {
    m_timeRes = timescaleToDouble(unitp);
}
template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::set_time_resolution(const std::string& unit) VL_MT_SAFE {
    set_time_resolution(unit.c_str());
}
template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpvars(int level, const std::string& hier) VL_MT_SAFE {
    if (level == 0) {
        m_dumpvars.clear();  // empty = everything on
    } else {
        m_dumpvars.emplace_back(level, hier);
    }
}

//=========================================================================
// Primitives converting binary values to strings...

// All of these take a destination pointer where the string will be emitted,
// and a value to convert. There are a couple of variants for efficiency.

inline void cvtCDataToStr(char* dstp, CData value) {
#ifdef VL_HAVE_SSE2
    // Similar to cvtSDataToStr but only the bottom 8 byte lanes are used
    const __m128i a = _mm_cvtsi32_si128(value);
    const __m128i b = _mm_unpacklo_epi8(a, a);
    const __m128i c = _mm_shufflelo_epi16(b, 0);
    const __m128i m = _mm_set1_epi64x(0x0102040810204080);
    const __m128i d = _mm_cmpeq_epi8(_mm_and_si128(c, m), m);
    const __m128i result = _mm_sub_epi8(_mm_set1_epi8('0'), d);
    _mm_storel_epi64(reinterpret_cast<__m128i*>(dstp), result);
#else
    dstp[0] = '0' | static_cast<char>((value >> 7) & 1);
    dstp[1] = '0' | static_cast<char>((value >> 6) & 1);
    dstp[2] = '0' | static_cast<char>((value >> 5) & 1);
    dstp[3] = '0' | static_cast<char>((value >> 4) & 1);
    dstp[4] = '0' | static_cast<char>((value >> 3) & 1);
    dstp[5] = '0' | static_cast<char>((value >> 2) & 1);
    dstp[6] = '0' | static_cast<char>((value >> 1) & 1);
    dstp[7] = '0' | static_cast<char>(value & 1);
#endif
}

inline void cvtSDataToStr(char* dstp, SData value) {
#ifdef VL_HAVE_SSE2
    // We want each bit in the 16-bit input value to end up in a byte lane
    // within the 128-bit XMM register. Note that x86 is little-endian and we
    // want the MSB of the input at the low address, so we will bit-reverse
    // at the same time.

    // Put value in bottom of 128-bit register a[15:0] = value
    const __m128i a = _mm_cvtsi32_si128(value);
    // Interleave bytes with themselves
    // b[15: 0] = {2{a[ 7:0]}} == {2{value[ 7:0]}}
    // b[31:16] = {2{a[15:8]}} == {2{value[15:8]}}
    const __m128i b = _mm_unpacklo_epi8(a, a);
    // Shuffle bottom 64 bits, note swapping high bytes with low bytes
    // c[31: 0] = {2{b[31:16]}} == {4{value[15:8}}
    // c[63:32] = {2{b[15: 0]}} == {4{value[ 7:0}}
    const __m128i c = _mm_shufflelo_epi16(b, 0x05);
    // Shuffle whole register
    // d[ 63: 0] = {2{c[31: 0]}} == {8{value[15:8}}
    // d[126:54] = {2{c[63:32]}} == {8{value[ 7:0}}
    const __m128i d = _mm_shuffle_epi32(c, 0x50);
    // Test each bit within the bytes, this sets each byte lane to 0
    // if the bit for that lane is 0 and to 0xff if the bit is 1.
    const __m128i m = _mm_set1_epi64x(0x0102040810204080);
    const __m128i e = _mm_cmpeq_epi8(_mm_and_si128(d, m), m);
    // Convert to ASCII by subtracting the masks from ASCII '0':
    // '0' - 0 is '0', '0' - -1 is '1'
    const __m128i result = _mm_sub_epi8(_mm_set1_epi8('0'), e);
    // Store the 16 characters to the un-aligned buffer
    _mm_storeu_si128(reinterpret_cast<__m128i*>(dstp), result);
#else
    cvtCDataToStr(dstp, value >> 8);
    cvtCDataToStr(dstp + 8, value);
#endif
}

inline void cvtIDataToStr(char* dstp, IData value) {
#ifdef VL_HAVE_AVX2
    // Similar to cvtSDataToStr but the bottom 16-bits are processed in the
    // top half of the YMM registers
    const __m256i a = _mm256_insert_epi32(_mm256_undefined_si256(), value, 0);
    const __m256i b = _mm256_permute4x64_epi64(a, 0);
    const __m256i s = _mm256_set_epi8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
                                      2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3);
    const __m256i c = _mm256_shuffle_epi8(b, s);
    const __m256i m = _mm256_set1_epi64x(0x0102040810204080);
    const __m256i d = _mm256_cmpeq_epi8(_mm256_and_si256(c, m), m);
    const __m256i result = _mm256_sub_epi8(_mm256_set1_epi8('0'), d);
    _mm256_storeu_si256(reinterpret_cast<__m256i*>(dstp), result);
#else
    cvtSDataToStr(dstp, value >> 16);
    cvtSDataToStr(dstp + 16, value);
#endif
}

inline void cvtQDataToStr(char* dstp, QData value) {
    cvtIDataToStr(dstp, value >> 32);
    cvtIDataToStr(dstp + 32, value);
}

#define cvtEDataToStr cvtIDataToStr

//=========================================================================
// VerilatedTraceBuffer

template <>
VerilatedTraceBuffer<VL_BUF_T>::VerilatedTraceBuffer(Trace& owner)
    : VL_BUF_T{owner} {}

//=========================================================================
// Cold emit helpers (out-of-line so hot change-detection loops stay compact)

template <>
VL_ATTR_NOINLINE void VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitBitCold(Buffer* bufp, uint32_t code,
                                                                      CData val) VL_MT_UNSAFE {
    bufp->emitBit(code, val);
}

template <>
VL_ATTR_NOINLINE void VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitCDataCold(Buffer* bufp,
                                                                        uint32_t code, CData val,
                                                                        int bits) VL_MT_UNSAFE {
    bufp->emitCData(code, val, bits);
}

template <>
VL_ATTR_NOINLINE void VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitSDataCold(Buffer* bufp,
                                                                        uint32_t code, SData val,
                                                                        int bits) VL_MT_UNSAFE {
    bufp->emitSData(code, val, bits);
}

template <>
VL_ATTR_NOINLINE void VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitIDataCold(Buffer* bufp,
                                                                        uint32_t code, IData val,
                                                                        int bits) VL_MT_UNSAFE {
    bufp->emitIData(code, val, bits);
}

template <>
VL_ATTR_NOINLINE void VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitQDataCold(Buffer* bufp,
                                                                        uint32_t code, QData val,
                                                                        int bits) VL_MT_UNSAFE {
    bufp->emitQData(code, val, bits);
}

template <>
VL_ATTR_NOINLINE void
VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitWDataCold(Buffer* bufp, uint32_t code, const EData* valp,
                                                  int bits) VL_MT_UNSAFE {
    bufp->emitWData(code, WDataInP::external(valp), bits);
}

template <>
VL_ATTR_NOINLINE void VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitDoubleCold(Buffer* bufp,
                                                                         uint32_t code,
                                                                         double val) VL_MT_UNSAFE {
    bufp->emitDouble(code, val);
}

template <>
VL_ATTR_NOINLINE void
VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitEventCold(Buffer* bufp, uint32_t code) VL_MT_UNSAFE {
    bufp->emitEvent(code);
}

template <>
VL_ATTR_NOINLINE void
VerilatedTrace<VL_SUB_T, VL_BUF_T>::emitSliceSmallCold(Buffer* bufp, const SliceItem& item,
                                                       QData val) VL_MT_UNSAFE {
    const int bits = static_cast<int>(item.m_bits);
    switch (item.m_dumpKind) {
    case DumpKind::BIT1: bufp->emitBit(item.m_code, static_cast<CData>(val)); break;
    case DumpKind::CDATA: bufp->emitCData(item.m_code, static_cast<CData>(val), bits); break;
    case DumpKind::SDATA: bufp->emitSData(item.m_code, static_cast<SData>(val), bits); break;
    case DumpKind::IDATA: bufp->emitIData(item.m_code, static_cast<IData>(val), bits); break;
    case DumpKind::QDATA: bufp->emitQData(item.m_code, val, bits); break;
    default: break;
    }
}

//=========================================================================
// Dumping

template <>
template <bool T_Full, VlRtmdDataType::StorageKind T_Value>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpSliceBlocks(Buffer* bufp, Group& group,
                                                         EData* wideSlicep) VL_MT_UNSAFE {
    const SliceItem* const items = group.m_sliceItems.data();
    if VL_CONSTEXPR_CXX17 (T_Value == StorageKind::WDATA) {
        uint32_t* const baseOldp = group.m_wholeOld32.data();
        for (const SliceBlock& block : group.m_sliceBlocks) {
            const int valueBits = static_cast<int>(block.m_valueBits);
            const int valueWords = VL_WORDS_I(valueBits);
            const EData* const curp = static_cast<const EData*>(block.m_datap);
            uint32_t* const oldp = baseOldp + block.m_oldOffset;
            const EData topMask = VL_MASK_E(valueBits);
            if VL_CONSTEXPR_CXX17 (!T_Full) {
                bool anyChanged = false;
                int w = 0;
#ifdef VL_HAVE_SSE2
                for (; w + 4 <= valueWords - 1; w += 4) {
                    const __m128i cv = _mm_loadu_si128(reinterpret_cast<const __m128i*>(curp + w));
                    const __m128i ov = _mm_loadu_si128(reinterpret_cast<const __m128i*>(oldp + w));
                    if (VL_UNLIKELY(_mm_movemask_epi8(_mm_cmpeq_epi8(cv, ov)) != 0xFFFF)) {
                        anyChanged = true;
                        break;
                    }
                }
#endif
                if (!anyChanged) {
                    for (; w < valueWords - 1; ++w) {
                        if (VL_UNLIKELY(curp[w] ^ oldp[w])) {
                            anyChanged = true;
                            break;
                        }
                    }
                }
                if (!anyChanged
                    && VL_UNLIKELY(((curp[valueWords - 1] & topMask) != oldp[valueWords - 1]))) {
                    anyChanged = true;
                }
                if (!anyChanged) continue;
            }
            for (uint32_t idx = block.m_sliceBegin; idx < block.m_sliceEnd; ++idx) {
                const SliceItem& s = items[idx];
                const int bits = static_cast<int>(s.m_bits);
                if (VL_LIKELY(s.m_dumpKind != DumpKind::WDATA)) {
                    const uint32_t firstWord = VL_BITWORD_E(s.m_lsb);
                    const uint32_t lastWord = VL_BITWORD_E(s.m_lsb + s.m_bits - 1);
                    if (VL_LIKELY(firstWord == lastWord)) {
                        const uint32_t shift = VL_BITBIT_E(s.m_lsb);
                        const EData mask = VL_MASK_E(bits);
                        if VL_CONSTEXPR_CXX17 (T_Full) {
                            emitSliceSmallCold(bufp, s, (curp[firstWord] >> shift) & mask);
                        } else {
                            if (VL_UNLIKELY(((curp[firstWord] ^ oldp[firstWord]) >> shift)
                                            & mask)) {
                                emitSliceSmallCold(bufp, s, (curp[firstWord] >> shift) & mask);
                            }
                        }
                    } else {
                        const QData mask = VL_MASK_Q(bits);
                        const QData newVal
                            = VL_SEL_QWII(valueBits, WDataInP::external(curp), s.m_lsb, s.m_bits)
                              & mask;
                        if VL_CONSTEXPR_CXX17 (T_Full) {
                            emitSliceSmallCold(bufp, s, newVal);
                        } else {
                            const QData oldVal = VL_SEL_QWII(valueBits, WDataInP::external(oldp),
                                                             s.m_lsb, s.m_bits)
                                                 & mask;
                            if (VL_UNLIKELY(newVal != oldVal)) {
                                emitSliceSmallCold(bufp, s, newVal);
                            }
                        }
                    }
                } else {
                    const uint32_t firstWord = VL_BITWORD_E(s.m_lsb);
                    const uint32_t lastWord = VL_BITWORD_E(s.m_lsb + s.m_bits - 1);
                    if VL_CONSTEXPR_CXX17 (!T_Full) {
                        bool wordDiff = false;
                        for (uint32_t w = firstWord; w <= lastWord; ++w) {
                            if (VL_UNLIKELY(curp[w] ^ oldp[w])) {
                                wordDiff = true;
                                break;
                            }
                        }
                        if (!wordDiff) continue;
                    }
                    const int sliceWords = VL_WORDS_I(bits);
                    EData* const newSlicep = wideSlicep;
                    VL_SEL_WWII(bits, valueBits, WDataOutP::external(newSlicep),
                                WDataInP::external(curp), s.m_lsb, s.m_bits);
                    if (VL_BITBIT_E(bits)) newSlicep[sliceWords - 1] &= VL_MASK_E(bits);
                    if VL_CONSTEXPR_CXX17 (T_Full) {
                        bufp->emitWData(s.m_code, WDataInP::external(newSlicep), bits);
                    } else {
                        EData* const oldSlicep = wideSlicep + sliceWords;
                        VL_SEL_WWII(bits, valueBits, WDataOutP::external(oldSlicep),
                                    WDataInP::external(oldp), s.m_lsb, s.m_bits);
                        if (VL_BITBIT_E(bits)) oldSlicep[sliceWords - 1] &= VL_MASK_E(bits);
                        for (int w = 0; w < sliceWords; ++w) {
                            if (VL_UNLIKELY(newSlicep[w] ^ oldSlicep[w])) {
                                emitWDataCold(bufp, s.m_code, newSlicep, bits);
                                break;
                            }
                        }
                    }
                }
            }
            std::memcpy(oldp, curp, static_cast<size_t>(valueWords) * sizeof(EData));
            oldp[valueWords - 1] &= topMask;
        }
    } else {
        uint64_t* old64p = group.m_wholeOld64.data();
        for (const SliceBlock& block : group.m_sliceBlocks) {
            QData rawVal = 0;
            if VL_CONSTEXPR_CXX17 (T_Value == StorageKind::CDATA) {
                rawVal = *static_cast<const CData*>(block.m_datap);
            } else if VL_CONSTEXPR_CXX17 (T_Value == StorageKind::SDATA) {
                SData v;
                std::memcpy(&v, block.m_datap, sizeof(v));
                rawVal = v;
            } else if VL_CONSTEXPR_CXX17 (T_Value == StorageKind::IDATA) {
                IData v;
                std::memcpy(&v, block.m_datap, sizeof(v));
                rawVal = v;
            } else if VL_CONSTEXPR_CXX17 (T_Value == StorageKind::QDATA) {
                QData v;
                std::memcpy(&v, block.m_datap, sizeof(v));
                rawVal = v;
            }
            const QData curVal = rawVal & VL_MASK_Q(block.m_valueBits);
            if VL_CONSTEXPR_CXX17 (T_Full) {
                *old64p = curVal;
                for (uint32_t idx = block.m_sliceBegin; idx < block.m_sliceEnd; ++idx) {
                    const SliceItem& s = items[idx];
                    const QData val = (curVal >> s.m_lsb) & VL_MASK_Q(s.m_bits);
                    emitSliceSmallCold(bufp, s, val);
                }
            } else {
                const QData diff = curVal ^ *old64p;
                if (VL_UNLIKELY(diff)) {
                    *old64p = curVal;
                    for (uint32_t idx = block.m_sliceBegin; idx < block.m_sliceEnd; ++idx) {
                        const SliceItem& s = items[idx];
                        const QData mask = VL_MASK_Q(s.m_bits);
                        if (VL_UNLIKELY((diff >> s.m_lsb) & mask)) {
                            emitSliceSmallCold(bufp, s, (curVal >> s.m_lsb) & mask);
                        }
                    }
                }
            }
            ++old64p;
        }
    }
}

template <>
template <bool T_Full, VerilatedTrace<VL_SUB_T, VL_BUF_T>::DumpKind T_DumpKind>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpContigRuns(Buffer* bufp, Group& group) VL_MT_UNSAFE {
    constexpr uint32_t elemBytes = (T_DumpKind == DumpKind::BIT1 || T_DumpKind == DumpKind::CDATA)
                                       ? 1
                                   : T_DumpKind == DumpKind::SDATA ? 2
                                   : T_DumpKind == DumpKind::IDATA ? 4
                                                                   : 8;
    const uint32_t* const allCodes = group.m_contigCodes.data();
    const uint8_t* const allBits = group.m_contigBits.data();
    uint8_t* const allOld = group.m_contigOldBytes.data();

    const auto emitElem = [&](uint32_t metaIdx, const uint8_t* valp) {
        const uint32_t code = allCodes[metaIdx];
        if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::BIT1) {
            if VL_CONSTEXPR_CXX17 (T_Full) {
                bufp->emitBit(code, *valp);
            } else {
                emitBitCold(bufp, code, *valp);
            }
        } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::CDATA) {
            const int bits = allBits[metaIdx];
            if VL_CONSTEXPR_CXX17 (T_Full) {
                bufp->emitCData(code, *valp, bits);
            } else {
                emitCDataCold(bufp, code, *valp, bits);
            }
        } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::SDATA) {
            SData val;
            std::memcpy(&val, valp, sizeof(val));
            const int bits = allBits[metaIdx];
            if VL_CONSTEXPR_CXX17 (T_Full) {
                bufp->emitSData(code, val, bits);
            } else {
                emitSDataCold(bufp, code, val, bits);
            }
        } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::IDATA) {
            IData val;
            std::memcpy(&val, valp, sizeof(val));
            const int bits = allBits[metaIdx];
            if VL_CONSTEXPR_CXX17 (T_Full) {
                bufp->emitIData(code, val, bits);
            } else {
                emitIDataCold(bufp, code, val, bits);
            }
        } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::QDATA) {
            QData val;
            std::memcpy(&val, valp, sizeof(val));
            const int bits = allBits[metaIdx];
            if VL_CONSTEXPR_CXX17 (T_Full) {
                bufp->emitQData(code, val, bits);
            } else {
                emitQDataCold(bufp, code, val, bits);
            }
        }
    };

    for (const ContigRun& run : group.m_contigRuns) {
        const uint8_t* const curp = static_cast<const uint8_t*>(run.m_datap);
        uint8_t* const oldp = allOld + run.m_oldOffset;
        const uint32_t totalBytes = run.m_count * elemBytes;
        const uint32_t metaBase = run.m_metaOffset;
        if VL_CONSTEXPR_CXX17 (T_Full) {
            std::memcpy(oldp, curp, totalBytes);
            for (uint32_t i = 0; i < run.m_count; ++i) {
                emitElem(metaBase + i, curp + i * elemBytes);
            }
            continue;
        }
        uint32_t byteOff = 0;
#ifdef VL_HAVE_SSE2
        while (byteOff + 16 <= totalBytes) {
            const __m128i cur = _mm_loadu_si128(reinterpret_cast<const __m128i*>(curp + byteOff));
            const __m128i old = _mm_loadu_si128(reinterpret_cast<const __m128i*>(oldp + byteOff));
            uint32_t diffMask
                = static_cast<uint32_t>(_mm_movemask_epi8(_mm_cmpeq_epi8(cur, old))) ^ 0xFFFFU;
            if (VL_UNLIKELY(diffMask)) {
                _mm_storeu_si128(reinterpret_cast<__m128i*>(oldp + byteOff), cur);
                const uint32_t baseElem = metaBase + (byteOff / elemBytes);
                do {
                    const unsigned bit = vlTraceCtz32(diffMask);
                    const unsigned elemIdx = elemBytes == 1   ? bit
                                             : elemBytes == 2 ? (bit >> 1)
                                             : elemBytes == 4 ? (bit >> 2)
                                                              : (bit >> 3);
                    const uint32_t clearMask = elemBytes == 1   ? (0x1U << elemIdx)
                                               : elemBytes == 2 ? (0x3U << (elemIdx << 1))
                                               : elemBytes == 4 ? (0xFU << (elemIdx << 2))
                                                                : (0xFFU << (elemIdx << 3));
                    diffMask &= ~clearMask;
                    emitElem(baseElem + elemIdx, curp + byteOff + elemIdx * elemBytes);
                } while (diffMask);
            }
            byteOff += 16;
        }
#endif
        while (byteOff + 8 <= totalBytes) {
            uint64_t curW;
            uint64_t oldW;
            std::memcpy(&curW, curp + byteOff, 8);
            std::memcpy(&oldW, oldp + byteOff, 8);
            uint64_t diff = curW ^ oldW;
            if (VL_UNLIKELY(diff)) {
                std::memcpy(oldp + byteOff, &curW, 8);
                const uint32_t baseElem = metaBase + (byteOff / elemBytes);
                do {
                    const unsigned bIdx = vlTraceCtz64(diff) >> 3;
                    const unsigned elemIdx = elemBytes == 1   ? bIdx
                                             : elemBytes == 2 ? (bIdx >> 1)
                                             : elemBytes == 4 ? (bIdx >> 2)
                                                              : 0;
                    const uint64_t clearMask
                        = elemBytes == 1   ? (uint64_t{0xFF} << (elemIdx << 3))
                          : elemBytes == 2 ? (uint64_t{0xFFFF} << (elemIdx << 4))
                          : elemBytes == 4 ? (uint64_t{0xFFFFFFFF} << (elemIdx << 5))
                                           : ~uint64_t{0};
                    diff &= ~clearMask;
                    emitElem(baseElem + elemIdx, curp + byteOff + elemIdx * elemBytes);
                } while (diff);
            }
            byteOff += 8;
        }
        while (byteOff < totalBytes) {
            bool changed = false;
            for (uint32_t b = 0; b < elemBytes; ++b) {
                if (curp[byteOff + b] != oldp[byteOff + b]) {
                    changed = true;
                    break;
                }
            }
            if (VL_UNLIKELY(changed)) {
                std::memcpy(oldp + byteOff, curp + byteOff, elemBytes);
                emitElem(metaBase + (byteOff / elemBytes), curp + byteOff);
            }
            byteOff += elemBytes;
        }
    }
}

template <>
template <bool T_Full, VerilatedTrace<VL_SUB_T, VL_BUF_T>::DumpKind T_DumpKind>
VL_ATTR_ALWINLINE void
VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpGroupWholes(Buffer* bufp, Group& group) VL_MT_UNSAFE {
    if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::BIT1) {
        if (!group.m_contigRuns.empty()) dumpContigRuns<T_Full, DumpKind::BIT1>(bufp, group);
        for (Whole& whole : group.m_wholes) {
            const CData val = *static_cast<const CData*>(whole.m_datap);
            if VL_CONSTEXPR_CXX17 (T_Full) {
                whole.m_small.m_old = val;
                bufp->emitBit(whole.m_code, val);
            } else if (VL_UNLIKELY(whole.m_small.m_old != val)) {
                whole.m_small.m_old = val;
                emitBitCold(bufp, whole.m_code, val);
            }
        }
    } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::CDATA) {
        if (!group.m_contigRuns.empty()) dumpContigRuns<T_Full, DumpKind::CDATA>(bufp, group);
        for (Whole& whole : group.m_wholes) {
            const CData val = *static_cast<const CData*>(whole.m_datap);
            if VL_CONSTEXPR_CXX17 (T_Full) {
                whole.m_small.m_old = val;
                bufp->emitCData(whole.m_code, val, whole.m_small.m_bits);
            } else if (VL_UNLIKELY(whole.m_small.m_old != val)) {
                whole.m_small.m_old = val;
                emitCDataCold(bufp, whole.m_code, val, whole.m_small.m_bits);
            }
        }
    } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::SDATA) {
        if (!group.m_contigRuns.empty()) dumpContigRuns<T_Full, DumpKind::SDATA>(bufp, group);
        for (Whole& whole : group.m_wholes) {
            SData val;
            std::memcpy(&val, whole.m_datap, sizeof(val));  // Might be unaligned, see addSignal
            if VL_CONSTEXPR_CXX17 (T_Full) {
                whole.m_small.m_old = val;
                bufp->emitSData(whole.m_code, val, whole.m_small.m_bits);
            } else if (VL_UNLIKELY(whole.m_small.m_old != val)) {
                whole.m_small.m_old = val;
                emitSDataCold(bufp, whole.m_code, val, whole.m_small.m_bits);
            }
        }
    } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::IDATA) {
        if (!group.m_contigRuns.empty()) dumpContigRuns<T_Full, DumpKind::IDATA>(bufp, group);
        uint32_t* oldp = group.m_wholeOld32.data();
        for (const Whole& whole : group.m_wholes) {
            IData val;
            std::memcpy(&val, whole.m_datap, sizeof(val));  // Might be unaligned, see addSignal
            if VL_CONSTEXPR_CXX17 (T_Full) {
                *oldp = val;
                bufp->emitIData(whole.m_code, val, static_cast<int>(whole.m_bits));
            } else if (VL_UNLIKELY(*oldp != val)) {
                *oldp = val;
                emitIDataCold(bufp, whole.m_code, val, static_cast<int>(whole.m_bits));
            }
            ++oldp;
        }
    } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::QDATA) {
        if (!group.m_contigRuns.empty()) dumpContigRuns<T_Full, DumpKind::QDATA>(bufp, group);
        uint64_t* oldp = group.m_wholeOld64.data();
        for (const Whole& whole : group.m_wholes) {
            QData val;
            std::memcpy(&val, whole.m_datap, sizeof(val));  // Might be unaligned, see addSignal
            if VL_CONSTEXPR_CXX17 (T_Full) {
                *oldp = val;
                bufp->emitQData(whole.m_code, val, static_cast<int>(whole.m_bits));
            } else if (VL_UNLIKELY(*oldp != val)) {
                *oldp = val;
                emitQDataCold(bufp, whole.m_code, val, static_cast<int>(whole.m_bits));
            }
            ++oldp;
        }
    } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::WDATA) {
        uint32_t* oldp = group.m_wholeOld32.data();
        for (const Whole& whole : group.m_wholes) {
            const int bits = static_cast<int>(whole.m_bits);
            const int words = VL_WORDS_I(bits);
            const EData* const newp = static_cast<const EData*>(whole.m_datap);
            if VL_CONSTEXPR_CXX17 (T_Full) {
                std::memcpy(oldp, newp, static_cast<size_t>(words) * sizeof(EData));
                bufp->emitWData(whole.m_code, WDataInP::external(newp), bits);
            } else {
                for (int i = 0; i < words; ++i) {
                    if (VL_UNLIKELY(oldp[i] ^ newp[i])) {
                        std::memcpy(oldp, newp, static_cast<size_t>(words) * sizeof(EData));
                        emitWDataCold(bufp, whole.m_code, newp, bits);
                        break;
                    }
                }
            }
            oldp += words;
        }
    } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::DOUBLE) {
        uint64_t* oldp = group.m_wholeOld64.data();
        for (const Whole& whole : group.m_wholes) {
            const double val = *static_cast<const double*>(whole.m_datap);
            uint64_t valBits;
            std::memcpy(&valBits, &val, sizeof(valBits));
            if VL_CONSTEXPR_CXX17 (T_Full) {
                *oldp = valBits;
                bufp->emitDouble(whole.m_code, val);
            } else {
                double oldVal;
                std::memcpy(&oldVal, oldp, sizeof(oldVal));
                if (VL_UNLIKELY(oldVal != val)) {
                    *oldp = valBits;
                    emitDoubleCold(bufp, whole.m_code, val);
                }
            }
            ++oldp;
        }
    } else if VL_CONSTEXPR_CXX17 (T_DumpKind == DumpKind::EVENT) {
        for (const Whole& whole : group.m_wholes) {
            const VlEventBase* const valp = static_cast<const VlEventBase*>(whole.m_datap);
            if (valp->isTriggered()) emitEventCold(bufp, whole.m_code);
        }
    }
}

template <>
template <bool T_Full>
VL_ATTR_ALWINLINE void
VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpGroupDispatch(Buffer* bufp, Group& group,
                                                      EData* wideSlicep) VL_MT_UNSAFE {
    // Dispatch on how the values are stored once for the whole group.
    switch (group.m_dumpKind) {
    case DumpKind::BIT1: dumpGroupWholes<T_Full, DumpKind::BIT1>(bufp, group); break;
    case DumpKind::CDATA: dumpGroupWholes<T_Full, DumpKind::CDATA>(bufp, group); break;
    case DumpKind::SDATA: dumpGroupWholes<T_Full, DumpKind::SDATA>(bufp, group); break;
    case DumpKind::IDATA: dumpGroupWholes<T_Full, DumpKind::IDATA>(bufp, group); break;
    case DumpKind::QDATA: dumpGroupWholes<T_Full, DumpKind::QDATA>(bufp, group); break;
    case DumpKind::WDATA: dumpGroupWholes<T_Full, DumpKind::WDATA>(bufp, group); break;
    case DumpKind::DOUBLE: dumpGroupWholes<T_Full, DumpKind::DOUBLE>(bufp, group); break;
    case DumpKind::EVENT: dumpGroupWholes<T_Full, DumpKind::EVENT>(bufp, group); break;
    case DumpKind::SLICE_CDATA:
        dumpSliceBlocks<T_Full, StorageKind::CDATA>(bufp, group, wideSlicep);
        break;
    case DumpKind::SLICE_SDATA:
        dumpSliceBlocks<T_Full, StorageKind::SDATA>(bufp, group, wideSlicep);
        break;
    case DumpKind::SLICE_IDATA:
        dumpSliceBlocks<T_Full, StorageKind::IDATA>(bufp, group, wideSlicep);
        break;
    case DumpKind::SLICE_QDATA:
        dumpSliceBlocks<T_Full, StorageKind::QDATA>(bufp, group, wideSlicep);
        break;
    case DumpKind::SLICE_WDATA:
        dumpSliceBlocks<T_Full, StorageKind::WDATA>(bufp, group, wideSlicep);
        break;
    }
}

template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpX(Buffer* bufp) VL_MT_UNSAFE {
    for (const std::pair<VlRtmdActSet, Group>& pair : m_groupVec) {
        const Group& group = pair.second;
        if (group.m_dumpKind == DumpKind::DOUBLE || group.m_dumpKind == DumpKind::EVENT) {
            continue;  // Has no unknown value
        }
        for (const Whole& whole : group.m_wholes) {
            bufp->emitX(whole.m_code, static_cast<int>(wholeBits(whole, group.m_dumpKind)));
        }
        for (size_t i = 0; i < group.m_contigCodes.size(); ++i) {
            const int bits
                = group.m_dumpKind == DumpKind::BIT1 ? 1 : static_cast<int>(group.m_contigBits[i]);
            bufp->emitX(group.m_contigCodes[i], bits);
        }
        for (const SliceItem& slice : group.m_sliceItems) {
            bufp->emitX(slice.m_code, static_cast<int>(slice.m_bits));
        }
    }
}

template <>
template <bool T_Full>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::dumpShard(Buffer* bufp, Shard& shard) VL_MT_UNSAFE {
    EData* const wideSlicep = shard.m_wideSlice.data();
    if VL_CONSTEXPR_CXX17 (T_Full) {
        // Dump all values
        for (size_t i = shard.m_begin; i < shard.m_end; ++i) {
            dumpGroupDispatch<true>(bufp, m_groupVec[i].second, wideSlicep);
        }
        return;
    }
    // Dump the changed values, skipping empty activity sets and inactive spans.
    const uint64_t* const modelMasksp = m_modelActMasks.data();
    for (const ActSpan& span : shard.m_activeSpans) {
        if (!span.m_alwaysActive) {
            if (VL_LIKELY(span.m_flagMask)) {
                if (!(span.m_flagMask & modelMasksp[span.m_modelIdx])) continue;
            } else {
                if (!span.m_actSet.active()) continue;
            }
        }
        for (size_t i = span.m_groupBegin; i < span.m_groupEnd; ++i) {
            dumpGroupDispatch<false>(bufp, m_groupVec[i].second, wideSlicep);
        }
    }
}

template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::parallelWorkerTask(void* datap) {
    ParallelWorkerData* const wdp = reinterpret_cast<ParallelWorkerData*>(datap);
    // Dump the shard
    if (wdp->m_full) {
        wdp->m_trace.dumpShard<true>(wdp->m_bufp, wdp->m_shard);
    } else {
        wdp->m_trace.dumpShard<false>(wdp->m_bufp, wdp->m_shard);
    }
    // Mark buffer as ready
    const VerilatedLockGuard lock{wdp->m_mutex};
    wdp->m_ready.store(true);
    if (wdp->m_waiting) wdp->m_cv.notify_one();
}

template <>
VL_ATTR_NOINLINE void VerilatedTrace<VL_SUB_T, VL_BUF_T>::ParallelWorkerData::wait() {
    // Spin for a while, waiting for the buffer to become ready
    for (int i = 0; i < VL_LOCK_SPINS; ++i) {
        if (VL_LIKELY(m_ready.load(std::memory_order_relaxed))) return;
        VL_CPU_RELAX();
    }
    // We have been spinning for a while, so yield the thread
    VerilatedLockGuard lock{m_mutex};
    m_waiting = true;
    m_cv.wait(m_mutex, [this] { return m_ready.load(std::memory_order_relaxed); });
    m_waiting = false;
}

template <>
void VerilatedTrace<VL_SUB_T, VL_BUF_T>::dump(uint64_t timeui) VL_MT_SAFE_EXCLUDES(m_mutex) {
    // Not really VL_MT_SAFE but more VL_MT_UNSAFE_ONE.
    // This does get the mutex, but if multiple threads are trying to dump
    // chances are the data being dumped will have other problems

    // Compute the values only read via the descriptors from the current state. That state is
    // only valid after the first evaluation.
    for (VerilatedModel* const modelp : m_modelps) {
        if (VL_UNLIKELY(!modelp->m_didInit)) {
            VL_FATAL_MT("", 0, "",
                        "Testbench C call to 'VerilatedTrace*::dump()' must not be called before "
                        "the first evaluation of each traced model");
        }
        modelp->evalRtmdcomb();
    }

    const VerilatedLockGuard lock{m_mutex};
    if (VL_UNCOVERABLE(m_didSomeDump && timeui <= m_timeLastDump)) {  // LCOV_EXCL_START
        VL_PRINTF_MT("%%Warning: previous dump at t=%" PRIu64 ", requesting t=%" PRIu64
                     ", dump call ignored\n",
                     m_timeLastDump, timeui);
        return;
    }  // LCOV_EXCL_STOP
    m_timeLastDump = timeui;
    m_didSomeDump = true;

    // $dumpoff and $dumpon take effect at the end of the time they were executed
    const bool suspend = m_dumpOn && !m_dumpOnReq;
    if (VL_UNLIKELY(!m_dumpOn && !m_dumpOnReq)) return;
    m_dumpOn = m_dumpOnReq;

    Verilated::quiesce();

    // Call hook for format-specific behaviour
    if (VL_UNLIKELY(m_fullDump)) {
        if (!preFullDump()) return;
    } else {
        if (!preChangeDump()) return;
    }

    // Update time point
    emitTimeChange(timeui);

    if (VL_UNLIKELY(suspend)) {
        Buffer* const bufp = getTraceBuffer();
        dumpX(bufp);
        commitTraceBuffer(bufp);
        // Resume with a full dump, as changes while suspended are not tracked
        m_fullDump = true;
        return;
    }

    // Dump the described models
    const bool full = m_fullDump;
    m_fullDump = false;
    if (VL_LIKELY(!full)) {
        for (size_t m = 0; m < m_modelps.size(); ++m) {
            const uint32_t maxFlags = m_modelMaxFlags[m];
            if (!maxFlags) continue;
            const CData* const flagsp = m_modelps[m]->rtmd()->m_activityFlagsp;
            const uint32_t limit = std::min<uint32_t>(maxFlags, 64U);
            uint64_t mask = 0;
            for (uint32_t f = 0; f < limit; ++f) {
                mask |= static_cast<uint64_t>(flagsp[f] != 0) << f;
            }
            m_modelActMasks[m] = mask;
        }
    }
    if (!parallel()) {
        Buffer* const bufp = getTraceBuffer();
        if (VL_UNLIKELY(full)) {
            dumpShard<true>(bufp, m_shards.front());
        } else {
            dumpShard<false>(bufp, m_shards.front());
        }
        commitTraceBuffer(bufp);
    } else {
        // Dump each shard on its own thread, the first on this one
        VlThreadPool* const threadPoolp = static_cast<VlThreadPool*>(m_contextp->threadPoolp());
        for (size_t i = 0; i < m_shards.size(); ++i) {
            ParallelWorkerData& wd = *m_workerData[i];
            // Always get the trace buffer on the main thread
            wd.m_bufp = getTraceBuffer();
            wd.m_full = full;
            wd.m_ready.store(false, std::memory_order_relaxed);
            wd.m_waiting = false;
            if (i) {
                threadPoolp->workerp(static_cast<int>(i - 1))->addTask(parallelWorkerTask, &wd);
            }
        }
        parallelWorkerTask(m_workerData.front().get());
        // Commit all trace buffers in order
        for (const std::unique_ptr<ParallelWorkerData>& itemp : m_workerData) {
            // Wait until ready
            itemp->wait();
            // Commit the buffer
            commitTraceBuffer(itemp->m_bufp);
        }
    }

    // The models clear their activity flags at their next evaluation
    for (VerilatedModel* const modelp : m_modelps) modelp->m_didDump = true;
}

#endif  // VL_CPPCHECK
