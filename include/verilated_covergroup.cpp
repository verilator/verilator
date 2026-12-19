// -*- mode: C++; c-file-style: "cc-mode" -*-
//=============================================================================
//
// Code available from: https://verilator.org
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2024-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//=============================================================================
///
/// \file
/// \brief Verilated functional-coverage collection runtime implementation
///
/// Linked when covergroups are present.  The coverage-database registration
/// is compiled only with "verilator --coverage".
///
//=============================================================================

#include "verilatedos.h"

#include "verilated_covergroup.h"

#include "verilated.h"

#include <map>
#include <set>
#include <tuple>

// This file is compiled whenever covergroups are used, with or without
// "verilator --coverage" (see V3Global::verilatedCppFiles).  Bin counts are
// owned by the covergroup instance nodes in the VerilatedContext's registry, so
// sampling, bin naming, and coverage queries such as get_inst_coverage() all
// work with no coverage database present.  VL_COVER_INSERT does not copy a
// count; it hands the database the address of a counter the registry owns and
// reads it at write time.  Only that publication step needs the database, so
// only the registerBins() bodies -- and this include -- are gated on
// VM_COVERAGE.
#if VM_COVERAGE
#include "verilated_cov.h"
#endif

struct VlCoverpoint::ValueData final {
    // CONSTANTS
    static constexpr uint32_t QUERY_WORK_LIMIT = 1U << 20;  // Maximum graph steps per query
    static constexpr uint32_t QUERY_DEPTH_LIMIT = 1024;  // Max width for recursive queries

    // TYPES
    // A value's words, held inline up to INLINE_WORDS so that common widths do not allocate
    class Value final {
        static constexpr uint32_t INLINE_WORDS = 2;  // Words stored without an allocation
        uint32_t m_size = 0;  // Number of words
        EData m_inline[INLINE_WORDS] = {0, 0};  // Words of a value up to INLINE_WORDS wide
        std::vector<EData> m_heap;  // Words of a wider value

    public:
        Value() = default;
        explicit Value(uint32_t words)  // Zero, of 'words' words
            : m_size{words} {
            if (m_size > INLINE_WORDS) m_heap.assign(m_size, 0);
        }
        Value(const EData* beginp, const EData* endp)
            : m_size{static_cast<uint32_t>(endp - beginp)} {
            if (m_size <= INLINE_WORDS) {
                std::copy(beginp, endp, m_inline);
            } else {
                m_heap.assign(beginp, endp);
            }
        }
        EData* data() { return m_size <= INLINE_WORDS ? m_inline : m_heap.data(); }
        const EData* data() const { return m_size <= INLINE_WORDS ? m_inline : m_heap.data(); }
        bool empty() const { return !m_size; }
        void clear() {
            m_size = 0;
            m_heap.clear();
        }
        EData& operator[](uint32_t i) { return data()[i]; }
        const EData& operator[](uint32_t i) const { return data()[i]; }
        EData& back() { return data()[m_size - 1]; }
        EData* begin() { return data(); }
        EData* end() { return data() + m_size; }
        const EData* begin() const { return data(); }
        const EData* end() const { return data() + m_size; }
        bool operator==(const Value& other) const {
            return std::equal(begin(), end(), other.begin(), other.end());
        }
    };
    struct Range final {
        Value m_lo;  // Inclusive lower bound and fixed-bit values for wildcard patterns
        Value m_hi;  // Inclusive upper bound in coverpoint value order
        Value m_mask;  // Significant wildcard bits; empty for an ordinary interval
    };
    struct Values final {
        std::vector<Range> m_ranges;  // Source intervals and patterns associated with this bin
        uint32_t m_intervals = 0;  // Length of the merged interval prefix of normalized m_ranges
        bool m_transition = false;  // State-value exclusions must not alter this transition bin
    };
    // Outcome of searching a range for a value outside every exclusion
    enum class Search : uint8_t { EMPTY, VALUE, WORK_LIMIT, DEPTH_LIMIT };
    class Query;
    // A sized array of bins, 'bins b[N] = {...}' (IEEE 1800-2023 19.5.1).  Its values are the
    // positions of one list, of its elements' values in declaration order.  Of T values, bin k
    // holds positions [k * B, (k + 1) * B), B = max(1, T / N), and its last bin all the rest.
    struct SizedElement final {
        Value m_lo;  // First value
        Value m_hi;  // Last value
        Value m_position;  // Position of m_lo, of positionWords() words
    };
    // An element without values or positions wider than 64 bits, with values in unsigned order
    // (see orderValue())
    struct SizedFast final {
        uint64_t m_lo;  // First value
        uint64_t m_hi;  // Last value
        uint64_t m_position;  // Position of m_lo
    };
    struct Sized final {
        VlCovBinKind m_kind = VlCovBinKind::KIND_NORMAL;  // Set of every bin
        uint32_t m_first = 0;  // Declared index of the first bin
        uint32_t m_count = 0;  // Bins holding values: min(N, T)
        Value m_perBin;  // B
        std::vector<SizedElement> m_elements;  // In declaration order
        std::vector<SizedFast> m_fast;  // The elements, if none is wider than 64 bits
        uint64_t m_fastPerBin = 0;  // B, with m_fast
        bool m_sorted = false;  // Elements disjoint and in value order
        bool m_unit = false;  // B is one, so positions, which are bins, are below 2^33
    };
    // The bins of a 'with' filter being built (IEEE 1800-2023 19.5.1.1)
    struct With final {
        VlCovBinGrouping m_grouping = VlCovBinGrouping::Single;  // How the bins hold values
        uint32_t m_limit = 0;  // Most bins, or runs of values kept
        size_t m_next = 0;  // Candidate runs withNext() gave, of m_sizedElements
        bool m_candidates = false;  // More than CANDIDATE_LIMIT candidates: no bins
        bool m_full = false;  // Too many values kept: no bins
        std::vector<Range> m_kept;  // Runs of values kept, in order
        Value m_values;  // Values of m_kept, a position, for Values grouping
    };
    // Candidates each bin's filter may evaluate, when the covergroup is constructed
    static constexpr int CANDIDATE_LIMIT_LOG2 = 32;
    static constexpr QData CANDIDATE_LIMIT = 1ULL << CANDIDATE_LIMIT_LOG2;

    // MEMBERS
    const uint32_t m_bits;  // Width of the coverpoint's effective integral type
    const uint32_t m_words;  // EData words required to store one value
    const bool m_isSigned;  // Use signed ordering when comparing values
    bool m_frozen = false;  // Construction-time value metadata has been finalized
    std::vector<Values> m_values;  // Values by declared bin, released once crosses are built
    std::vector<Range> m_exclusions;  // Normalized state ignore/illegal ranges and patterns
    uint32_t m_regularExclusions = 0;  // Length of the merged interval prefix in m_exclusions
    std::vector<uint32_t> m_reported;  // Declared bins that have values, in declaration order
    std::vector<Sized> m_sized;  // Sized arrays, in sizedFinish() order
    std::vector<SizedElement> m_sizedElements;  // sizedRange() elements of the next array
    With m_with;  // The bins of a 'with' filter being built

    ValueData(uint32_t bits, bool isSigned, uint32_t bins)
        : m_bits{bits}
        , m_words{VL_WORDS_I(bits)}
        , m_isSigned{isSigned}
        , m_values{bins} {
        assert(m_bits);
    }
    static WXDataInP<> view(const Value& value) { return WXDataInP<>::external(value.data()); }
    static WXDataOutP<> out(Value& value) { return WXDataOutP<>::external(value.data()); }
    Value read(WXDataInP<> valuep) const {
        Value result(valuep.datap(), valuep.datap() + m_words);
        return result;
    }
    Value read(WXDataInP<2> valuep) const {
        Value result(m_words);
        for (uint32_t i = 0; i < m_words; ++i) result[i] = valuep[i];
        return result;
    }
    // Operands have already been cleaned to m_bits.
    bool less(WXDataInP<> lhs, WXDataInP<> rhs) const {
        if (m_isSigned) {
            const EData leftSign = VL_SIGN_E(m_bits, lhs[m_words - 1]);
            const EData rightSign = VL_SIGN_E(m_bits, rhs[m_words - 1]);
            if (leftSign != rightSign) return leftSign;
        }
        for (uint32_t i = m_words; i > 0; --i) {
            const EData left = lhs[i - 1];
            const EData right = rhs[i - 1];
            if (left != right) return left < right;
        }
        return false;
    }
    bool less(const Value& lhs, const Value& rhs) const { return less(view(lhs), view(rhs)); }
    bool less(WXDataInP<> lhs, const Value& rhs) const { return less(lhs, view(rhs)); }
    bool less(const Value& lhs, WXDataInP<> rhs) const { return less(view(lhs), rhs); }
    void increment(Value& value) const {
        for (EData& word : value) {
            if (++word) break;
        }
        value.back() &= VL_MASK_E(m_bits);
    }
    // Add in m_bits-wide modular arithmetic, which orders correctly within a run of bins
    void add(Value& value, const Value& addend) const {
        VL_ADD_W(static_cast<int>(m_words), out(value), view(value), view(addend));
        value.back() &= VL_MASK_E(m_bits);
    }
    // Positions in the value list of a sized array are unsigned numbers, wide enough for any
    // position, and for sizedFinish()'s count
    uint32_t positionWords() const { return VL_WORDS_I(m_bits + 33); }
    Value toPosition(QData number) const {
        Value result{positionWords()};
        VL_SET_WQ(out(result), number);
        return result;
    }
    // The position of hi after lo, which precedes it
    Value distance(WXDataInP<> lo, WXDataInP<> hi) const {
        Value result{positionWords()};
        VL_SUB_W(static_cast<int>(m_words), out(result), hi, lo);
        result[m_words - 1] &= VL_MASK_E(m_bits);
        return result;
    }
    int compare(const Value& lhs, const Value& rhs) const {
        return _vl_cmp_w(static_cast<int>(positionWords()), view(lhs), view(rhs));
    }
    void increase(Value& position, const Value& addend) const {
        VL_ADD_W(static_cast<int>(positionWords()), out(position), view(position), view(addend));
    }
    void decrease(Value& position, const Value& subtrahend) const {
        VL_SUB_W(static_cast<int>(positionWords()), out(position), view(position),
                 view(subtrahend));
    }
    void quotient(const Value& dividend, const Value& divisor, Value& result) const {
        VL_DIV_WWW(static_cast<int>(positionWords() * VL_EDATASIZE), out(result), view(dividend),
                   view(divisor));
    }
    // Whether a position is below 2^64, so that number() is its value
    bool narrow(const Value& position) const {
        return VL_MOSTSETBITP1_W(static_cast<int>(positionWords()), view(position)) <= VL_QUADSIZE;
    }
    // A narrow() position, or a value of at most 64 bits, whose second inline word is then zero
    static uint64_t number(const Value& position) { return VL_SET_QW(view(position)); }
    // A value of at most 64 bits in unsigned order: the sign bit of a signed value flipped
    uint64_t orderValue(uint64_t value) const {
        return m_isSigned ? value ^ VL_BIT_Q(m_bits - 1) : value;
    }
    // Add the number of values lo..hi, lo not after hi, to the position 'total'
    void countValues(const Value& lo, const Value& hi, Value& total) const {
        increase(total, distance(view(lo), view(hi)));
        increase(total, toPosition(1));
    }
    // The decimal value of a bin of a 'with' filter's array of a bin per value, which names it
    std::string valueName(uint32_t bin) const {
        // Arrays hold consecutive bins, so the last array starting at or before the bin holds it
        const Sized& sized = *std::prev(std::upper_bound(
            m_sized.begin(), m_sized.end(), bin,
            [](uint32_t index, const Sized& array) { return index < array.m_first; }));
        const uint32_t offset = bin - sized.m_first;
        // Its elements are runs of its bins' values, each at the position of its first's bin
        const SizedElement& element
            = *std::prev(std::upper_bound(sized.m_elements.begin(), sized.m_elements.end(), offset,
                                          [](uint32_t index, const SizedElement& run) {
                                              return index < number(run.m_position);
                                          }));
        Value value = element.m_lo;
        add(value, toPosition(offset - number(element.m_position)));
        if (m_bits <= VL_QUADSIZE) {
            const uint64_t word = number(value);
            return m_isSigned
                       ? std::to_string(static_cast<int64_t>(VL_EXTENDS_QQ(64, m_bits, word)))
                       : std::to_string(word);
        }
        return VL_SFORMATF_N_NX("%0d", 1,
                                m_isSigned ? VL_VFORMATATTR_SIGNED : VL_VFORMATATTR_UNSIGNED,
                                static_cast<int>(m_bits), value.data());
    }
    bool contains(const Range& range, WXDataInP<> value) const {
        if (less(value, range.m_lo) || less(range.m_hi, value)) return false;
        if (!range.m_mask.empty()) {
            EData mismatch = 0;
            for (uint32_t i = 0; i < m_words; ++i) {
                mismatch |= (value[i] & range.m_mask[i]) ^ (range.m_lo[i] & range.m_mask[i]);
            }
            return mismatch == 0;
        }
        return true;
    }
    const Range* interval(const std::vector<Range>& ranges, uint32_t count,
                          WXDataInP<> value) const {
        auto it = std::upper_bound(ranges.begin(), ranges.begin() + count, value,
                                   [&](WXDataInP<> candidate, const Range& range) {
                                       return less(candidate, range.m_lo);
                                   });
        if (it == ranges.begin()) return nullptr;
        --it;
        return contains(*it, value) ? &*it : nullptr;
    }
    uint32_t normalize(std::vector<Range>& ranges) const {
        // Most bins have one ordered range, which needs no sorting or merging.
        if (ranges.size() == 1 && !less(ranges[0].m_hi, ranges[0].m_lo)) {
            return ranges[0].m_mask.empty() ? 1 : 0;
        }
        const auto middle = std::stable_partition(
            ranges.begin(), ranges.end(), [](const Range& range) { return range.m_mask.empty(); });
        std::sort(ranges.begin(), middle,
                  [&](const Range& lhs, const Range& rhs) { return less(lhs.m_lo, rhs.m_lo); });
        std::vector<Range> merged;
        for (auto it = ranges.begin(); it != middle; ++it) {
            if (less(it->m_hi, it->m_lo)) continue;
            if (!merged.empty()) {
                Value adjacent = merged.back().m_hi;
                increment(adjacent);
                if (!less(merged.back().m_hi, it->m_lo) || adjacent == it->m_lo) {
                    if (less(merged.back().m_hi, it->m_hi)) merged.back().m_hi = it->m_hi;
                    continue;
                }
            }
            merged.push_back(std::move(*it));
        }
        const uint32_t count = static_cast<uint32_t>(merged.size());
        merged.insert(merged.end(), std::make_move_iterator(middle),
                      std::make_move_iterator(ranges.end()));
        ranges = std::move(merged);
        return count;
    }
    bool excluded(WXDataInP<> value) const {
        return interval(m_exclusions, m_regularExclusions, value)
               || std::any_of(m_exclusions.begin() + m_regularExclusions, m_exclusions.end(),
                              [&](const Range& range) { return contains(range, value); });
    }
    // Value bits, unlike wildcard mask bits, flip the sign bit for signed ordering.
    bool orderBit(const Value& value, uint32_t bit) const {
        return (VL_BITISSET_W(value, bit) != 0) ^ (m_isSigned && bit == m_bits - 1);
    }
    void setOrderBit(Value& value, uint32_t bit, bool ordered) const {
        VL_ASSIGNBIT_II(bit, value[VL_BITWORD_E(bit)],
                        ordered ^ (m_isSigned && bit == m_bits - 1));
    }
    bool patternAtLeast(const Range& range, const Value& lower, Value& result) const {
        if (range.m_mask.empty()) {
            result = lower;
            return true;
        }
        result = range.m_lo;
        int32_t carry = -1;
        bool greater = false;
        for (uint32_t pos = m_bits; pos > 0;) {
            const uint32_t bit = --pos;
            const bool fixed = VL_BITISSET_W(range.m_mask, bit);
            const bool low = orderBit(lower, bit);
            const bool chosen = fixed ? orderBit(range.m_lo, bit) : greater ? false : low;
            if (!greater && fixed && !chosen && low) {
                if (carry < 0) return false;
                setOrderBit(result, static_cast<uint32_t>(carry), true);
                for (uint32_t tail = 0; tail < static_cast<uint32_t>(carry); ++tail) {
                    const uint32_t w = VL_BITWORD_E(tail);
                    VL_ASSIGNBIT_II(tail, result[w],
                                    VL_BITISSET_E(range.m_lo[w] & range.m_mask[w], tail) != 0);
                }
                return true;
            }
            if (!greater && !fixed && !chosen) carry = static_cast<int32_t>(bit);
            if (chosen != low) greater |= chosen && !low;
            setOrderBit(result, bit, chosen);
        }
        return true;
    }
    bool clip(Range& range, const Value& lo, const Value& hi) const {
        const Value lower = less(lo, range.m_lo) ? range.m_lo : lo;
        const Value upper = less(range.m_hi, hi) ? range.m_hi : hi;
        Value first;
        if (less(upper, lower) || !patternAtLeast(range, lower, first) || less(upper, first)) {
            return false;
        }
        range.m_lo = std::move(first);
        range.m_hi = upper;
        return true;
    }
    bool pattern(WXDataInP<> valuep, WXDataInP<> maskp, WXDataInP<> lop, WXDataInP<> hip,
                 Range& result) const {
        result = {read(valuep), read(valuep), read(maskp)};
        for (uint32_t i = 0; i < m_words; ++i) {
            result.m_lo[i] &= result.m_mask[i];
            result.m_hi[i] |= ~result.m_mask[i];
        }
        result.m_hi.back() &= VL_MASK_E(m_bits);
        if (m_isSigned && !VL_SIGN_E(m_bits, result.m_mask.back())) {
            VL_ASSIGNBIT_IO(m_bits - 1, result.m_lo.back());
            VL_ASSIGNBIT_II(m_bits - 1, result.m_hi.back(), 0);
        }
        bool fixed = false;
        bool contiguous = true;
        for (uint32_t bit = 0; bit < m_bits; ++bit) {
            if (VL_BITISSET_W(result.m_mask, bit)) {
                fixed = true;
            } else if (fixed) {
                contiguous = false;
            }
        }
        if (contiguous) result.m_mask.clear();
        return clip(result, read(lop), read(hip));
    }
    Value lastValue(const Range& range) const {
        Range reversed = range;
        Value lower = range.m_hi;
        for (uint32_t word = 0; word < m_words; ++word) {
            reversed.m_lo[word] = ~reversed.m_lo[word];
            lower[word] = ~lower[word];
        }
        reversed.m_lo.back() &= VL_MASK_E(m_bits);
        lower.back() &= VL_MASK_E(m_bits);
        Value result;
        const bool found VL_ATTR_UNUSED = patternAtLeast(reversed, lower, result);
        assert(found);
        for (EData& word : result) word = ~word;
        result.back() &= VL_MASK_E(m_bits);
        return result;
    }
    Search hasValue(uint32_t bin, const Range& range) const;
    Search intersects(uint32_t bin, const Range& filter) const;
    // A bin's values are given in value order by streams: one of its ordered intervals, and one
    // per pattern after them, which may hold values of the intervals or other patterns.  Merged
    // in a heap, the streams give each value once, without searching the bin's other ranges.
    struct Stream final {
        Value m_value;  // Next value
        uint32_t m_range = 0;  // Range of m_value; the intervals' stream moves through them
    };
    using Streams = std::vector<Stream>;  // A heap, of the stream with the least value first
    // Start the streams of a bin at its first value, at front(), not excluded unless of a
    // transition bin; false if none
    bool firstValue(uint32_t bin, Streams& streams) const;
    // Advance to the bin's next value, as firstValue(); false after its last
    bool nextValue(uint32_t bin, Streams& streams) const;
    // Order the heap of streams
    auto streamOrder() const {
        return [this](const Stream& lhs, const Stream& rhs) {
            return less(rhs.m_value, lhs.m_value);
        };
    }
    // Advance a stream past 'last'; false once it has no value left
    bool streamPast(uint32_t bin, Stream& stream, const Value& last) const;
    // Advance each stream whose next value is not after 'last' past it
    void streamsPast(uint32_t bin, Streams& streams, const Value& last) const;
    // Advance the streams to their first value not excluded, unless of a transition bin; false
    // if none
    bool settle(uint32_t bin, Streams& streams) const;
    // At least the number of values of a bin before exclusions, saturated to 'cap'
    uint64_t binValueCount(uint32_t bin, uint64_t cap) const;
};

// One bounded search.  Shared ordered decisions avoid expanding the complement of wildcard
// exclusions; the graph is discarded with the query, so instances retain none of it.
class VlCoverpoint::ValueData::Query final {
    struct Decision final {
        uint32_t m_position;  // One-based value-bit position; zero denotes a terminal
        uint32_t m_low;  // Child node ID for a zero-valued ordering bit
        uint32_t m_high;  // Child node ID for a one-valued ordering bit
        uint32_t m_inverse;  // Complement node ID, or UINT32_MAX if not cached
    };

    const ValueData& m_data;  // Value width and ordering of the queried coverpoint
    std::vector<Decision> m_decisions{{0, 0, 0, 1}, {0, 1, 1, 0}};  // Nodes; 0=false, 1=true
    // (Position, low, high) -> canonical node ID
    std::map<std::tuple<uint32_t, uint32_t, uint32_t>, uint32_t> m_unique;
    std::map<std::pair<uint32_t, uint32_t>, uint32_t> m_combined;  // Cached intersection roots
    uint32_t m_work = 0;  // Graph steps consumed by this query
    bool m_limited = false;  // The work limit was exceeded, so the result is unknown

    bool step() {
        if (m_limited) return false;
        if (++m_work <= QUERY_WORK_LIMIT) return true;
        m_limited = true;
        return false;
    }
    uint32_t decision(uint32_t position, uint32_t low, uint32_t high) {
        if (m_limited) return 0;
        if (low == high) return low;
        const auto key = std::make_tuple(position, low, high);
        const auto it = m_unique.find(key);
        if (it != m_unique.end()) return it->second;
        const uint32_t result = static_cast<uint32_t>(m_decisions.size());
        m_decisions.push_back({position, low, high, UINT32_MAX});
        m_unique.emplace(key, result);
        return result;
    }
    uint32_t rangeDecision(const Range& range, uint32_t position, uint32_t bounds,
                           std::vector<std::array<uint32_t, 4>>& cache) {
        if (!step()) return 0;
        uint32_t& cached = cache[position][bounds];
        if (cached != UINT32_MAX) return cached;
        const uint32_t bit = position - 1;
        const uint32_t lower = m_data.orderBit(range.m_lo, bit);
        const uint32_t upper = m_data.orderBit(range.m_hi, bit);
        uint32_t children[2] = {0, 0};
        for (uint32_t value = 0; value < 2; ++value) {
            if ((!range.m_mask.empty() && VL_BITISSET_W(range.m_mask, bit) && value != lower)
                || ((bounds & 1U) && value < lower) || ((bounds & 2U) && value > upper)) {
                continue;
            }
            const uint32_t next = ((bounds & 1U) && value == lower ? 1U : 0U)
                                  | ((bounds & 2U) && value == upper ? 2U : 0U);
            children[value] = rangeDecision(range, position - 1, next, cache);
        }
        cached = decision(position, children[0], children[1]);
        return cached;
    }

public:
    explicit Query(const ValueData& data)
        : m_data{data} {}
    bool limited() const { return m_limited; }
    uint32_t intersect(uint32_t lhs, uint32_t rhs) {
        if (!step()) return 0;
        if (lhs == rhs) return lhs;
        if (!lhs || !rhs) return 0;
        if (lhs == 1) return rhs;
        if (rhs == 1) return lhs;
        if (rhs < lhs) std::swap(lhs, rhs);
        const auto key = std::make_pair(lhs, rhs);
        const auto it = m_combined.find(key);
        if (it != m_combined.end()) return it->second;
        // Recursive calls can grow decisions, so do not retain references into it.
        const Decision left = m_decisions[lhs];
        const Decision right = m_decisions[rhs];
        const uint32_t position = std::max(left.m_position, right.m_position);
        const uint32_t low = intersect(left.m_position == position ? left.m_low : lhs,
                                       right.m_position == position ? right.m_low : rhs);
        const uint32_t high = intersect(left.m_position == position ? left.m_high : lhs,
                                        right.m_position == position ? right.m_high : rhs);
        const uint32_t result = decision(position, low, high);
        m_combined.emplace(key, result);
        return result;
    }
    uint32_t negate(uint32_t root) {
        if (!step()) return 0;
        if (m_decisions[root].m_inverse != UINT32_MAX) return m_decisions[root].m_inverse;
        const Decision node = m_decisions[root];
        const uint32_t low = negate(node.m_low);
        const uint32_t high = negate(node.m_high);
        const uint32_t result = decision(node.m_position, low, high);
        m_decisions[root].m_inverse = result;
        m_decisions[result].m_inverse = root;
        return result;
    }
    uint32_t rangeRoot(const Range& range) {
        if (m_data.less(range.m_hi, range.m_lo)) return 0;
        std::vector<std::array<uint32_t, 4>> cache(m_data.m_bits + 1);
        for (auto& entry : cache) entry.fill(UINT32_MAX);
        cache[0].fill(1);
        return rangeDecision(range, m_data.m_bits, 3, cache);
    }
};

VlCoverpoint::ValueData::Search VlCoverpoint::ValueData::hasValue(uint32_t bin,
                                                                  const Range& range) const {
    if (m_values[bin].m_transition || m_exclusions.empty() || !excluded(view(range.m_lo))) {
        return Search::VALUE;
    }
    const Value last = lastValue(range);
    if (!excluded(view(last))) return Search::VALUE;
    if (last == range.m_lo) return Search::EMPTY;
    // Try cheap witnesses first; only difficult queries need a bounded symbolic search.
    if (m_bits > QUERY_DEPTH_LIMIT) return Search::DEPTH_LIMIT;
    Query query{*this};
    uint32_t root = query.rangeRoot(range);
    for (const Range& exclusion : m_exclusions) {
        root = query.intersect(root, query.negate(query.rangeRoot(exclusion)));
        if (!root) break;
    }
    if (query.limited()) return Search::WORK_LIMIT;
    return root ? Search::VALUE : Search::EMPTY;
}

VlCoverpoint::ValueData::Search VlCoverpoint::ValueData::intersects(uint32_t bin,
                                                                    const Range& filter) const {
    Search result = Search::EMPTY;
    for (const Range& source : m_values[bin].m_ranges) {
        Range range = source;
        if (!clip(range, filter.m_lo, filter.m_hi)) continue;
        const Search search = hasValue(bin, range);
        if (search == Search::VALUE) return search;
        if (search != Search::EMPTY) result = search;
    }
    return result;
}

bool VlCoverpoint::ValueData::streamPast(uint32_t bin, Stream& stream, const Value& last) const {
    const Values& values = m_values[bin];
    while (true) {
        const Range& range = values.m_ranges[stream.m_range];
        if (less(last, range.m_hi)) {
            Value next = last;  // Before the range's last value, so in order
            increment(next);
            if (less(next, range.m_lo)) next = range.m_lo;
            // 'next' is not after the range's last value, which is not after its pattern's last,
            // so the pattern has a value at or after it
            const bool found VL_ATTR_UNUSED = patternAtLeast(range, next, stream.m_value);
            assert(found);
            // A pattern clipped to a range may have no value left in it
            return !less(range.m_hi, stream.m_value);
        }
        if (++stream.m_range >= values.m_intervals) return false;  // Of a pattern, or the last
    }
}

void VlCoverpoint::ValueData::streamsPast(uint32_t bin, Streams& streams,
                                          const Value& last) const {
    while (!streams.empty() && !less(last, streams.front().m_value)) {
        std::pop_heap(streams.begin(), streams.end(), streamOrder());
        if (streamPast(bin, streams.back(), last)) {
            std::push_heap(streams.begin(), streams.end(), streamOrder());
        } else {
            streams.pop_back();
        }
    }
}

bool VlCoverpoint::ValueData::settle(uint32_t bin, Streams& streams) const {
    const bool excludes = !m_values[bin].m_transition && !m_exclusions.empty();
    while (!streams.empty()) {
        const Value& value = streams.front().m_value;
        if (!excludes || !excluded(view(value))) return true;
        // Skip an interval of excluded values at once, else one value
        const Range* const intervalp = interval(m_exclusions, m_regularExclusions, view(value));
        const Value last = intervalp ? intervalp->m_hi : value;  // A copy, as the streams advance
        streamsPast(bin, streams, last);
    }
    return false;
}

bool VlCoverpoint::ValueData::firstValue(uint32_t bin, Streams& streams) const {
    const Values& values = m_values[bin];
    streams.clear();
    if (values.m_intervals) streams.push_back({values.m_ranges.front().m_lo, 0});
    for (uint32_t range = values.m_intervals; range < values.m_ranges.size(); ++range) {
        streams.push_back({values.m_ranges[range].m_lo, range});
    }
    std::make_heap(streams.begin(), streams.end(), streamOrder());
    return settle(bin, streams);
}

bool VlCoverpoint::ValueData::nextValue(uint32_t bin, Streams& streams) const {
    const Value last = streams.front().m_value;  // A copy, as the streams advance
    streamsPast(bin, streams, last);  // Each stream giving the value
    return settle(bin, streams);
}

uint64_t VlCoverpoint::ValueData::binValueCount(uint32_t bin, uint64_t cap) const {
    uint64_t total = 0;
    for (const Range& range : m_values[bin].m_ranges) {
        Value span{positionWords()};
        countValues(range.m_lo, range.m_hi, span);
        uint64_t count = narrow(span) ? std::min(number(span), cap) : cap;
        // A pattern has a value per setting of its wildcard bits
        const uint32_t wildcards
            = range.m_mask.empty()
                  ? m_bits
                  : m_bits - VL_COUNTONES_W(static_cast<int>(m_words), view(range.m_mask));
        if (wildcards < VL_QUADSIZE) count = std::min(count, uint64_t{1} << wildcards);
        total = std::min(total + count, cap);
    }
    return total;
}

VlCoverpoint::VlCoverpoint() = default;
VlCoverpoint::~VlCoverpoint() = default;

void VlCoverpoint::valueType(uint32_t bits, bool isSigned) {
    assert(!m_valuesp);
    m_valuesp.reset(new ValueData{bits, isSigned, m_total});
}

void VlCoverpoint::valueRanges(std::initializer_list<EData> entries) {
    ValueData& data = *m_valuesp;
    assert(!data.m_frozen);
    const uint32_t words = data.m_words;
    assert(entries.size() % (1 + 2 * words) == 0);
    for (const EData* entryp = entries.begin(); entryp != entries.end(); entryp += 1 + 2 * words) {
        data.m_values[entryp[0]].m_ranges.push_back(
            {data.read(WXDataInP<>::external(entryp + 1)),
             data.read(WXDataInP<>::external(entryp + 1 + words)),
             {}});
    }
}

void VlCoverpoint::valueRuns(std::initializer_list<EData> entries) {
    // The compiler describes each run of bins with one entry, rather than one per bin, so the
    // constructor's code does not grow with the number of bins.  An entry holds the first bin
    // and the bin count, then the low, span, and high values, each of 'words' words.
    static constexpr uint32_t HEADER_WORDS = 2;  // First bin and bin count, before the values
    static constexpr uint32_t VALUES = 3;  // Low, span, and high values
    ValueData& data = *m_valuesp;
    assert(!data.m_frozen);
    const uint32_t wordsp = data.m_words;
    const uint32_t entryWords = HEADER_WORDS + VALUES * wordsp;
    const EData* const endp = entries.end();
    for (const EData* entryp = entries.begin(); entryp != endp; entryp += entryWords) {
        assert(static_cast<size_t>(endp - entryp) >= entryWords);  // Only whole entries
        const uint32_t first = entryp[0];
        const uint32_t count = entryp[1];
        const EData* const valuesp = entryp + HEADER_WORDS;
        ValueData::Value lo = data.read(WXDataInP<>::external(valuesp));
        const ValueData::Value span = data.read(WXDataInP<>::external(valuesp + wordsp));
        const ValueData::Value hi = data.read(WXDataInP<>::external(valuesp + 2 * wordsp));
        // Expand the run into the value range of each of its bins, as valueRanges() gives them:
        // until valueRelease(), valueFinalize() finds the bins exclusions leave without values,
        // and runtime cross selections intersect their filters, from these ranges.  Each bin
        // starts after the previous bin's last value and holds span + 1 values, except the last
        // bin, which extends to the run's high value.
        for (uint32_t k = 0; k < count; ++k) {
            ValueData::Value last = hi;
            if (k + 1 < count) {
                last = lo;
                data.add(last, span);
            }
            data.m_values[first + k].m_ranges.push_back({lo, last, {}});
            lo = last;
            data.increment(lo);
        }
    }
}

void VlCoverpoint::valuePatterns(std::initializer_list<EData> entries) {
    ValueData& data = *m_valuesp;
    assert(!data.m_frozen);
    const uint32_t words = data.m_words;
    assert(entries.size() % (1 + 4 * words) == 0);
    for (const EData* entryp = entries.begin(); entryp != entries.end(); entryp += 1 + 4 * words) {
        ValueData::Range range;
        if (data.pattern(WXDataInP<>::external(entryp + 1),
                         WXDataInP<>::external(entryp + 1 + words),
                         WXDataInP<>::external(entryp + 1 + 2 * words),
                         WXDataInP<>::external(entryp + 1 + 3 * words), range)) {
            data.m_values[entryp[0]].m_ranges.push_back(std::move(range));
        }
    }
}

void VlCoverpoint::valueTransitions(std::initializer_list<uint32_t> bins) {
    for (const uint32_t bin : bins) m_valuesp->m_values[bin].m_transition = true;
}

bool VlCoverpoint::liveBin(uint32_t bin) const {
    const ValueData& data = *m_valuesp;
    ValueData::Search limit = ValueData::Search::EMPTY;
    for (const ValueData::Range& range : data.m_values[bin].m_ranges) {
        const ValueData::Search search = data.hasValue(bin, range);
        if (search == ValueData::Search::VALUE) return true;
        if (search != ValueData::Search::EMPTY) limit = search;
    }
    if (limit == ValueData::Search::EMPTY) return false;
    // Keep a bin whose exclusions cannot be analyzed, rather than stop the simulation.
    const VlCovNamer& namer = namerFor(bin);
    VL_WARN_MT(
        namer.file(), namer.line(), "",
        limit == ValueData::Search::WORK_LIMIT
            ? "Coverage bin exclusions exceed the decision-graph work limit; bin retained"
            : "Coverage bin exclusions exceed the decision-graph depth limit; bin retained");
    return true;
}

void VlCoverpoint::valueFinalize() {
    ValueData& data = *m_valuesp;
    assert(!data.m_frozen);
    for (const VlCovNamer& namer : m_namers) {
        const bool exclusion = namer.set() == VlCovBinKind::KIND_IGNORE
                               || namer.set() == VlCovBinKind::KIND_ILLEGAL;
        for (uint32_t bin = namer.base(); bin < namer.base() + namer.count(); ++bin) {
            ValueData::Values& values = data.m_values[bin];
            values.m_intervals = data.normalize(values.m_ranges);
            if (exclusion && !values.m_transition) {
                data.m_exclusions.insert(data.m_exclusions.end(), values.m_ranges.begin(),
                                         values.m_ranges.end());
            }
        }
    }
    data.m_regularExclusions = data.normalize(data.m_exclusions);
    m_crossToBin.clear();
    std::fill(m_crossIdx.begin(), m_crossIdx.end(), -1);
    m_normal = 0;
    // Normal bins without values leave the report and the coverage denominator.
    for (const VlCovNamer& namer : m_namers) {
        const bool normal = namer.set() == VlCovBinKind::KIND_NORMAL;
        for (uint32_t bin = namer.base(); bin < namer.base() + namer.count(); ++bin) {
            if (normal && !liveBin(bin)) continue;
            data.m_reported.push_back(bin);
            if (!normal) continue;
            m_crossIdx[bin] = static_cast<int>(m_normal++);
            m_crossToBin.push_back(bin);
        }
    }
    data.m_frozen = true;
}

void VlCoverpoint::valueRelease() {
    ValueData& data = *m_valuesp;
    assert(data.m_frozen);
    std::vector<ValueData::Values>{}.swap(data.m_values);
}

bool VlCoverpoint::valueExcluded(QData value) const {
    VlWide<VL_WQ_WORDS_E> words;
    VL_SET_WQ(words.aval_mut(), value);
    return valueExcludedW(words.aval());
}

bool VlCoverpoint::valueExcludedW(WXDataInP<> valuep) const { return m_valuesp->excluded(valuep); }
bool VlCoverpoint::valueExcludedW(WXDataInP<2> valuep) const {
    const ValueData& data = *m_valuesp;
    const ValueData::Value value = data.read(valuep);
    return data.excluded(ValueData::view(value));
}

void VlCoverpoint::sizedRange(QData lo, QData hi) {
    VlWide<VL_WQ_WORDS_E> low;
    VlWide<VL_WQ_WORDS_E> high;
    VL_SET_WQ(low.aval_mut(), lo);
    VL_SET_WQ(high.aval_mut(), hi);
    sizedRangeW(low.aval(), high.aval());
}

void VlCoverpoint::sizedRangeW(WXDataInP<> lop, WXDataInP<> hip) {
    ValueData& data = *m_valuesp;
    assert(!data.less(hip, lop));  // Elements without a coverpoint value are omitted
    data.m_sizedElements.push_back({data.read(lop), data.read(hip), {}});
}
void VlCoverpoint::sizedRangeW(WXDataInP<2> lop, WXDataInP<2> hip) {
    ValueData& data = *m_valuesp;
    const ValueData::Value lo = data.read(lop);
    const ValueData::Value hi = data.read(hip);
    sizedRangeW(ValueData::view(lo), ValueData::view(hi));
}

// Warn that the bins 'name' are ignored, because of 'reason'.  From an mtask, VL_WARN_MT reports
// after returning, so the text is kept for the program, once for all instances.
static void _vl_cov_warn_ignored(const char* file, int line, const std::string& reason,
                                 const char* name) VL_MT_SAFE {
    static VerilatedMutex s_mutex;
    static std::set<std::string> s_texts;  // Texts of the warnings
    const char* textp;
    {
        const VerilatedLockGuard lock{s_mutex};
        textp = s_texts.insert(reason + "; bin '" + name + "' ignored").first->c_str();
    }
    VL_WARN_MT(file, line, "", textp);
}

void VlCoverpoint::sizedFinish(VlCovBinKind kind, QData count, bool positive, uint32_t limit,
                               const char* name, const char* file, int line, int col) {
    ValueData& data = *m_valuesp;
    assert(!data.m_frozen);
    data.m_sized.emplace_back();
    ValueData::Sized& sized = data.m_sized.back();
    sized.m_kind = kind;
    sized.m_first = m_total;
    sized.m_elements.swap(data.m_sizedElements);
    if (VL_UNLIKELY(!positive)) {
        // An error, after which (+verilator+error+limit) the array has no bins
        sized.m_elements.clear();
        VL_PRINTF_MT("%%Error: %s:%d: Coverage bin array '%s' size must be a positive integer"
                     " (IEEE 1800-2023 19.5.1)\n",
                     file, line, name);
        VL_STOP_MT(file, line, "");
        return;
    }
    // The position of each element's first value, and the number of values
    const ValueData::Value one = data.toPosition(1);
    ValueData::Value total{data.positionWords()};
    for (ValueData::SizedElement& element : sized.m_elements) {
        element.m_position = total;
        data.increase(total,
                      data.distance(ValueData::view(element.m_lo), ValueData::view(element.m_hi)));
        data.increase(total, one);
    }
    const ValueData::Value declared = data.toPosition(count);
    const bool fewer = data.compare(total, declared) < 0;  // Values for fewer bins than declared
    const ValueData::Value& bins = fewer ? total : declared;
    if (data.compare(bins, data.toPosition(std::min(limit, UINT32_MAX - m_total))) > 0) {
        sized.m_elements.clear();
        _vl_cov_warn_ignored(file, line,
                             "Coverage bin array needs more bins than --coverage-max-bins", name);
        return;
    }
    sized.m_count = bins[0];
    if (!sized.m_count) return;
    sized.m_perBin = one;
    if (!fewer) data.quotient(total, declared, sized.m_perBin);
    sized.m_unit = data.compare(sized.m_perBin, one) == 0;
    // Disjoint elements in value order hold a value in one at most, which a binary search finds
    sized.m_sorted = true;
    for (size_t i = 1; sized.m_sorted && i < sized.m_elements.size(); ++i) {
        sized.m_sorted = data.less(sized.m_elements[i - 1].m_hi, sized.m_elements[i].m_lo);
    }
    assert(m_nextBase == m_total);
    m_total += sized.m_count;
    m_counts.resize(m_total, 0);
    m_crossIdx.resize(m_total, -1);
    data.m_values.resize(m_total);
    addNamer(kind, sized.m_count, VlCovBinNaming::Array, name, file, line, col);
    // Give each bin the values of its positions, for exclusions and cross selections
    size_t element = 0;
    ValueData::Value first{data.positionWords()};  // First position of bin k
    for (uint32_t k = 0; k < sized.m_count; ++k) {
        ValueData::Value last = total;  // Last position of bin k
        if (k + 1 < sized.m_count) {
            last = first;
            data.increase(last, sized.m_perBin);
        }
        data.decrease(last, one);
        while (data.compare(first, last) <= 0) {
            ValueData::Value end = element + 1 < sized.m_elements.size()
                                       ? sized.m_elements[element + 1].m_position
                                       : total;
            data.decrease(end, one);  // Last position of the element
            if (data.compare(end, first) < 0) {
                ++element;
                continue;
            }
            const ValueData::SizedElement& source = sized.m_elements[element];
            const ValueData::Value& upper = data.compare(last, end) < 0 ? last : end;
            ValueData::Value from = first;  // Positions from the element's first value
            ValueData::Value to = upper;
            data.decrease(from, source.m_position);
            data.decrease(to, source.m_position);
            ValueData::Value lo = source.m_lo;
            ValueData::Value hi = source.m_lo;
            data.add(lo, from);
            data.add(hi, to);
            data.m_values[sized.m_first + k].m_ranges.push_back({lo, hi, {}});
            first = upper;
            data.increase(first, one);
        }
    }
    if (data.m_bits <= 64 && data.narrow(total)) {
        for (const ValueData::SizedElement& source : sized.m_elements) {
            sized.m_fast.push_back({data.orderValue(ValueData::number(source.m_lo)),
                                    data.orderValue(ValueData::number(source.m_hi)),
                                    ValueData::number(source.m_position)});
        }
        sized.m_fastPerBin = ValueData::number(sized.m_perBin);
    }
}

uint32_t VlCoverpoint::sizedFirst(uint32_t sized) const {
    return m_valuesp->m_sized[sized].m_first;
}

uint32_t VlCoverpoint::sizedEnd(uint32_t sized) const {
    const ValueData::Sized& data = m_valuesp->m_sized[sized];
    return data.m_first + data.m_count;
}

void VlCoverpoint::withBegin(VlCovBinGrouping grouping, uint32_t limit) {
    ValueData& data = *m_valuesp;
    ValueData::With& with = data.m_with;
    with = ValueData::With{};
    with.m_grouping = grouping;
    with.m_limit = std::min(limit, UINT32_MAX - m_total);  // Bins index with 32 bits
    with.m_values = ValueData::Value{data.positionWords()};
    std::vector<ValueData::SizedElement>& elements = data.m_sizedElements;
    if (grouping != VlCovBinGrouping::Fixed) {
        // One bin, or a bin per value, holds a set of values, so the filter tests each
        // candidate once, in value order: then the values it keeps come in order, and the
        // limits hold when checked as they come
        std::vector<ValueData::Range> ranges;
        for (ValueData::SizedElement& element : elements) {
            ranges.push_back({std::move(element.m_lo), std::move(element.m_hi), {}});
        }
        data.normalize(ranges);
        elements.clear();
        for (ValueData::Range& range : ranges) {
            elements.push_back({std::move(range.m_lo), std::move(range.m_hi), {}});
        }
    }
    // The filter is evaluated for each candidate, so bound the construction time
    ValueData::Value candidates{data.positionWords()};
    for (const ValueData::SizedElement& element : elements) {
        data.countValues(element.m_lo, element.m_hi, candidates);
    }
    with.m_candidates = data.compare(candidates, data.toPosition(ValueData::CANDIDATE_LIMIT)) > 0;
    if (with.m_candidates) elements.clear();
}

bool VlCoverpoint::withNext() {
    ValueData& data = *m_valuesp;
    ValueData::With& with = data.m_with;
    if (with.m_full || with.m_next == data.m_sizedElements.size()) return false;
    ++with.m_next;
    return true;
}

QData VlCoverpoint::withLo() const {
    const ValueData& data = *m_valuesp;
    return ValueData::number(data.m_sizedElements[data.m_with.m_next - 1].m_lo);
}

void VlCoverpoint::withLoW(WXDataOutP<> valuep) const {
    const ValueData& data = *m_valuesp;
    const ValueData::Value& value = data.m_sizedElements[data.m_with.m_next - 1].m_lo;
    std::copy(value.begin(), value.end(), valuep.datap());
}
void VlCoverpoint::withLoW(WXDataOutP<2> valuep) const {
    const ValueData& data = *m_valuesp;
    const ValueData::Value& value = data.m_sizedElements[data.m_with.m_next - 1].m_lo;
    for (uint32_t i = 0; i < data.m_words; ++i) valuep[i] = value[i];
}

QData VlCoverpoint::withHi() const {
    const ValueData& data = *m_valuesp;
    return ValueData::number(data.m_sizedElements[data.m_with.m_next - 1].m_hi);
}

void VlCoverpoint::withHiW(WXDataOutP<> valuep) const {
    const ValueData& data = *m_valuesp;
    const ValueData::Value& value = data.m_sizedElements[data.m_with.m_next - 1].m_hi;
    std::copy(value.begin(), value.end(), valuep.datap());
}
void VlCoverpoint::withHiW(WXDataOutP<2> valuep) const {
    const ValueData& data = *m_valuesp;
    const ValueData::Value& value = data.m_sizedElements[data.m_with.m_next - 1].m_hi;
    for (uint32_t i = 0; i < data.m_words; ++i) valuep[i] = value[i];
}

bool VlCoverpoint::withRun(QData lo, QData hi) {
    VlWide<VL_WQ_WORDS_E> low;
    VlWide<VL_WQ_WORDS_E> high;
    VL_SET_WQ(low.aval_mut(), lo);
    VL_SET_WQ(high.aval_mut(), hi);
    return withRunW(low.aval(), high.aval());
}

bool VlCoverpoint::withRunW(WXDataInP<> lop, WXDataInP<> hip) {
    ValueData& data = *m_valuesp;
    ValueData::With& with = data.m_with;
    ValueData::Value lo = data.read(lop);
    ValueData::Value hi = data.read(hip);
    const bool values = with.m_grouping == VlCovBinGrouping::Values;
    if (values) data.countValues(lo, hi, with.m_values);
    std::vector<ValueData::Range>& kept = with.m_kept;
    ValueData::Value next;
    if (!kept.empty()) {
        next = kept.back().m_hi;
        data.increment(next);
    }
    if (!kept.empty() && next == lo && data.less(kept.back().m_hi, lo)) {
        kept.back().m_hi = std::move(hi);  // Continues the last run
    } else {
        kept.push_back({std::move(lo), std::move(hi), {}});
    }
    // Bins each of a value, or runs of values, beyond the limit have too much memory.  Neither
    // count decreases as values come, so the bins are then ignored.
    with.m_full = values ? data.compare(with.m_values, data.toPosition(with.m_limit)) > 0
                         : kept.size() > with.m_limit;
    return !with.m_full;
}
bool VlCoverpoint::withRunW(WXDataInP<2> lop, WXDataInP<2> hip) {
    ValueData& data = *m_valuesp;
    const ValueData::Value lo = data.read(lop);
    const ValueData::Value hi = data.read(hip);
    return withRunW(ValueData::view(lo), ValueData::view(hi));
}

void VlCoverpoint::withFinish(VlCovBinKind kind, QData count, bool positive, const char* name,
                              const char* file, int line, int col) {
    ValueData& data = *m_valuesp;
    assert(!data.m_frozen);
    ValueData::With& with = data.m_with;
    std::vector<ValueData::Range> kept;
    kept.swap(with.m_kept);
    data.m_sizedElements.clear();
    const bool values = with.m_grouping == VlCovBinGrouping::Values;
    if (VL_UNLIKELY(with.m_candidates)) {
        kept.clear();
        _vl_cov_warn_ignored(file, line,
                             "Coverage bin 'with' filter has more than 2**"
                                 + std::to_string(ValueData::CANDIDATE_LIMIT_LOG2)
                                 + " candidate values",
                             name);
    } else if (VL_UNLIKELY(with.m_full)) {
        kept.clear();
        _vl_cov_warn_ignored(file, line,
                             values ? "Coverage bin array needs more bins than --coverage-max-bins"
                                    : "Coverage bin 'with' filter keeps values in more ranges than"
                                      " --coverage-max-bins",
                             name);
    }
    if (with.m_grouping == VlCovBinGrouping::Fixed) {
        // Filtered first, then distributed (IEEE 1800-2023 19.5.1.1)
        for (ValueData::Range& range : kept) {
            data.m_sizedElements.push_back({std::move(range.m_lo), std::move(range.m_hi), {}});
        }
        sizedFinish(kind, count, positive, with.m_limit, name, file, line, col);
        return;
    }
    data.m_sized.emplace_back();
    ValueData::Sized& sized = data.m_sized.back();
    sized.m_kind = kind;
    sized.m_first = m_total;
    if (kept.empty()) return;  // No bin without a value (IEEE 1800-2023 19.11.1)
    // The values, disjoint runs in order (see withBegin), of a bin each at its position, or of
    // one bin
    ValueData::Value position{data.positionWords()};
    for (const ValueData::Range& range : kept) {
        sized.m_elements.push_back({range.m_lo, range.m_hi, position});
        if (data.m_bits <= VL_QUADSIZE) {
            sized.m_fast.push_back({data.orderValue(ValueData::number(range.m_lo)),
                                    data.orderValue(ValueData::number(range.m_hi)),
                                    ValueData::number(position)});
        }
        if (values) data.countValues(range.m_lo, range.m_hi, position);
    }
    sized.m_count = values ? static_cast<uint32_t>(ValueData::number(position)) : 1;
    sized.m_perBin = data.toPosition(1);
    sized.m_fastPerBin = 1;
    sized.m_sorted = true;
    sized.m_unit = true;
    assert(m_nextBase == m_total);
    m_total += sized.m_count;
    m_counts.resize(m_total, 0);
    m_crossIdx.resize(m_total, -1);
    data.m_values.resize(m_total);
    addNamer(kind, sized.m_count, values ? VlCovBinNaming::Values : VlCovBinNaming::Single, name,
             file, line, col);
    // Give each bin its values, for exclusions and cross selections
    uint32_t bin = sized.m_first;
    for (ValueData::Range& range : kept) {
        if (!values) {
            data.m_values[bin].m_ranges.push_back(std::move(range));
            continue;
        }
        for (ValueData::Value value = range.m_lo; true; data.increment(value)) {
            data.m_values[bin++].m_ranges.push_back({value, value, {}});
            if (value == range.m_hi) break;
        }
    }
}

bool VlCoverpoint::sizedSample(uint32_t sized, QData value, bool enabled) {
    ValueData& data = *m_valuesp;
    const ValueData::Sized& array = data.m_sized[sized];
    if (array.m_fast.empty() && !array.m_elements.empty()) {  // Positions beyond 64 bits
        VlWide<VL_WQ_WORDS_E> words;
        VL_SET_WQ(words.aval_mut(), value);
        return sizedSampleW(sized, words.aval(), enabled);
    }
    const uint64_t ordered = data.orderValue(value);
    auto beginIt = array.m_fast.begin();
    auto endIt = array.m_fast.end();
    if (array.m_sorted) {
        // Of disjoint runs in value order, only the last one starting by the value may hold it
        endIt = std::upper_bound(beginIt, endIt, ordered,
                                 [](uint64_t candidate, const ValueData::SizedFast& run) {
                                     return candidate < run.m_lo;
                                 });
        if (endIt != beginIt) beginIt = std::prev(endIt);
    }
    uint32_t last = UINT32_MAX;  // No bin yet; bins index below UINT32_MAX
    for (auto it = beginIt; it != endIt; ++it) {
        const ValueData::SizedFast& element = *it;
        if (ordered < element.m_lo || ordered > element.m_hi) continue;
        const uint64_t bin = (element.m_position + (ordered - element.m_lo)) / array.m_fastPerBin;
        // Bins past the last hold none; it holds the remaining values
        sizedHit(array.m_kind,
                 array.m_first + static_cast<uint32_t>(std::min<uint64_t>(bin, array.m_count - 1)),
                 enabled, last);
    }
    return last != UINT32_MAX;
}

bool VlCoverpoint::sizedSampleW(uint32_t sized, WXDataInP<> valuep, bool enabled) {
    ValueData& data = *m_valuesp;
    const ValueData::Sized& array = data.m_sized[sized];
    auto beginIt = array.m_elements.begin();
    auto endIt = array.m_elements.end();
    if (array.m_sorted) {
        // Of disjoint runs in value order, only the last one starting by the value may hold it
        endIt
            = std::upper_bound(beginIt, endIt, valuep,
                               [&](WXDataInP<> candidate, const ValueData::SizedElement& element) {
                                   return data.less(candidate, element.m_lo);
                               });
        if (endIt != beginIt) beginIt = std::prev(endIt);
    }
    uint32_t last = UINT32_MAX;  // No bin yet; bins index below UINT32_MAX
    for (auto it = beginIt; it != endIt; ++it) {
        const ValueData::SizedElement& element = *it;
        if (data.less(valuep, element.m_lo) || data.less(element.m_hi, valuep)) continue;
        uint64_t bin = UINT64_MAX;  // Past the last bin
        if (array.m_unit) {
            // A value's position is its bin, below 2^33 (see m_unit): the sum of the element's
            // position and the low 64 bits of the value's distance from the element's first value
            bin = ValueData::number(element.m_position)
                  + (VL_SET_QW(valuep) - ValueData::number(element.m_lo));
        } else {
            ValueData::Value position = data.distance(ValueData::view(element.m_lo), valuep);
            data.increase(position, element.m_position);
            ValueData::Value quotient{data.positionWords()};
            data.quotient(position, array.m_perBin, quotient);
            if (data.narrow(quotient)) bin = ValueData::number(quotient);
        }
        // Bins past the last hold none; it holds the remaining values
        sizedHit(array.m_kind,
                 array.m_first + static_cast<uint32_t>(std::min<uint64_t>(bin, array.m_count - 1)),
                 enabled, last);
    }
    return last != UINT32_MAX;
}
bool VlCoverpoint::sizedSampleW(uint32_t sized, WXDataInP<2> valuep, bool enabled) {
    const ValueData& data = *m_valuesp;
    const ValueData::Value value = data.read(valuep);
    return sizedSampleW(sized, ValueData::view(value), enabled);
}

void VlCoverpoint::transitionTable(std::initializer_list<EData> items) {
    assert(!m_transitions.empty());  // transitionAdd() added the sequence
    Transition& sequence = m_transitions.back();
    for (const EData* itemp = items.begin(); itemp != items.end();) {
        const EData* const valuesp = itemp + 1;
        itemp = valuesp + *itemp * sequence.m_words;
        sequence.m_values.insert(sequence.m_values.end(), valuesp, itemp);
        sequence.m_ends.push_back(
            static_cast<uint32_t>(sequence.m_values.size() / sequence.m_words));
    }
}

VL_ATTR_ALWINLINE
bool VlCoverpoint::Transition::matches(uint32_t item, WDataInPAny valuep) const {
    // The item's values ascend: binary search them, comparing each from its top word
    uint32_t lo = item ? m_ends[item - 1] : 0;
    uint32_t hi = m_ends[item];
    // A value of one word, of a coverpoint of up to 32 bits, compares directly
    if (m_words == 1) {
        return std::binary_search(m_values.data() + lo, m_values.data() + hi, valuep[0]);
    }
    while (lo < hi) {
        const uint32_t mid = lo + (hi - lo) / 2;
        const EData* const midp = m_values.data() + mid * m_words;
        uint32_t word = m_words - 1;
        while (word && midp[word] == valuep[word]) --word;
        if (midp[word] == valuep[word]) return true;
        if (midp[word] < valuep[word]) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return false;
}

bool VlCoverpoint::transitionSample(uint32_t seq, QData value) {
    // As words, for two stores per sample; matches() compares a value of one word directly
    VlWide<VL_WQ_WORDS_E> words;
    VL_SET_WQ(words, value);
    return transitionSampleWAny(seq, words);
}

bool VlCoverpoint::transitionSampleWAny(uint32_t seq, WDataInPAny valuep) {
    Transition& sequence = m_transitions[seq];
    // A partial match grows by a value its next item holds, and completes once every item has
    // held one; a value the first item holds also starts a partial match
    bool complete = false;
    sequence.m_next.clear();
    for (const uint32_t length : sequence.m_active) {
        if (!sequence.matches(length, valuep)) continue;
        if (length + 1 == sequence.m_ends.size()) {
            complete = true;
        } else {
            sequence.m_next.push_back(length + 1);
        }
    }
    if (sequence.matches(0, valuep)) sequence.m_next.push_back(1);
    sequence.m_active.swap(sequence.m_next);
    return complete;
}

void VlCoverpoint::sizedHit(VlCovBinKind kind, uint32_t bin, bool enabled, uint32_t& last) {
    // The elements hold consecutive positions, so the bins holding a value come in order, and
    // one that two elements share repeats only in a row: count it once (IEEE 1800-2023 19.5)
    if (bin == last) return;
    last = bin;
    if (!enabled) return;
    if (kind == VlCovBinKind::KIND_NORMAL) {
        incrementNormalBin(bin);
    } else {
        recordHit(bin);
    }
}

void VlCoverpoint::init(const char* hier, uint32_t atLeast, uint32_t nBins) {
    this->hier(hier);
    m_atLeast = atLeast;
    m_total = nBins;
    m_counts.assign(nBins, 0);
    m_crossIdx.assign(nBins, -1);
    m_crossToBin.clear();
}

void VlCoverpoint::addNamer(VlCovBinKind set, uint32_t count, VlCovBinNaming naming,
                            const char* name, const char* file, int line, int col) {
    m_namers.emplace_back(set, count, m_nextBase, naming, name, file, line, col);
    if (set == VlCovBinKind::KIND_NORMAL) {
        // Assign each Normal bin a cross index, and record the inverse map.
        for (uint32_t b = m_nextBase; b < m_nextBase + count; ++b) {
            m_crossIdx[b] = static_cast<int>(m_crossToBin.size());
            m_crossToBin.push_back(b);
        }
        m_normal += count;
    }
    m_nextBase += count;
}

std::string VlCoverpoint::normalBinName(uint32_t crossIdx) const {
    // Build the bin name based on the bin index
    return declaredBinName(m_crossToBin[crossIdx]);
}

void VlCoverpoint::mergeInto(VlCovMergedItems& items) const {
    VlCovMergedItem& item = items.findNewItem(hier());
    item.options(m_atLeast, typeWeight());
    // The bins coverageParts() counts
    for (const uint32_t bin : m_crossToBin) item.addBin(declaredBinName(bin), m_counts[bin]);
}

const VlCovNamer& VlCoverpoint::namerFor(uint32_t i) const {
    // Namers are appended in ascending order covering [0, m_total).
    const auto it = std::upper_bound(
        m_namers.begin(), m_namers.end(), i,
        [](uint32_t bin, const VlCovNamer& namer) { return bin < namer.base(); });
    assert(it != m_namers.begin());
    return *std::prev(it);
}

std::string VlCoverpoint::declaredBinName(uint32_t bin) const {
    const VlCovNamer& nm = namerFor(bin);
    std::string name = nm.name();
    if (nm.naming() == VlCovBinNaming::Array) {
        name += '[' + std::to_string(bin - nm.base()) + ']';
    } else if (nm.naming() == VlCovBinNaming::Numbered) {
        name += '_' + std::to_string(bin - nm.base());
    } else if (nm.naming() == VlCovBinNaming::Values) {
        name += '[' + m_valuesp->valueName(bin) + ']';
    }
    return name;
}

uint32_t VlCoverpoint::reportedBin(uint32_t i) const {
    return m_valuesp ? m_valuesp->m_reported[i] : i;
}

uint32_t VlCoverpoint::binCount() const {
    return m_valuesp ? static_cast<uint32_t>(m_valuesp->m_reported.size()) : m_total;
}

std::string VlCoverpoint::binName(uint32_t i) const { return declaredBinName(reportedBin(i)); }

#if VM_COVERAGE
// Key of the coverage computation (IEEE 1800-2023 19.11), or "", which leaves the key out, for
// the default value 1, so that the records of the common case keep their names
static const char* _vl_cov_score_key(const char* keyp, uint32_t value) VL_PURE {
    return value == 1 ? "" : keyp;
}

void VlCoverpoint::registerBins(VerilatedCovContext* covcontextp, const char* page,
                                uint32_t itemWeight, uint32_t groupWeight, bool mergeInstances) {
    const std::string threshStr = std::to_string(m_atLeast);
    const std::string weightStr = std::to_string(itemWeight);
    const std::string groupWeightStr = std::to_string(groupWeight);
    const char* const threshKeyp = _vl_cov_score_key("thresh", m_atLeast);
    const char* const weightKeyp = _vl_cov_score_key("weight", itemWeight);
    const char* const groupWeightKeyp = _vl_cov_score_key("group_weight", groupWeight);
    for (uint32_t reported = 0; reported < binCount(); ++reported) {
        const uint32_t i = reportedBin(reported);
        const VlCovNamer& nm = namerFor(i);
        const VlCovBinKind kind = binKind(reported);
        const std::string binp = binName(reported);
        const std::string full = hier() + "." + binp;
        const std::string lineStr = std::to_string(nm.line());
        const std::string colStr = std::to_string(nm.col());
        // An empty key leaves out the bin type of a Normal bin
        const char* const binType = kind == VlCovBinKind::KIND_NORMAL    ? ""
                                    : kind == VlCovBinKind::KIND_IGNORE  ? "ignore"
                                    : kind == VlCovBinKind::KIND_ILLEGAL ? "illegal"
                                                                         : "default";
        covcontextp->_inserti(&m_counts[i], this,
                              mergeInstances ? &VlCoverpointIf::databaseTypeWeight
                                             : &VlCoverpointIf::databaseItemWeight);
        covcontextp->_insertf(__FILE__, __LINE__);
        covcontextp->_insertp("hier", full.c_str(), "page", page, "filename", nm.file(), "lineno",
                              lineStr.c_str(), "column", colStr.c_str(), "bin", binp.c_str(),
                              binType[0] ? "bin_type" : "", binType, threshKeyp, threshStr.c_str(),
                              weightKeyp, weightStr.c_str(), groupWeightKeyp,
                              groupWeightStr.c_str());
    }
}
#endif  // VM_COVERAGE

//=============================================================================
// VlCoverCross

void VlCoverCross::init(const char* hier, uint32_t atLeast, uint32_t dims,
                        VlCoverpoint* const* cps, const char* file, int line, int col) {
    this->hier(hier);
    m_atLeast = atLeast;
    m_file = file;
    m_line = line;
    m_col = col;
    assert(dims == m_dims);
    // Accumulate in 64 bits so the overflow check itself cannot overflow.
    uint64_t product = m_numAutoBins ? 1 : 0;
    for (uint32_t d = 0; d < dims; ++d) {
        m_dimensionsp[d] = {cps[d], nullptr, cps[d]->normalBinCount(), 1};
        product *= m_dimensionsp[d].bins;
        if (VL_UNLIKELY(product > UINT32_MAX)) {  // LCOV_EXCL_START
            VL_FATAL_MT(file, line, "", "Cross has too many auto bins to represent");
        }  // LCOV_EXCL_STOP
    }
    assert(product == m_numAutoBins);
    // stride[d] = product of the Normal bin counts of all dimensions after d.
    // Counts down with an offset so the unsigned index never wraps below zero.
    for (uint32_t d = dims; d > 1; --d) {
        m_dimensionsp[d - 2].stride = m_dimensionsp[d - 1].stride * m_dimensionsp[d - 1].bins;
    }
}

void VlCoverCross::addBin(VlCovBinKind kind, std::initializer_list<uint64_t> selection,
                          const char* namep, const char* filep, int line, int col) {
    if (!m_numAutoBins) return;  // An empty product creates no cross bin.
    addBinImpl(kind, selection.begin(), static_cast<uint32_t>(selection.size()), namep, filep,
               line, col, m_explicitp->numBins);
}

void VlCoverCross::addBinImpl(VlCovBinKind kind, const uint64_t* sourcep, uint32_t words,
                              const char* namep, const char* filep, int line, int col,
                              uint32_t iffIndex) {
    Explicit& data = *m_explicitp;
    assert(words == VL_BITWORD_Q(static_cast<uint64_t>(m_numAutoBins) + VL_QUADSIZE - 1));
    assert(data.numBins < data.bins.size());
    uint64_t* const selectionp = data.selectionp + static_cast<uint64_t>(data.numBins) * words;
    std::copy(sourcep, sourcep + words, selectionp);
    Bin& bin = data.bins[data.numBins++];
    bin.selectionp = selectionp;
    bin.namep = namep;
    bin.filep = filep;
    bin.line = line;
    bin.col = col;
    bin.kind = kind;
    bin.iffIndex = iffIndex;
    if (kind == VlCovBinKind::KIND_NORMAL) ++data.normalBins;
    for (uint32_t word = 0; word < words; ++word) {
        data.wordsp[word].autoExcluded |= selectionp[word];
    }
}

void VlCoverCross::finalizeBins() {
    if (!hasExplicitBins()) return;
    Explicit& data = *m_explicitp;
    assert(data.numBins == data.bins.size());
    uint32_t autoIdx = 0;
    for (uint32_t flat = 0; flat < m_numAutoBins; ++flat) {
        if (!(data.wordsp[flat / 64].autoExcluded & (uint64_t{1} << (flat % 64)))) {
            assert(autoIdx < data.autoBins.size());
            data.autoBins[autoIdx++] = flat;
        }
    }
    const uint32_t words = m_numAutoBins / 64 + (m_numAutoBins % 64 != 0);
    assert(autoIdx == data.autoBins.size());
    data.minBinWords = words;
    uint64_t pos = 0;
    const uint32_t* const indicesp = data.binWords.begin();
    for (Bin& bin : data.bins) {
        const uint64_t begin = pos;
        for (uint32_t word = 0; word < words; ++word) {
            if (bin.selectionp[word]) {
                assert(pos < data.binWords.size());
                data.binWords[pos++] = word;
            }
        }
        bin.wordIndicesp = indicesp ? indicesp + begin : nullptr;
        bin.numWords = static_cast<uint32_t>(pos - begin);
        data.minBinWords = std::min(data.minBinWords, bin.numWords);
    }
    assert(pos == data.binWords.size());
}

template <bool T_Explicit, bool T_RecordHits>
void VlCoverCross::iterateProduct(uint32_t dim, uint32_t baseIdx) {
    const VlCoverpoint* const cpp = m_dimensionsp[dim].cpp;
    const uint32_t hits = cpp->hitCount();
    const uint32_t* const listp = m_dimensionsp[dim].hitsp;
    const bool last = (dim == m_dims - 1);
    const uint32_t stride = m_dimensionsp[dim].stride;
    for (uint32_t hit = 0; hit < hits; ++hit) {
        const uint32_t idx = baseIdx + listp[hit] * stride;
        if (last) {
            if (T_Explicit) {
                incrementTuple<T_RecordHits>(idx);
            } else {
                incrementAuto(idx);
            }
        } else {
            iterateProduct<T_Explicit, T_RecordHits>(dim + 1, idx);
        }
    }
}

void VlCoverCross::incrementBin(Bin& bin) {
    if (++bin.count == m_atLeast && bin.kind == VlCovBinKind::KIND_NORMAL) ++m_numCovered;
    if (VL_UNLIKELY(bin.kind == VlCovBinKind::KIND_ILLEGAL)) {
        VL_PRINTF_MT("%%Error: %s:%d: Illegal cross bin '%s' hit in cross '%s'.\n", bin.filep,
                     bin.line, bin.namep, hier().c_str());  // lintok-begin-on-ref
        VL_STOP_MT(bin.filep, bin.line, "");
    }
}

template <bool T_ApplyIffs>
void VlCoverCross::sampleSingleTuple(uint32_t idx, const bool* binIffsp) {
    Explicit& data = *m_explicitp;
    const uint32_t word = idx / VL_QUADSIZE;
    const uint64_t bit = uint64_t{1} << VL_BITBIT_Q(idx);
    if (!(data.wordsp[word].autoExcluded & bit)) {
        incrementAuto(idx);
        return;
    }
    for (Bin& bin : data.bins) {
        if (T_ApplyIffs && !binIffsp[bin.iffIndex]) continue;
        if (bin.selectionp[word] & bit) incrementBin(bin);
    }
}

template <bool T_ApplyIffs, uint32_t T_Touched, bool T_Dense>
void VlCoverCross::sampleBins(const bool* binIffsp) {
    struct HitWord final {
        uint32_t index;
        uint64_t bits;
    };
    Explicit& data = *m_explicitp;
    const uint64_t bins = data.numBins;
    const uint64_t touched = T_Touched ? T_Touched : data.numTouchedWords;
    const Word* const wordsp = data.wordsp;
    std::array<HitWord, T_Touched> cached{};
    for (uint32_t i = 0; i < T_Touched; ++i) {
        const uint32_t word = wordsp[i].touchedWord;
        cached[i] = {word, wordsp[word].hitBits};
    }
    for (uint64_t binIdx = 0; binIdx < bins; ++binIdx) {
        Bin& bin = data.bins[binIdx];
        if (T_ApplyIffs && !binIffsp[bin.iffIndex]) continue;
        bool matched = false;
        if (T_Touched == 1) {
            matched = (bin.selectionp[cached[0].index] & cached[0].bits) != 0;
        } else if (T_Dense || bin.numWords >= touched) {
            for (uint64_t i = 0; i < touched; ++i) {
                const uint32_t word = T_Touched ? cached[i].index : wordsp[i].touchedWord;
                const uint64_t hits = T_Touched ? cached[i].bits : wordsp[word].hitBits;
                if (bin.selectionp[word] & hits) {
                    matched = true;
                    break;
                }
            }
        } else {
            for (uint32_t pos = 0; pos < bin.numWords; ++pos) {
                const uint32_t word = bin.wordIndicesp[pos];
                if (bin.selectionp[word] & wordsp[word].hitBits) {
                    matched = true;
                    break;
                }
            }
        }
        if (matched) incrementBin(bin);
    }
    for (uint32_t i = 0; i < data.numTouchedWords; ++i) {
        data.wordsp[wordsp[i].touchedWord].hitBits = 0;
    }
    data.numTouchedWords = 0;
}

template <bool T_ApplyIffs, bool T_Dense>
void VlCoverCross::sampleHitWords(const bool* binIffsp) {
    switch (m_explicitp->numTouchedWords) {
    case 1: sampleBins<T_ApplyIffs, 1, T_Dense>(binIffsp); break;
    case 2: sampleBins<T_ApplyIffs, 2, T_Dense>(binIffsp); break;
    case 3: sampleBins<T_ApplyIffs, 3, T_Dense>(binIffsp); break;
    default: sampleBins<T_ApplyIffs, 0, T_Dense>(binIffsp); break;
    }
}

void VlCoverCross::sample(const bool* binIffsp) {
    if (VL_UNLIKELY(!m_numAutoBins)) return;
    // Fast path: if any dimension had no Normal-bin hit, the cross cannot hit.
    bool single = true;
    for (uint32_t d = 0; d < m_dims; ++d) {
        const uint32_t hits = m_dimensionsp[d].cpp->hitCount();
        if (hits == 0) return;
        single &= hits == 1;
    }
    if (single) {
        uint32_t idx = 0;
        for (uint32_t d = 0; d < m_dims; ++d) {
            idx += m_dimensionsp[d].cpp->hitList()[0] * m_dimensionsp[d].stride;
        }
        if (hasExplicitBins()) {
            if (binIffsp) {
                sampleSingleTuple<true>(idx, binIffsp);
            } else {
                sampleSingleTuple<false>(idx, nullptr);
            }
        } else {
            incrementAuto(idx);
        }
        return;
    }
    bool enabled = true;
    if (hasExplicitBins() && binIffsp && !binIffsp[m_explicitp->bins[0].iffIndex]) {
        enabled = std::any_of(m_explicitp->bins.begin() + 1, m_explicitp->bins.end(),
                              [binIffsp](const Bin& bin) { return binIffsp[bin.iffIndex]; });
        if (!enabled && m_explicitp->autoBins.empty()) return;
    }
    for (uint32_t d = 0; d < m_dims; ++d) {
        m_dimensionsp[d].hitsp = m_dimensionsp[d].cpp->hitList();
    }
    if (!hasExplicitBins()) {
        iterateProduct<false>(0, 0);
        return;
    }
    if (!enabled) {
        iterateProduct<true, false>(0, 0);
        return;
    }
    iterateProduct<true>(0, 0);
    if (m_explicitp->numTouchedWords) {
        const bool dense = m_explicitp->minBinWords >= m_explicitp->numTouchedWords;
        if (binIffsp) {
            if (dense) {
                sampleHitWords<true, true>(binIffsp);
            } else {
                sampleHitWords<true, false>(binIffsp);
            }
        } else {
            if (dense) {
                sampleHitWords<false, true>(nullptr);
            } else {
                sampleHitWords<false, false>(nullptr);
            }
        }
    }
}

std::string VlCoverCross::binName(uint32_t i) const {
    if (hasExplicitBins()) {
        if (i < m_explicitp->bins.size()) return m_explicitp->bins[i].namep;
        i -= static_cast<uint32_t>(m_explicitp->bins.size());
    }
    return autoBinName(autoIndex(i));
}

std::string VlCoverCross::autoBinName(uint32_t flat) const {
    // Built on demand: the tuple of each coverpoint's own bin name, as IEEE 1800-2023 19.6
    // writes a cross product, '<a1,b1>'
    std::string name{"<"};
    for (uint32_t d = 0; d < m_dims; ++d) {
        const Dimension& dimension = m_dimensionsp[d];
        const uint32_t crossIdx = (flat / dimension.stride) % dimension.bins;
        if (d > 0) name += ',';
        name += dimension.cpp->normalBinName(crossIdx);
    }
    name += '>';
    return name;
}

void VlCoverCross::mergeInto(VlCovMergedItems& items) const {
    VlCovMergedItem& item = items.findNewItem(hier());
    item.options(1, typeWeight());  // A cross bin is covered once hit
    // The bins coverageParts() counts, which share a bin when they share its name.  As no bin
    // name holds ',' or '<', an automatic bin's, <bin1,...,binN> (IEEE 1800-2023 19.11.3), is
    // that of no other automatic bin, nor of an explicit bin.
    const uint32_t explicitCount
        = hasExplicitBins() ? static_cast<uint32_t>(m_explicitp->bins.size()) : 0;
    for (uint32_t i = 0; i < binCount(); ++i) {
        if (i < explicitCount) {
            const Bin& bin = m_explicitp->bins[i];
            if (bin.kind == VlCovBinKind::KIND_NORMAL) item.addBin(bin.namep, bin.count);
            continue;
        }
        const uint32_t flat = autoIndex(i - explicitCount);
        item.addBin(autoBinName(flat), m_flatCountsp[flat]);
    }
}

#if VM_COVERAGE
void VlCoverCross::registerBins(VerilatedCovContext* covcontextp, const char* page,
                                uint32_t itemWeight, uint32_t groupWeight, bool mergeInstances) {
    const std::string lineStr = std::to_string(m_line);
    const std::string colStr = std::to_string(m_col);
    const std::string threshStr = std::to_string(m_atLeast);
    const std::string weightStr = std::to_string(itemWeight);
    const std::string groupWeightStr = std::to_string(groupWeight);
    const char* const threshKeyp = _vl_cov_score_key("thresh", m_atLeast);
    const char* const weightKeyp = _vl_cov_score_key("weight", itemWeight);
    const char* const groupWeightKeyp = _vl_cov_score_key("group_weight", groupWeight);
    const uint32_t explicitCount
        = hasExplicitBins() ? static_cast<uint32_t>(m_explicitp->bins.size()) : 0;
    // Use the same indexed names for registration and the runtime read interface.
    for (uint32_t i = 0; i < binCount(); ++i) {
        const std::string bin = binName(i);
        const std::string full = hier() + "." + bin;
        if (i < explicitCount) {
            Bin& userBin = m_explicitp->bins[i];
            const std::string binLineStr = std::to_string(userBin.line);
            const std::string binColStr = std::to_string(userBin.col);
            // An empty key leaves out the bin type of a Normal bin
            const char* const binType = userBin.kind == VlCovBinKind::KIND_NORMAL   ? ""
                                        : userBin.kind == VlCovBinKind::KIND_IGNORE ? "ignore"
                                                                                    : "illegal";
            covcontextp->_inserti(&userBin.count, this,
                                  mergeInstances ? &VlCoverpointIf::databaseTypeWeight
                                                 : &VlCoverpointIf::databaseItemWeight);
            covcontextp->_insertf(__FILE__, __LINE__);
            covcontextp->_insertp("hier", full.c_str(), "page", page, "filename", userBin.filep,
                                  "lineno", binLineStr.c_str(), "column", binColStr.c_str(), "bin",
                                  bin.c_str(), "cross", "1", binType[0] ? "bin_type" : "", binType,
                                  threshKeyp, threshStr.c_str(), weightKeyp, weightStr.c_str(),
                                  groupWeightKeyp, groupWeightStr.c_str());
            continue;
        }
        const uint32_t flat = autoIndex(i - explicitCount);
        // cross_bins metadata: the same components joined by ',' (not read by the report)
        std::string crossBins;
        for (uint32_t d = 0; d < m_dims; ++d) {
            const Dimension& dimension = m_dimensionsp[d];
            const uint32_t crossIdx = (flat / dimension.stride) % dimension.bins;
            if (d > 0) crossBins += ",";
            crossBins += dimension.cpp->normalBinName(crossIdx);
        }
        covcontextp->_inserti(&m_flatCountsp[flat], this,
                              mergeInstances ? &VlCoverpointIf::databaseTypeWeight
                                             : &VlCoverpointIf::databaseItemWeight);
        covcontextp->_insertf(__FILE__, __LINE__);
        covcontextp->_insertp("hier", full.c_str(), "page", page, "filename", m_file, "lineno",
                              lineStr.c_str(), "column", colStr.c_str(), "bin", bin.c_str(),
                              "cross", "1", "cross_bins", crossBins.c_str(), threshKeyp,
                              threshStr.c_str(), weightKeyp, weightStr.c_str(), groupWeightKeyp,
                              groupWeightStr.c_str());
    }
}
#endif  // VM_COVERAGE

//=============================================================================
// VlCoverCrossDyn

class VlCoverCrossDyn::Layout final {
    friend class VlCoverCrossDyn;

    using Mask = std::vector<uint64_t>;
    using Search = VlCoverpoint::ValueData::Search;
    struct Selected final {
        Bin m_info{};  // Declaration metadata, bin kind, and original iff index
        Mask m_mask;  // Tuple-selection bitmap for the declared bin
    };
    uint32_t m_tuples = 0;  // Cartesian product of live coverpoint-bin counts
    uint32_t m_words = 0;  // 64-bit words per tuple-selection bitmap
    std::vector<Dimension> m_dimensions;  // Coverpoint bindings, hit lists, and tuple strides
    std::vector<uint32_t> m_counts;  // Dense automatic-bin counters, one slot per flat tuple ID
    std::vector<Bin> m_bins;  // Final compacted explicit-bin records
    std::vector<Word> m_hitWords;  // Auto-exclusion and hit masks, plus touched-word IDs
    std::vector<uint32_t> m_autoBins;  // Flat tuple IDs retained as automatic cross bins
    std::vector<uint32_t> m_binWords;  // Packed nonzero selection-word indices per explicit bin
    std::vector<uint64_t> m_selections;  // Contiguous bitmaps for finalized explicit bins
    Explicit m_explicitData{{nullptr, 0},
                            nullptr,
                            {nullptr, 0},
                            {nullptr, 0},
                            nullptr};  // Storage views bound to the base sampler
    std::vector<Mask> m_stack;  // Postfix evaluation stack for construction-time selections
    std::vector<Selected> m_selected;  // Declared bins pending exclusion and compaction
    uint32_t m_selectDimension = 0;  // Dimension whose binsof selection is being built
    uint32_t m_selectFirst = 0;  // First declared coverpoint bin named by the binsof term
    uint32_t m_selectEnd = 0;  // One past the last declared coverpoint bin named by binsof
    bool m_negate = false;  // Complement the completed dimension membership mask
    Search m_limit = Search::EMPTY;  // A search limit left the current bin's selection unknown
    std::vector<bool> m_allowed;  // Normal-bin membership mask for the current dimension
    // A 'with' filter being evaluated (IEEE 1800-2023 19.6.1.2).  Its result for a bin tuple
    // depends only on the bins of the dimensions it reads, the bin tuple's projection on them
    enum class Tested : uint8_t { UNKNOWN, ACCEPTED, REJECTED };
    struct Cursor final {  // The values of the bin of a dimension the filter reads
        using Streams = VlCoverpoint::ValueData::Streams;
        uint32_t m_dim = 0;  // Dimension
        uint32_t m_bin = 0;  // Declared coverpoint bin
        Streams m_streams;  // Of the bin, at the value of the dimension in the value tuple
        Streams m_first;  // Of the bin, at its first value
    };
    std::vector<Cursor> m_cursors;  // Of the dimensions the filter reads
    std::vector<uint64_t> m_keyStrides;  // Projection index stride of each dimension read
    std::vector<Tested> m_tested;  // By projection index
    Mask m_candidates;  // Bin tuples the filter selects from
    uint64_t m_nextTuple = 0;  // Bin tuple from which to find the next candidate
    uint64_t m_key = 0;  // Projection index of the value tuples being evaluated
    bool m_active = false;  // Evaluating the value tuples of m_key
    uint64_t m_matches = 0;  // Value tuples for which the filter is true to select; 0 for all
    uint64_t m_satisfied = 0;  // Value tuples of m_key for which the filter is true
    bool m_failed = false;  // The filter is false for a value tuple of m_key
    bool m_ignored = false;  // A filter of the bin being selected has too many value tuples

    static void setRange(Mask& mask, uint64_t first, uint64_t end) {
        while (first < end) {
            const uint64_t bit = VL_BITBIT_Q(first);
            const uint64_t bits = std::min<uint64_t>(VL_QUADSIZE - bit, end - first);
            mask[VL_BITWORD_Q(first)]
                |= (bits == VL_QUADSIZE ? ~uint64_t{0} : (uint64_t{1} << bits) - 1) << bit;
            first += bits;
        }
    }
    bool named(uint32_t index) const {
        const uint32_t bin = m_dimensions[m_selectDimension].cpp->m_crossToBin[index];
        return bin >= m_selectFirst && bin < m_selectEnd;
    }
    void range(WXDataInP<> lop, WXDataInP<> hip) {
        const VlCoverpoint* const cpp = m_dimensions[m_selectDimension].cpp;
        const VlCoverpoint::ValueData& data = *cpp->m_valuesp;
        const VlCoverpoint::ValueData::Range filter{data.read(lop), data.read(hip), {}};
        for (uint32_t i = 0; i < m_allowed.size(); ++i) {
            if (m_allowed[i] || !named(i)) continue;
            const Search search = data.intersects(cpp->m_crossToBin[i], filter);
            if (search == Search::VALUE) {
                m_allowed[i] = true;
            } else if (search != Search::EMPTY) {
                m_limit = search;
            }
        }
    }
    void range(WXDataInP<2> lop, WXDataInP<2> hip) {
        const VlCoverpoint* const cpp = m_dimensions[m_selectDimension].cpp;
        const VlCoverpoint::ValueData& data = *cpp->m_valuesp;
        const VlCoverpoint::ValueData::Value lo = data.read(lop);
        const VlCoverpoint::ValueData::Value hi = data.read(hip);
        range(VlCoverpoint::ValueData::view(lo), VlCoverpoint::ValueData::view(hi));
    }
    uint32_t binIndex(uint32_t dim, uint64_t tuple) const {
        const Dimension& dimension = m_dimensions[dim];
        return static_cast<uint32_t>((tuple / dimension.stride) % dimension.bins);
    }
    // The declared coverpoint bin of a dimension of a bin tuple
    uint32_t declaredBin(uint32_t dim, uint64_t tuple) const {
        return m_dimensions[dim].cpp->m_crossToBin[binIndex(dim, tuple)];
    }
    uint64_t projection(uint64_t tuple) const {
        uint64_t index = 0;
        for (size_t i = 0; i < m_cursors.size(); ++i) {
            index += binIndex(m_cursors[i].m_dim, tuple) * m_keyStrides[i];
        }
        return index;
    }
    // Find the next candidate bin tuple from m_nextTuple, then to look for one after it
    bool nextCandidate(uint64_t& tuple) {
        uint64_t word = VL_BITWORD_Q(m_nextTuple);
        if (word >= m_words) return false;
        uint64_t bits = m_candidates[word] & (~uint64_t{0} << VL_BITBIT_Q(m_nextTuple));
        while (!bits) {
            if (++word >= m_words) {
                m_nextTuple = m_tuples;
                return false;
            }
            bits = m_candidates[word];
        }
        // The lowest bit set, the number of bits below it
        tuple = word * VL_QUADSIZE + VL_COUNTONES_Q((bits & (~bits + 1)) - 1);
        m_nextTuple = tuple + 1;
        return true;
    }
    const VlCoverpoint::ValueData& values(const Cursor& cursor) const {
        return *m_dimensions[cursor.m_dim].cpp->m_valuesp;
    }
    const Cursor& dimCursor(uint32_t dim) const {
        return *std::find_if(m_cursors.begin(), m_cursors.end(),
                             [dim](const Cursor& cursor) { return cursor.m_dim == dim; });
    }
    // Start the value tuples of a bin tuple; false if a bin read has no value, all excluded
    bool startTuple(uint64_t tuple) {
        for (Cursor& cursor : m_cursors) {
            cursor.m_bin = declaredBin(cursor.m_dim, tuple);
            if (!values(cursor).firstValue(cursor.m_bin, cursor.m_streams)) return false;
            cursor.m_first = cursor.m_streams;
        }
        return true;
    }
    // Advance to the next value tuple, the last dimension read first; false after the last
    bool advance() {
        for (size_t i = m_cursors.size(); i > 0;) {
            Cursor& cursor = m_cursors[--i];
            if (!values(cursor).nextValue(cursor.m_bin, cursor.m_streams)) continue;
            for (size_t later = i + 1; later < m_cursors.size(); ++later) {
                m_cursors[later].m_streams = m_cursors[later].m_first;
            }
            return true;
        }
        return false;
    }
};

VlCoverCrossDyn::VlCoverCrossDyn()
    : VlCoverCross{0, 0}
    , m_layoutp{new Layout} {}

VlCoverCrossDyn::~VlCoverCrossDyn() = default;

void VlCoverCrossDyn::init(const char* hier, uint32_t atLeast, uint32_t dims,
                           VlCoverpoint* const* cps, const char* file, int line, int col) {
    Layout& data = *m_layoutp;
    uint64_t tuples = std::any_of(cps, cps + dims,
                                  [](const VlCoverpoint* cpp) { return !cpp->normalBinCount(); })
                          ? 0
                          : 1;
    for (uint32_t i = 0; i < dims && tuples <= UINT32_MAX; ++i) {
        tuples *= cps[i]->normalBinCount();
    }
    if (VL_UNLIKELY(tuples > UINT32_MAX)) {
        // Verilation ignores a larger product of the declared bins (COVERIGN), but sized bin
        // arrays get their bins at construction
        VL_WARN_MT(file, line, "",
                   "Unsupported: cross coverage with more than 2^32-1 tuples; cross ignored");
        tuples = 0;
    }
    data.m_tuples = static_cast<uint32_t>(tuples);
    data.m_words = VL_BITWORD_Q(static_cast<uint64_t>(data.m_tuples) + VL_QUADSIZE - 1);
    data.m_dimensions.resize(dims);
    data.m_counts.resize(data.m_tuples, 0);
    shape(dims, data.m_tuples);
    bindStorage(data.m_dimensions.data(), data.m_counts.data());
    VlCoverCross::init(hier, atLeast, dims, cps, file, line, col);
}

void VlCoverCrossDyn::selectAll() {
    Layout& data = *m_layoutp;
    data.m_stack.emplace_back(data.m_words, ~uint64_t{0});
    if (data.m_words) data.m_stack.back().back() &= VL_MASK_Q(data.m_tuples);
}

void VlCoverCrossDyn::selectDim(uint32_t dim, uint32_t first, uint32_t end, bool negated,
                                bool intersect) {
    Layout& data = *m_layoutp;
    data.m_selectDimension = dim;
    data.m_selectFirst = first;
    data.m_selectEnd = end;
    data.m_negate = negated;
    data.m_allowed.assign(data.m_dimensions[dim].bins, false);
    if (!intersect) {
        for (uint32_t i = 0; i < data.m_allowed.size(); ++i) data.m_allowed[i] = data.named(i);
    }
}

void VlCoverCrossDyn::selectRange(QData lo, QData hi) {
    VlWide<VL_WQ_WORDS_E> low;
    VlWide<VL_WQ_WORDS_E> high;
    VL_SET_WQ(low.aval_mut(), lo);
    VL_SET_WQ(high.aval_mut(), hi);
    m_layoutp->range(low.aval(), high.aval());
}

void VlCoverCrossDyn::selectRangeW(WXDataInP<> lop, WXDataInP<> hip) {
    m_layoutp->range(lop, hip);
}
void VlCoverCrossDyn::selectRangeW(WXDataInP<2> lop, WXDataInP<2> hip) {
    m_layoutp->range(lop, hip);
}

void VlCoverCrossDyn::selectDimEnd() {
    Layout& data = *m_layoutp;
    data.m_stack.emplace_back(data.m_words, 0);
    Layout::Mask& mask = data.m_stack.back();
    const Dimension& dim = data.m_dimensions[data.m_selectDimension];
    // Each run of adjacent selected bins covers one contiguous tuple span per period.
    std::vector<std::pair<uint32_t, uint32_t>> runs;  // [first, end) bin indices
    for (uint32_t i = 0; i < dim.bins;) {
        if (data.m_allowed[i] == data.m_negate) {
            ++i;
            continue;
        }
        const uint32_t begin = i++;
        while (i < dim.bins && data.m_allowed[i] != data.m_negate) ++i;
        runs.emplace_back(begin, i);
    }
    const uint64_t stride = dim.stride;
    const uint64_t period = stride * dim.bins;
    for (uint64_t base = 0; base < data.m_tuples; base += period) {
        for (const auto& run : runs) {
            Layout::setRange(mask, base + run.first * stride, base + run.second * stride);
        }
    }
}

void VlCoverCrossDyn::selectAnd() {
    Layout& data = *m_layoutp;
    Layout::Mask rhs = std::move(data.m_stack.back());
    data.m_stack.pop_back();
    for (uint32_t word = 0; word < data.m_words; ++word) data.m_stack.back()[word] &= rhs[word];
}

void VlCoverCrossDyn::selectOr() {
    Layout& data = *m_layoutp;
    Layout::Mask rhs = std::move(data.m_stack.back());
    data.m_stack.pop_back();
    for (uint32_t word = 0; word < data.m_words; ++word) data.m_stack.back()[word] |= rhs[word];
}

void VlCoverCrossDyn::withBegin(std::initializer_list<uint32_t> dims, QData matches, bool positive,
                                const char* namep, const char* filep, int line) {
    static constexpr uint64_t LIMIT = VlCoverpoint::ValueData::CANDIDATE_LIMIT;
    static constexpr uint64_t CAP = LIMIT + 1;  // Saturated count, over the limit
    Layout& data = *m_layoutp;
    data.m_candidates = std::move(data.m_stack.back());
    data.m_stack.back().assign(data.m_words, 0);
    data.m_matches = matches;
    if (VL_UNLIKELY(!positive)) {
        // An error, after which (+verilator+error+limit) the bin is ignored
        VL_PRINTF_MT("%%Error: %s:%d: Coverage cross bin '%s' 'matches' count must be a positive"
                     " integer (IEEE 1800-2023 19.6.1.2)\n",
                     filep, line, namep);
        VL_STOP_MT(filep, line, "");
        data.m_ignored = true;
        std::fill(data.m_candidates.begin(), data.m_candidates.end(), 0);
    }
    data.m_cursors.clear();
    data.m_keyStrides.clear();
    uint64_t projections = 1;
    for (const uint32_t dim : dims) {
        data.m_cursors.emplace_back();
        data.m_cursors.back().m_dim = dim;
        data.m_keyStrides.push_back(projections);
        projections *= data.m_dimensions[dim].bins;
    }
    // Without a bin tuple, the dimensions read may have more bins than an index holds
    if (!data.m_tuples) projections = 0;
    data.m_tested.assign(projections, Layout::Tested::UNKNOWN);
    // The filter is evaluated for the value tuples of each projection, so bound their number
    uint64_t total = 0;
    data.m_nextTuple = 0;
    for (uint64_t tuple; total <= LIMIT && data.nextCandidate(tuple);) {
        Layout::Tested& tested = data.m_tested[data.projection(tuple)];
        if (tested != Layout::Tested::UNKNOWN) continue;
        tested = Layout::Tested::REJECTED;  // Counted
        uint64_t product = 1;
        for (const Layout::Cursor& cursor : data.m_cursors) {
            const uint64_t count
                = data.values(cursor).binValueCount(data.declaredBin(cursor.m_dim, tuple), CAP);
            // A bin of a cross has a value, so 'count' is nonzero
            product = product > CAP / count ? CAP : std::min(product * count, CAP);
        }
        total = std::min(total + product, CAP);
    }
    std::fill(data.m_tested.begin(), data.m_tested.end(), Layout::Tested::UNKNOWN);
    data.m_nextTuple = 0;
    data.m_active = false;
    if (VL_UNLIKELY(total > LIMIT)) {
        _vl_cov_warn_ignored(filep, line,
                             "Coverage cross bin 'with' filter has more than 2**"
                                 + std::to_string(VlCoverpoint::ValueData::CANDIDATE_LIMIT_LOG2)
                                 + " candidate value tuples",
                             namep);
        data.m_ignored = true;
        std::fill(data.m_candidates.begin(), data.m_candidates.end(), 0);
    }
}

bool VlCoverCrossDyn::withNext() {
    Layout& data = *m_layoutp;
    if (data.m_active) {
        // The filter decides the bin tuples once true for 'matches' value tuples, or for all,
        // once false for one
        const bool decided = data.m_matches ? data.m_satisfied >= data.m_matches : data.m_failed;
        if (!decided && data.advance()) return true;
        const bool accepted = data.m_matches ? decided : !data.m_failed;
        data.m_tested[data.m_key] = accepted ? Layout::Tested::ACCEPTED : Layout::Tested::REJECTED;
        data.m_active = false;
    }
    for (uint64_t tuple; data.nextCandidate(tuple);) {
        data.m_key = data.projection(tuple);
        if (data.m_tested[data.m_key] != Layout::Tested::UNKNOWN) continue;
        if (!data.startTuple(tuple)) {  // A bin read has no value
            data.m_tested[data.m_key] = Layout::Tested::REJECTED;
            continue;
        }
        data.m_active = true;
        data.m_satisfied = 0;
        data.m_failed = false;
        return true;
    }
    return false;
}

QData VlCoverCrossDyn::withValue(uint32_t dim) const {
    return VlCoverpoint::ValueData::number(m_layoutp->dimCursor(dim).m_streams.front().m_value);
}

void VlCoverCrossDyn::withValueW(uint32_t dim, WXDataOutP<> valuep) const {
    const VlCoverpoint::ValueData::Value& value
        = m_layoutp->dimCursor(dim).m_streams.front().m_value;
    std::copy(value.begin(), value.end(), valuep.datap());
}
void VlCoverCrossDyn::withValueW(uint32_t dim, WXDataOutP<2> valuep) const {
    const VlCoverpoint::ValueData::Value& value
        = m_layoutp->dimCursor(dim).m_streams.front().m_value;
    uint32_t index = 0;
    for (const EData word : value) valuep[index++] = word;
}

void VlCoverCrossDyn::withTest(bool keep) {
    Layout& data = *m_layoutp;
    data.m_satisfied += keep;
    data.m_failed |= !keep;
}

void VlCoverCrossDyn::withEnd() {
    Layout& data = *m_layoutp;
    Layout::Mask& selection = data.m_stack.back();
    data.m_nextTuple = 0;
    for (uint64_t tuple; data.nextCandidate(tuple);) {
        if (data.m_tested[data.projection(tuple)] == Layout::Tested::ACCEPTED) {
            selection[VL_BITWORD_Q(tuple)] |= VL_BIT_Q(tuple);
        }
    }
    Layout::Mask{}.swap(data.m_candidates);
    std::vector<Layout::Tested>{}.swap(data.m_tested);
    data.m_cursors.clear();  // Releasing their streams
}

void VlCoverCrossDyn::selectBin(VlCovBinKind kind, const char* namep, const char* filep, int line,
                                int col, uint32_t iffIndex) {
    Layout& data = *m_layoutp;
    const bool ignored = data.m_ignored;  // Warned when the filter began
    data.m_ignored = false;
    if (VL_UNLIKELY(data.m_limit != Layout::Search::EMPTY)) {
        // Ignore a bin whose selection cannot be analyzed, rather than stop the simulation.
        VL_WARN_MT(
            filep, line, "",
            data.m_limit == Layout::Search::WORK_LIMIT
                ? "Cross bin selection exceeds the decision-graph work limit; bin ignored"
                : "Cross bin selection exceeds the decision-graph depth limit; bin ignored");
        data.m_limit = Layout::Search::EMPTY;
        data.m_stack.pop_back();
        return;
    }
    if (VL_UNLIKELY(ignored)) {
        data.m_stack.pop_back();
        return;
    }
    Bin bin{};
    bin.kind = kind;
    bin.namep = namep;
    bin.filep = filep;
    bin.line = line;
    bin.col = col;
    bin.iffIndex = iffIndex;
    data.m_selected.push_back({bin, std::move(data.m_stack.back())});
    data.m_stack.pop_back();
}

void VlCoverCrossDyn::finalizeBins() {
    Layout& data = *m_layoutp;
    Layout::Mask excluded(data.m_words, 0);
    for (const Layout::Selected& bin : data.m_selected) {
        if (bin.m_info.kind == VlCovBinKind::KIND_NORMAL) continue;
        for (uint32_t word = 0; word < data.m_words; ++word) excluded[word] |= bin.m_mask[word];
    }
    for (Layout::Selected& bin : data.m_selected) {
        if (bin.m_info.kind != VlCovBinKind::KIND_NORMAL) continue;
        for (uint32_t word = 0; word < data.m_words; ++word) bin.m_mask[word] &= ~excluded[word];
    }
    data.m_selected.erase(std::remove_if(data.m_selected.begin(), data.m_selected.end(),
                                         [](const Layout::Selected& bin) {
                                             return std::all_of(
                                                 bin.m_mask.begin(), bin.m_mask.end(),
                                                 [](uint64_t word) { return !word; });
                                         }),
                          data.m_selected.end());
    if (data.m_selected.empty()) return;
    Layout::Mask occupied(data.m_words, 0);
    uint64_t binWords = 0;
    for (const Layout::Selected& bin : data.m_selected) {
        for (uint32_t word = 0; word < data.m_words; ++word) {
            occupied[word] |= bin.m_mask[word];
            if (bin.m_mask[word]) ++binWords;
        }
    }
    // Selection masks have no bits past m_tuples, so this counts the automatic bins.
    uint32_t autoBins = data.m_tuples;
    for (const uint64_t word : occupied) autoBins -= VL_COUNTONES_Q(word);
    data.m_autoBins.resize(autoBins);
    data.m_bins.resize(data.m_selected.size());
    data.m_hitWords.resize(data.m_words);
    data.m_binWords.resize(binWords);
    data.m_selections.resize(data.m_selected.size() * data.m_words);
    data.m_explicitData = {{data.m_bins.data(), data.m_bins.size()},
                           data.m_hitWords.data(),
                           {data.m_autoBins.data(), data.m_autoBins.size()},
                           {data.m_binWords.data(), data.m_binWords.size()},
                           data.m_selections.data()};
    bindStorage(data.m_dimensions.data(), data.m_counts.data(), &data.m_explicitData);
    for (const Layout::Selected& bin : data.m_selected) {
        addBinImpl(bin.m_info.kind, bin.m_mask.data(), data.m_words, bin.m_info.namep,
                   bin.m_info.filep, bin.m_info.line, bin.m_info.col, bin.m_info.iffIndex);
    }
    VlCoverCross::finalizeBins();
    data.m_selected.clear();
    data.m_stack.clear();
}

//=============================================================================
// VlCovergroupInst

// IEEE 1800-2023 19.11: coverage is the weighted average of the contributions; with a zero
// denominator it is 0.0, or 100.0 when the covergroup's weight is zero
static double _vl_cov_calculate(double weighted, double weights, int32_t weight) VL_PURE {
    if (weights == 0.0) return weight ? 0.0 : 100.0;
    return weighted / weights;
}

// IEEE 1800-2023 19.7: a weight shall be non-negative.  A negative constant is rejected when
// verilating; a weight that is negative only at run time is reported as it is loaded, and
// counts as zero, so that coverage stays within 0..100.
static int32_t _vl_cov_load_weight(const char* optionp, IData value,
                                   VlFileLineDebug fileline) VL_MT_SAFE {
    const int32_t weight = static_cast<int32_t>(value);
    if (VL_LIKELY(weight >= 0)) return weight;
    const char* filep = "";  // VlFileLineDebug keeps the location only under VL_DEBUG
    int line = 0;
#ifdef VL_DEBUG
    filep = fileline.filename();
    line = fileline.lineno();
#else
    static_cast<void>(fileline);
#endif
    const std::string where = filep && filep[0]
                                  ? std::string{filep} + ":" + std::to_string(line) + ": "
                                  : std::string{};
    VL_PRINTF_MT("%%Error: %sCoverage option '%s' is set to negative value '%d';"
                 " weights must be non-negative (IEEE 1800-2023 19.7)\n",
                 where.c_str(), optionp, static_cast<int>(weight));
    VL_STOP_MT(filep, line, "");
    return 0;
}

void VlCoverpointIf::weight(uint32_t value, VlFileLineDebug fileline) {
    m_weight = _vl_cov_load_weight("option.weight", value, fileline);
}

void VlCoverpointIf::lendWeight(const IData* weightp, VlFileLineDebug fileline) {
    m_weightp = weightp;
    m_fileline = fileline;
    loadWeight();
}

void VlCoverpointIf::unlendWeight() {
    if (!m_weightp) return;
    loadWeight();
    m_weightp = nullptr;
}

void VlCoverpointIf::loadWeight() const {
    if (!m_weightp || *m_weightp == m_loadedWeight) return;
    m_loadedWeight = *m_weightp;
    m_weight = _vl_cov_load_weight("option.weight", m_loadedWeight, m_fileline);
}

double VlCoverpointIf::coverage() const {
    double covered = 0.0;
    double total = 0.0;
    coverageParts(covered, total);
    loadWeight();
    return _vl_cov_calculate(100.0 * covered, total, m_weight);
}

VlCoverCrossDyn* VlCovergroupInst::addCrossDyn() {
    VlCoverCrossDyn* const cxp = new VlCoverCrossDyn{};
    m_items.emplace_back(cxp);
    return cxp;
}

void VlCovergroupInst::loadWeight() {
    // Only a new value, so that each negative value is reported once
    if (!m_weightp || *m_weightp == m_loadedWeight) return;
    m_loadedWeight = *m_weightp;
    m_weight = _vl_cov_load_weight("option.weight", m_loadedWeight, m_fileline);
}

std::pair<double, double> VlCovergroupInst::coverageSums() const {
    double weighted = 0.0;
    double weights = 0.0;
    for (const auto& itemp : m_items) {
        double covered = 0.0;
        double total = 0.0;
        itemp->coverageParts(covered, total);
        if (total == 0.0) continue;  // No bins: excluded from both sums
        weighted += itemp->weight() * (covered / total);
        weights += itemp->weight();
    }
    return {100.0 * weighted, weights};
}

double VlCovergroupInst::coverage() {
    loadWeight();
    const std::pair<double, double> sums = coverageSums();
    return _vl_cov_calculate(sums.first, sums.second, m_weight);
}

void VlCovergroupInst::mergeInto(VlCovMergedItems& items) const {
    for (const auto& itemp : m_items) itemp->mergeInto(items);
}

double VlCovergroupInst::mergedCoverage(const VlCoverpointIf* itemp) const {
    return m_typep->mergedCoverage(itemp->hier());
}

//=============================================================================
// VlCovMergedItem / VlCovMergedItems

// Call 'f' with the values that sorted maps 'a' and 'b' have for each key of either, or nullptr
// for a map without the key, so as with those of the maps merged, without merging them
template <typename T_Map, typename T_Func>
static void _vl_cov_union_walk(const T_Map& a, const T_Map& b, T_Func f) {
    auto ait = a.cbegin();
    auto bit = b.cbegin();
    while (ait != a.cend() || bit != b.cend()) {
        if (bit == b.cend() || (ait != a.cend() && ait->first < bit->first)) {
            f(&ait->second, nullptr);
            ++ait;
        } else if (ait == a.cend() || bit->first < ait->first) {
            f(nullptr, &bit->second);
            ++bit;
        } else {
            f(&ait->second, &bit->second);
            ++ait;
            ++bit;
        }
    }
}

void VlCovMergedItem::coverageParts(double& covered, double& total) const {
    uint64_t numCovered = 0;
    for (const auto& it : m_counts) {
        if (it.second >= m_atLeast) ++numCovered;
    }
    covered = static_cast<double>(numCovered);
    total = static_cast<double>(m_counts.size());
}

void VlCovMergedItem::coverageParts(const VlCovMergedItem& other, double& covered,
                                    double& total) const {
    // As merged: a bin is covered once its counts sum to the larger option.at_least
    const uint32_t atLeast = std::max(m_atLeast, other.m_atLeast);
    uint64_t numCovered = 0;
    uint64_t numTotal = 0;
    _vl_cov_union_walk(m_counts, other.m_counts, [&](const uint64_t* ap, const uint64_t* bp) {
        if ((ap ? *ap : 0) + (bp ? *bp : 0) >= atLeast) ++numCovered;
        ++numTotal;
    });
    covered = static_cast<double>(numCovered);
    total = static_cast<double>(numTotal);
}

std::pair<double, double> VlCovMergedItems::coverageSums(const VlCovMergedItems& other) const {
    double weighted = 0.0;
    double weights = 0.0;
    const auto sumItem = [&](const VlCovMergedItem* ap, const VlCovMergedItem* bp) {
        double covered = 0.0;
        double total = 0.0;
        const VlCovMergedItem& itemr = ap ? *ap : *bp;
        if (ap && bp) {
            ap->coverageParts(*bp, covered, total);
        } else {
            itemr.coverageParts(covered, total);
        }
        if (total == 0.0) return;  // No bins: excluded from both sums
        weighted += itemr.typeWeight() * (covered / total);
        weights += itemr.typeWeight();
    };
    _vl_cov_union_walk(m_items, other.m_items, sumItem);
    return {100.0 * weighted, weights};
}

double VlCovMergedItems::coverage(const std::string& name, const VlCovMergedItems& other) const {
    const auto it = m_items.find(name);
    assert(it != m_items.end());
    const VlCovMergedItem& item = it->second;
    const auto otherIt = other.m_items.find(name);
    double covered = 0.0;
    double total = 0.0;
    if (otherIt == other.m_items.end()) {
        item.coverageParts(covered, total);
    } else {
        item.coverageParts(otherIt->second, covered, total);
    }
    return _vl_cov_calculate(100.0 * covered, total, item.typeWeight());
}

//=============================================================================
// VlCovergroupType / VlCovRegistry

VlCovergroupInst* VlCovergroupType::newInstance(bool mayMerge) {
    // Once set, kept: the bins of the instances that die from now on are kept
    m_mayMerge = m_mayMerge || mayMerge;
    VlCovergroupInst* const instp = new VlCovergroupInst{this, m_nextInstId++};
    m_insts.emplace_back(instp);
#if !VM_COVERAGE
    instp->m_slot = static_cast<uint32_t>(m_insts.size() - 1);
#endif
    ++m_createdInsts;
    return instp;
}

void VlCovergroupType::foldResidue(VlCovergroupInst* instp) {
    // Merged type coverage needs the dead instance's bins themselves
    if (m_mayMerge) instp->mergeInto(m_mergedRetired);
    const std::pair<double, double> sums = instp->coverageSums();
    // Nothing coverable: excluded from both sums, so it moves neither the mean
    // nor the denominator.  Never-sampled is different: it has bins, none hit,
    // and folds as 0%.
    if (sums.second == 0.0) return;
    // The same weighted average of the items as get_inst_coverage(), so that a live
    // instance and the same instance one delta after death never disagree.  With the
    // weight last loaded: the object that lent option.weight is gone, and nothing may
    // be reported here, as this can run after ~VerilatedContext (see ~VlCovRegistry).
    const int32_t weight = instp->weight();
    m_retired.sumCoverage += weight * (sums.first / sums.second);
    m_retired.sumWeight += weight;
    ++m_retired.count;
}

// Runs when the last handle to instp drops, possibly after ~VlCovRegistry, on a
// type teardown leaked to keep this valid (see ~VlCovRegistry).  That late case
// needs no special handling: the leaked type is self-consistent.
void VlCovergroupType::retire(VlCovergroupInst* instp) {
    foldResidue(instp);  // Before unlink: reads instp's items, freed below

#if VM_COVERAGE
    // registerBins() gave the coverage database raw &m_counts[i], read at
    // write() time.  Keep the node alive, marked dead so it counts as neither
    // live nor residue.  Freeing here needs the coverage-writer rework.
    instp->m_retained = true;
#else
    // Move out first, so the node destructs at end of scope with m_insts
    // already consistent rather than mid-swap.
    const uint32_t slot = instp->m_slot;
    const std::unique_ptr<VlCovergroupInst> dying = std::move(m_insts[slot]);
    if (slot != m_insts.size() - 1) {
        m_insts[slot] = std::move(m_insts.back());
        m_insts[slot]->m_slot = slot;  // Moved node's slot is now stale
    }
    m_insts.pop_back();
#endif
}

uint32_t VlCovergroupType::liveInstanceCount() const {
    uint32_t live = 0;
    // Under VM_COVERAGE m_insts also holds retained (dead) nodes; otherwise
    // retained() is never set and this equals m_insts.size().
    for (const auto& instp : m_insts) {
        if (!instp->retained()) ++live;
    }
    return live;
}

bool VlCovergroupType::anyAttached() const {
    for (const auto& instp : m_insts) {
        if (instp->m_attachCount > 0) return true;
    }
    return false;
}

VlCovMergedItems VlCovergroupType::mergeLive() const {
    VlCovMergedItems live;
    for (const auto& instp : m_insts) {
        if (!instp->retained()) instp->mergeInto(live);  // Retained: in m_mergedRetired
    }
    return live;
}

double VlCovergroupType::coverage(IData typeWeight, bool mergeInstances,
                                  VlFileLineDebug fileline) {
    if (typeWeight != m_loadedTypeWeight) {  // Only a new value, as in loadWeight()
        m_loadedTypeWeight = typeWeight;
        m_typeWeight = _vl_cov_load_weight("type_option.weight", typeWeight, fileline);
    }
    if (mergeInstances) {
        // The union of the bins of every instance, including those that have died, kept in
        // m_mergedRetired, so merged with the live ones' as read, not copied
        const std::pair<double, double> sums = mergeLive().coverageSums(m_mergedRetired);
        return _vl_cov_calculate(sums.first, sums.second, m_typeWeight);
    }
    // Instances that have died still count: their contribution is the residue
    double sumCoverage = m_retired.sumCoverage;
    double sumWeight = m_retired.sumWeight;
    for (const auto& instp : m_insts) {
        if (instp->retained()) continue;  // Already folded into the residue
        instp->loadWeight();
        const std::pair<double, double> sums = instp->coverageSums();
        if (sums.second == 0.0) continue;  // A covergroup without coverage does not contribute
        sumCoverage += instp->weight() * (sums.first / sums.second);
        sumWeight += instp->weight();
    }
    return _vl_cov_calculate(sumCoverage, sumWeight, m_typeWeight);
}

double VlCovergroupType::mergedCoverage(const std::string& name) const {
    // Only that item of each live instance, not all of them as mergeLive(); those of the
    // instances that have died are in m_mergedRetired
    VlCovMergedItems live;
    for (const auto& instp : m_insts) {
        if (instp->retained()) continue;
        for (const auto& itemp : instp->m_items) {
            if (itemp->hier() == name) itemp->mergeInto(live);
        }
    }
    return live.coverage(name, m_mergedRetired);
}

double VlCovergroupType::retiredCoverage() const {
    if (m_retired.count == 0 || m_retired.sumWeight == 0.0) return -1.0;
    return m_retired.sumCoverage / m_retired.sumWeight;
}

// Defined here, not in verilated.cpp, so that the registry costs nothing in a model with no
// covergroups: this file is linked only when covergroups are used (or --coverage is on).
// Mirrors VerilatedContext::coveragep(), which lives in verilated_cov.cpp for the same reason.
VlCovRegistry* VerilatedContext::covergroupRegistryp() VL_MT_SAFE {
    static VerilatedMutex s_mutex;
    // cppcheck-suppress identicalInnerCondition
    if (VL_UNLIKELY(!m_covergroupsp)) {
        const VerilatedLockGuard lock{s_mutex};
        // cppcheck-suppress identicalInnerCondition
        if (VL_LIKELY(!m_covergroupsp)) {  // LCOV_EXCL_LINE // Not redundant, prevents race
            m_covergroupsp.reset(new VlCovRegistry{});
        }
    }
    return static_cast<VlCovRegistry*>(m_covergroupsp.get());
}

VlCovergroupType* VlCovRegistry::findOrCreateType(const char* typeName) {
    VlCovergroupType*& typep = m_byName[typeName];
    if (!typep) {  // First use of this type
        m_types.emplace_back(new VlCovergroupType{});
        typep = m_types.back().get();
    }
    return typep;
}

VlCovergroupInst* VlCovRegistry::newCovergroupInst(const char* typeName, bool mayMerge) {
    return findOrCreateType(typeName)->newInstance(mayMerge);
}

double VlCovRegistry::typeCoverage(const char* typeName, IData typeWeight, bool mergeInstances,
                                   VlFileLineDebug fileline) {
    // Also for a type never instantiated, whose node then remembers type_option.weight
    return findOrCreateType(typeName)->coverage(typeWeight, mergeInstances, fileline);
}

// A covergroup object can outlive the registry: models must be destroyed before
// their context, and a user who gets that backwards drops covergroup handles
// after ~VerilatedContext.  Those handle destructors call attachDec(), which
// reads the instance node and its type -- so freeing the nodes here is itself
// what would make the wrong ordering a use-after-free, and a "retirement
// disarmed" flag could not help.  Instead, leak any type that still has an
// attached node, keeping the type, its nodes and their items valid; the late
// retire() then frees the nodes itself, so only the type object leaks.
VlCovRegistry::~VlCovRegistry() {
    for (auto& typep : m_types) {
        // Normally nothing is still attached; if something is, the model
        // outlived its context and those handles still reach this type.
        if (VL_UNLIKELY(typep->anyAttached())) {
            VlCovergroupType* const leakedp = typep.release();
            static_cast<void>(leakedp);  // Deliberate leak
        }
    }
}

VlCovergroupType* VlCovRegistry::findType(const char* typeName) const {
    const auto it = m_byName.find(typeName);
    return it == m_byName.end() ? nullptr : it->second;
}

uint32_t VlCovRegistry::liveInstanceCount() const {
    uint32_t total = 0;
    for (const auto& typep : m_types) total += typep->liveInstanceCount();
    return total;
}

uint32_t VlCovRegistry::createdInstanceCount() const {
    uint32_t total = 0;
    for (const auto& typep : m_types) total += typep->createdInstanceCount();
    return total;
}

uint32_t VlCovRegistry::liveInstanceCount(const char* typeName) const {
    const VlCovergroupType* const typep = findType(typeName);
    return typep ? typep->liveInstanceCount() : 0;
}

uint32_t VlCovRegistry::createdInstanceCount(const char* typeName) const {
    const VlCovergroupType* const typep = findType(typeName);
    return typep ? typep->createdInstanceCount() : 0;
}

uint32_t VlCovRegistry::retiredInstanceCount(const char* typeName) const {
    const VlCovergroupType* const typep = findType(typeName);
    return typep ? typep->retiredInstanceCount() : 0;
}

double VlCovRegistry::retiredCoverage(const char* typeName) const {
    const VlCovergroupType* const typep = findType(typeName);
    return typep ? typep->retiredCoverage() : -1.0;
}
