// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Generic container types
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

#ifndef VERILATOR_V3CONTAINER_H_
#define VERILATOR_V3CONTAINER_H_

#include "config_build.h"
#include "verilatedos.h"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <vector>

//============================================================================

// Similar to std::set, but ordered based on call order to emplace.  Used
// when insertion order is desired (e.g. std::vector), but duplicates need removal.
// Keys may not be modified.  (If needed in future, m_set could contain vector positions.)
template <typename T_Key>
class VInsertionSet final {
    std::vector<T_Key> m_keys;  // Elements by insertion order
    std::unordered_set<T_Key> m_keySet;  // Elements by key
public:
    // METHODS
    bool insert(const T_Key& key) {
        // Returns if did insertion (second pair argument of traditional emplace)
        const auto itFoundPair = m_keySet.insert(key);
        if (itFoundPair.second) m_keys.push_back(key);
        return itFoundPair.second;
    }
    template <typename T>
    void insert(T begin, const T end) {
        static_assert(std::is_same<typename std::iterator_traits<T>::value_type, T_Key>::value,
                      "T must be an iterator with value type T_Key");
        while (begin != end) {
            if (m_keySet.insert(*begin).second) m_keys.push_back(*begin);
            ++begin;
        }
    }
    void clear() {
        m_keys.clear();
        m_keySet.clear();
    }

    // ACCESSORS
    bool empty() const { return m_keys.empty(); }
    size_t size() const { return m_keys.size(); }
    bool exists(const T_Key& key) const { return m_keySet.find(key) != m_keySet.end(); }

    // ITERATORS
    using const_iterator = typename std::vector<T_Key>::const_iterator;
    const_iterator begin() const { return m_keys.begin(); }
    const_iterator end() const { return m_keys.end(); }
};

//============================================================================
// VInsertionMap: Not currently needed; prototype code exists, just ask.
// Similar to std::map, but ordered based on call order to emplace.  Used
// when insertion order is desired (e.g. std::vector), but duplicates need removal.
// Values may be modified.

//============================================================================

// Set of values, stored as sorted, disjoint, and non-adjacent [lo, hi) intervals
template <typename T_Key>
class VIntervalSet final {
public:
    // TYPES
    // The values in [m_lo, m_hi)
    struct Interval final {
        T_Key m_lo;  // First value
        T_Key m_hi;  // One past the last value
        bool operator==(const Interval& that) const {
            return m_lo == that.m_lo && m_hi == that.m_hi;
        }
    };

private:
    // STATE
    std::vector<Interval> m_intervals;  // The intervals

public:
    // CONSTRUCTORS
    VIntervalSet() = default;
    // The values in [lo, hi)
    VIntervalSet(T_Key lo, T_Key hi) {
        if (lo < hi) m_intervals.push_back({lo, hi});
    }

    // METHODS
    // Add the given values
    void add(const VIntervalSet& that) {
        const size_t mid = m_intervals.size();
        m_intervals.insert(m_intervals.end(), that.m_intervals.begin(), that.m_intervals.end());
        if (m_intervals.size() <= 1) return;
        std::inplace_merge(m_intervals.begin(), m_intervals.begin() + mid, m_intervals.end(),
                           [](const Interval& a, const Interval& b) { return a.m_lo < b.m_lo; });
        // Merge overlapping or touching intervals, in place
        size_t last = 0;  // Index of the last merged interval
        for (size_t i = 1; i < m_intervals.size(); ++i) {
            if (m_intervals[last].m_hi >= m_intervals[i].m_lo) {
                m_intervals[last].m_hi = std::max(m_intervals[last].m_hi, m_intervals[i].m_hi);
            } else {
                m_intervals[++last] = m_intervals[i];
            }
        }
        m_intervals.resize(last + 1);
    }
    // The values in this set, but not in the given set
    VIntervalSet minus(const VIntervalSet& that) const {
        VIntervalSet result;
        auto thatIt = that.m_intervals.begin();
        for (const Interval& interval : m_intervals) {
            T_Key lo = interval.m_lo;
            const T_Key hi = interval.m_hi;
            // Skip intervals of 'that' wholly below this one
            while (thatIt != that.m_intervals.end() && thatIt->m_hi <= lo) ++thatIt;
            // Keep the parts not covered by intervals of 'that'
            for (auto it = thatIt; it != that.m_intervals.end() && it->m_lo < hi; ++it) {
                if (it->m_lo > lo) result.m_intervals.push_back({lo, it->m_lo});
                lo = it->m_hi;
            }
            if (lo < hi) result.m_intervals.push_back({lo, hi});
        }
        return result;
    }

    // ACCESSORS
    bool empty() const { return m_intervals.empty(); }
    bool operator==(const VIntervalSet& that) const { return m_intervals == that.m_intervals; }

    // ITERATORS
    // The intervals, in ascending order
    using const_iterator = typename std::vector<Interval>::const_iterator;
    const_iterator begin() const { return m_intervals.begin(); }
    const_iterator end() const { return m_intervals.end(); }
};

#endif  // Guard
