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
/// \brief Verilated functional-coverage collection runtime
///
/// VlCoverpoint owns per-instance bin-count storage for one coverpoint,
/// computes coverage, builds bin names on demand, and registers bins with the
/// coverage database.  It implements the VlCoverpointIf read interface.
///
/// Generated covergroup code holds one VlCoverpoint per coverpoint, configures
/// it in the constructor (init + add*Namer), increments bins from sample(),
/// and registers via registerBins().
///
/// Collection and coverage queries are always available; only registerBins(),
/// which publishes bin counters to the coverage database, requires VM_COVERAGE.
///
//=============================================================================

#ifndef VERILATOR_VERILATED_COVERGROUP_H_
#define VERILATOR_VERILATED_COVERGROUP_H_

#include "verilatedos.h"

#include "verilated.h"
#include "verilated_cov_model.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <initializer_list>
#include <map>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

class VerilatedCovContext;

// How a namer builds the names of the bins it covers.
enum class VlCovBinNaming : uint8_t {
    Single,  // "<name>"      one bin
    Array,  // "<name>[i]"   bins b[N] value array
    Numbered,  // "<name>_<i>" automatic bins of a coverpoint without bins
    Values,  // "<name>[v]"   bins b[] with a 'with' filter, a bin per value v
};

// How the bins of a 'with' filter (IEEE 1800-2023 19.5.1.1) hold the values it keeps
enum class VlCovBinGrouping : uint8_t {
    Single,  // bins b = ...: one bin
    Values,  // bins b[] = ...: a bin for each value, in value order
    Fixed,  // bins b[N] = ...: distributed over N bins, as a sized array's
};

// Specifies the naming scheme for a range of bins, allowing the
// specific name to be computed on-demand.
// All name strings are borrowed literals from the generated code.
class VlCovNamer final {
    // MEMBERS
    VlCovBinKind m_set;  // which set the bins belong to
    uint32_t m_count;  // bins this namer covers (1 for Single)
    uint32_t m_base;  // first bin index (declaration order), assigned on append
    VlCovBinNaming m_naming;  // how bin names are built
    const char* m_name;  // bin name (Single) or array base name (Array)
    const char* m_file;  // declaration file
    int m_line;  // declaration line
    int m_col;  // declaration column

public:
    // CONSTRUCTORS
    VlCovNamer(VlCovBinKind set, uint32_t count, uint32_t base, VlCovBinNaming naming,
               const char* name, const char* file, int line, int col)
        : m_set{set}
        , m_count{count}
        , m_base{base}
        , m_naming{naming}
        , m_name{name}
        , m_file{file}
        , m_line{line}
        , m_col{col} {}

    // METHODS
    VlCovBinKind set() const { return m_set; }
    uint32_t count() const { return m_count; }
    uint32_t base() const { return m_base; }
    VlCovBinNaming naming() const { return m_naming; }
    const char* name() const { return m_name; }
    const char* file() const { return m_file; }
    int line() const { return m_line; }
    int col() const { return m_col; }
};

//=============================================================================
// VlCoverpoint
/// Per-instance coverpoint runtime.  Bins are stored in declaration order; a
/// bin's set/name come from the owning namer.  coverage() is computed on demand
/// by scanning bin counts, keeping the sample() hot path a plain counter bump.

// Base coverpoint runtime (read side + collection logic, no hit-list storage).
// VlCoverpointT<MaxHits> adds the inline hit-list array and the incrementBin write
// path; the cross holds VlCoverpoint* and reads via hitCount()/hitList().
class VlCoverpoint VL_NOT_FINAL : public VlCoverpointIf {
    struct ValueData;
    std::unique_ptr<ValueData> m_valuesp;  // Optional value metadata and exclusion state
    // A transition sequence matched from a table of its values (see transitionAdd())
    struct Transition final {
        uint32_t m_words;  // Words of each value
        std::vector<EData> m_values;  // Each item's values, ascending, item after item
        std::vector<uint32_t> m_ends;  // Number of values to each item's end
        std::vector<uint32_t> m_active;  // Lengths of the partial matches the samples end with
        std::vector<uint32_t> m_next;  // m_active for the next sample, being computed
        explicit Transition(uint32_t words)
            : m_words{words} {}
        bool matches(uint32_t item, WDataAnyInP valuep) const;  // Whether item 'item' holds it
    };
    std::vector<Transition> m_transitions;  // In transitionAdd() order
    bool transitionSampleWAny(uint32_t seq, WDataAnyInP valuep);
    friend class VlCoverCrossDyn;

protected:
    // MEMBERS (protected so VlCoverpointT::incrementBin can update them)
    uint32_t m_atLeast = 1;  // option.at_least (coverpoint-wide)
    uint32_t m_total = 0;  // bins across all sets
    uint32_t m_normal = 0;  // Normal bins (coverage denominator)
    uint32_t m_nextBase = 0;  // running append cursor
    std::vector<uint32_t> m_counts;  // [m_total], one per bin
    std::vector<VlCovNamer> m_namers;  // appended in declaration order
    // [m_total] full bin idx -> cross idx (Normal-only), -1 otherwise.  The only
    // signed index here: -1 marks a non-Normal bin, which incrementBin filters on.
    std::vector<int> m_crossIdx;
    // [m_normal] inverse of m_crossIdx: cross idx -> full bin idx, appended in cross-index order
    std::vector<uint32_t> m_crossToBin;
    uint32_t m_hitCount = 0;  // entries valid in the hit list this sample

    // PROTECTED METHODS
    // Normal bin: VlCoverpointT::incrementBin(), for the bins sizedSample() finds
    virtual void incrementNormalBin(uint32_t i) = 0;

private:
    // PRIVATE METHODS
    const VlCovNamer& namerFor(uint32_t i) const;  // obtain the bin-specific name producer
    void addNamer(VlCovBinKind set, uint32_t count, VlCovBinNaming naming, const char* name,
                  const char* file, int line, int col);
    // Declared bin index of the i-th bin reported through VlCoverpointIf
    uint32_t reportedBin(uint32_t i) const;
    std::string declaredBinName(uint32_t bin) const;  // Name of a declared bin index
    bool liveBin(uint32_t bin) const;  // Normal bin keeps a value outside the exclusions
    // Count a sample, if enabled, in a bin of a sized array holding the value, unless it is
    // 'last', the bin found before; set 'last'
    void sizedHit(VlCovBinKind kind, uint32_t bin, bool enabled, uint32_t& last);

public:
    // CONSTRUCTORS
    VlCoverpoint();
    ~VlCoverpoint() override;

    // METHODS
    // ---- configuration (from generated constructor) ----
    void init(const char* hier, uint32_t atLeast, uint32_t nBins);
    void addSingleNamer(VlCovBinKind set, const char* name, const char* file, int line, int col) {
        addNamer(set, 1, VlCovBinNaming::Single, name, file, line, col);
    }
    void addArrayNamer(VlCovBinKind set, uint32_t count, const char* name, const char* file,
                       int line, int col) {
        addNamer(set, count, VlCovBinNaming::Array, name, file, line, col);
    }
    void addNumberedNamer(VlCovBinKind set, uint32_t count, const char* name, const char* file,
                          int line, int col) {
        addNamer(set, count, VlCovBinNaming::Numbered, name, file, line, col);
    }
    /// Register the bins in the coverage database, with what verilator_coverage needs to
    /// compute coverage (IEEE 1800-2023 19.11): option.at_least, and the weights of the
    /// coverpoint, itemWeight, and of its covergroup, groupWeight.  The weights are those of
    /// every instance, as the database merges the instances.
    void registerBins(VerilatedCovContext* covcontextp, const char* page, uint32_t itemWeight,
                      uint32_t groupWeight, bool mergeInstances);

    /// Wide APIs accept either contiguous words or a stride-2 plane without copying solely to
    /// change layout.  They never inspect bval.  Construction inputs (bin bounds and wildcard
    /// values/masks) use the compiler-provided planes, preserving their metadata semantics.
    /// Before calling stateless valueExcludedW() or sizedSampleW() on aval, the caller must
    /// reject a nonzero bval.  Transition sampling must still update its state for every sample.
    /// Wide outputs write only the supplied plane, so a stride-2 aval output leaves the adjacent
    /// bval unchanged.
    /// Configure construction-time value metadata for exclusions and cross selections.
    void valueType(uint32_t bits, bool isSigned);
    /// Describe bin values as {bin, low words, high words} entries, without enumerating them.
    void valueRanges(std::initializer_list<EData> entries);
    /// Describe runs of bins as {first bin, count, low words, span words, high words} entries:
    /// bin k of a run holds [low + k * (span + 1), low + k * (span + 1) + span], and its last
    /// bin extends to high.
    void valueRuns(std::initializer_list<EData> entries);
    /// Describe wildcard patterns as {bin, value words, mask words, low words, high words}.
    void valuePatterns(std::initializer_list<EData> entries);
    /// State exclusions do not remove values from these transition bins.
    void valueTransitions(std::initializer_list<uint32_t> bins);
    /// Apply exclusions and freeze the live Normal-bin index space used by crosses.
    void valueFinalize();
    /// Drop the per-bin values once every cross has been built; sampling needs only exclusions.
    void valueRelease();
    /// Test state exclusions independently of sampling-time iff guards.  For a four-state
    /// sample, the caller must skip this call when bval is nonzero, rather than passing aval.
    bool valueExcluded(QData value) const;
    bool valueExcludedW(WDataAnyInP valuep) const;
    /// Add the coverpoint values lo..hi of the next range list element of a sized array of
    /// bins, in declaration order.
    void sizedRange(QData lo, QData hi);
    void sizedRangeW(WDataAnyInP lop, WDataAnyInP hip);
    /// Distribute the values sizedRange() added over the bins of the sized array 'name[count]'
    /// (IEEE 1800-2023 19.5.1).  'positive' is false for a count below one, which is invalid.
    /// At most 'limit' bins may hold values.  Needs valueType(); bins append after those of
    /// init().
    void sizedFinish(VlCovBinKind kind, QData count, bool positive, uint32_t limit,
                     const char* name, const char* file, int line, int col);
    /// Declared bins [sizedFirst(), sizedEnd()) of the sized array 'sized', counted in
    /// sizedFinish() order, for cross selections.
    uint32_t sizedFirst(uint32_t sized) const;
    uint32_t sizedEnd(uint32_t sized) const;
    /// Begin the bins of a 'with' filter (IEEE 1800-2023 19.5.1.1), whose candidates are the
    /// values sizedRange() added, and whose bins then count as a sized array's.  At most
    /// 'limit' bins, or runs of values kept.
    void withBegin(VlCovBinGrouping grouping, uint32_t limit);
    /// Advance to the next run of candidates, withLo() to withHi(); false after the last, or
    /// once too many values are kept
    bool withNext();
    QData withLo() const;
    void withLoW(WDataAnyOutP valuep) const;
    QData withHi() const;
    void withHiW(WDataAnyOutP valuep) const;
    /// Keep the values lo..hi, in the order the filter kept them; false once too many are
    bool withRun(QData lo, QData hi);
    bool withRunW(WDataAnyInP lop, WDataAnyInP hip);
    /// Make the bins of the values kept, a sized array 'name[count]' for Fixed grouping (see
    /// sizedFinish())
    void withFinish(VlCovBinKind kind, QData count, bool positive, const char* name,
                    const char* file, int line, int col);
    // Add a transition sequence too long for generated matching, of values of 'words' words,
    // numbered from 0 in the order added, which transitionSample() matches from a table of
    // its values that transitionTable() gives.
    void transitionAdd(uint32_t words) { m_transitions.emplace_back(words); }
    // Append items to the transition sequence added last: each is its number of values, then
    // the values, ascending.
    void transitionTable(std::initializer_list<EData> items);

    // ---- hot path (from generated sample()) ----
    // Clear the hit list at the start of each sample() for a cross-fed coverpoint.
    void clearHitList() { m_hitCount = 0; }
    // Ignore/Illegal/Default: count only; never propagates to cross coverage.
    void recordHit(uint32_t i) { ++m_counts[i]; }
    /// Count a sample in the bins of the sized array 'sized' holding the value, once each,
    /// if 'enabled'.  True if a bin holds the value, enabled or not.  For a four-state sample,
    /// the caller must skip this call when bval is nonzero, rather than passing aval.
    bool sizedSample(uint32_t sized, QData value, bool enabled);
    bool sizedSampleW(uint32_t sized, WDataAnyInP valuep, bool enabled);
    // Sample a value into transition sequence 'seq'; true if it completes a match.  Matches
    // may overlap, and each counts (IEEE 1800-2023 19.5.2).  Costs, per partial match the
    // samples end with, a binary search of the values of its next item.  Partial matches
    // number at most one per item, and more than a few only for a sequence whose beginning
    // recurs in it, as in a periodic one.  Unknown four-state transition samples are not yet
    // supported.  When adding support, update sampling to inspect bval and break partial
    // matches that rely on known values.
    bool transitionSample(uint32_t seq, QData value);
    bool transitionSampleW(uint32_t seq, WXDataInP<> valuep) {
        return transitionSampleWAny(seq, valuep);
    }
    bool transitionSampleW(uint32_t seq, WXDataInP<2> valuep) {
        return transitionSampleWAny(seq, valuep);
    }
    // incrementBin (Normal bin: count + hit-list append) lives in VlCoverpointT<MaxHits>,
    // where MaxHits is the gen-time max per-sample bin overlap.

    // ---- cross support (read by VlCoverCross) ----
    uint32_t hitCount() const { return m_hitCount; }
    virtual const uint32_t* hitList() const = 0;  // provided by VlCoverpointT
    uint32_t normalBinCount() const { return m_normal; }  // cross dimension size (Normal bins)
    std::string normalBinName(uint32_t crossIdx) const;  // name of the crossIdx-th Normal bin

    // ---- VlCoverpointIf ----
    /// Bins removed for having no value (IEEE 1800-2023 19.11.1) are not reported.
    uint32_t binCount() const override;
    std::string binName(uint32_t i) const override;
    // Deliberately not on VlCoverpointIf: only coverage-database registration needs it.
    VlCovBinKind binKind(uint32_t i) const { return namerFor(reportedBin(i)).set(); }
    void coverageParts(double& covered, double& total) const override {
        // Count Normal bins that reached option.at_least on demand, so the hot
        // path (incrementBin) stays a plain counter bump.
        uint32_t numCovered = 0;
        for (const uint32_t bin : m_crossToBin) {
            if (m_counts[bin] >= m_atLeast) ++numCovered;
        }
        covered = numCovered;
        total = m_normal;
    }
    void mergeInto(VlCovMergedItems& items) const override;
};

//=============================================================================
// VlCoverpointT
/// Concrete coverpoint with an inline hit-list array sized to MaxHits -- the
/// gen-time maximum number of Normal bins one sample value can match (1 for the
/// common non-overlapping case).  The bound is a compile-time constant, so for
/// MaxHits == 1 incrementBin collapses to a single store.  Generated code holds
/// the coverpoint as VlCoverpointT<K> and calls incrementBin via the concrete
/// type; the cross reads it polymorphically through VlCoverpoint*.

template <uint32_t MaxHits>
class VlCoverpointT final : public VlCoverpoint {
    // MEMBERS
    uint32_t m_hits[MaxHits];  // cross indices of Normal bins hit this sample

public:
    // CONSTRUCTORS
    VlCoverpointT() = default;

    // METHODS
    // Normal bin: bump count and append the bin's cross index to the hit list.
    // m_hitCount can never exceed MaxHits (the gen-time overlap bound), so no hit
    // is ever dropped; the bound check is a compile-time-folded safety net.
    void incrementBin(uint32_t i) {
        ++m_counts[i];
        // m_crossIdx is signed only to carry the -1 "not a Normal bin" marker;
        // the >= 0 test below is what makes every stored hit index unsigned-safe.
        const int cx = m_crossIdx[i];
        if (cx >= 0 && m_hitCount < MaxHits) m_hits[m_hitCount++] = static_cast<uint32_t>(cx);
    }
    const uint32_t* hitList() const override { return m_hits; }

protected:
    void incrementNormalBin(uint32_t i) override { incrementBin(i); }
};

//=============================================================================
// VlCoverCross
/// Per-instance cross runtime.  Holds flat uint32_t[] storage over the
/// Cartesian product of the feeding coverpoints' Normal bins.  Each sample()
/// walks only hit tuples, not the entire product.  Bin names are
/// built on demand for automatic bins; explicit bins select sets of tuples
/// and replace the corresponding automatic cross bins.  Explicit selections
/// are intersected with hit-tuple words once per sample.
/// VlCoverCrossT and VlCoverCrossDyn own their storage. This shared core does not allocate bin
/// storage, and its borrowed storage pointers remain valid for the instance.

class VlCoverCross VL_NOT_FINAL : public VlCoverpointIf {
protected:
    struct Dimension final {
        VlCoverpoint* cpp;  // Feeding coverpoint
        const uint32_t* hitsp;  // Hit list cached for Cartesian traversal
        uint32_t bins;  // Normal bin count
        uint32_t stride;  // Flat-index stride
    };
    struct Bin final {
        const uint64_t* selectionp;  // Slice of the cross's selection storage
        const char* namep;  // Explicit bin name
        const char* filep;  // Bin declaration file
        const uint32_t* wordIndicesp = nullptr;  // Slice of the packed selection-word indices
        int line;  // Bin declaration line
        int col;  // Bin declaration column
        VlCovBinKind kind = VlCovBinKind::KIND_NORMAL;  // Normal, ignore, or illegal bin
        uint32_t count = 0;  // Samples matching the selection and guard
        uint32_t numWords = 0;  // Number of nonzero selection-word indices
        uint32_t iffIndex = 0;  // Original guard index, including bins removed during finalization
    };
    struct Word final {
        uint64_t autoExcluded = 0;  // Tuples replaced by explicit bins
        uint64_t hitBits = 0;  // Selected hit tuples, cleared after each sample
        uint32_t touchedWord = 0;  // Flat word ID, stored by touched-list position
    };
    template <typename T>
    class View final {
        T* m_beginp;  // First element of the viewed slice
        T* m_endp;  // One past the last element of the viewed slice

    public:
        View(T* datap, uint64_t size)
            : m_beginp{datap}
            , m_endp{datap ? datap + size : nullptr} {}
        T& operator[](uint64_t i) const { return m_beginp[i]; }
        uint64_t size() const { return m_beginp == m_endp ? 0 : m_endp - m_beginp; }
        bool empty() const { return m_beginp == m_endp; }
        T* begin() const { return m_beginp; }
        T* end() const { return m_endp; }
    };
    struct Explicit final {
        View<Bin> bins;  // Explicit bins in declaration order
        Word* wordsp;  // Masks use flat word indices; touchedWord uses a dense prefix
        View<uint32_t> autoBins;  // Retained flat indices
        View<uint32_t> binWords;  // Nonzero selection words, grouped by bin
        uint64_t* selectionp;  // [bins.size() * ceil(m_numAutoBins / 64)]
        uint32_t numBins = 0;  // Bins configured by addBin()
        uint32_t normalBins = 0;  // Explicit bins contributing to coverage
        uint32_t minBinWords = 0;  // Minimum nonzero-word count across explicit bins
        uint32_t numTouchedWords = 0;  // Active prefix of wordsp[].touchedWord
    };

private:
    // MEMBERS
    const char* m_file = nullptr;  // Cross declaration file (registration metadata)
    int m_line = 0;  // Cross declaration line
    int m_col = 0;  // Cross declaration column
    uint32_t m_dims = 0;  // Number of feeding coverpoints
    // Cross bin indexes are unsigned, like the coverpoint bin indexes they are
    // built from.  init() fatals if the product would exceed UINT32_MAX, so every
    // index computed here provably fits.  That bound is far beyond anything
    // storable anyway: m_flatCountsp alone would need 16GB.
    uint32_t m_numAutoBins = 0;  // Product of per-dim Normal bin counts
    uint32_t m_atLeast = 1;  // option.at_least
    uint32_t m_numCovered = 0;  // Distinct bins hit >= m_atLeast (maintained incrementally)
    Dimension* m_dimensionsp = nullptr;  // [m_dims], owned by the concrete cross runtime
    uint32_t* m_flatCountsp = nullptr;  // [m_numAutoBins] Per-bin hit counts
    Explicit* m_explicitp = nullptr;  // Absent for automatic-only crosses

    // PRIVATE METHODS
    bool hasExplicitBins() const { return m_explicitp != nullptr; }
    template <bool T_Explicit, bool T_RecordHits = true>
    void iterateProduct(uint32_t dim, uint32_t baseIdx);
    void incrementAuto(uint32_t idx) {
        if (++m_flatCountsp[idx] == m_atLeast) ++m_numCovered;
    }
    void incrementBin(Bin& bin);
    template <bool T_RecordHits>
    void incrementTuple(uint32_t idx) {
        Explicit& data = *m_explicitp;
        const uint32_t wordIdx = idx / 64;
        Word& word = data.wordsp[wordIdx];
        if ((word.autoExcluded >> (idx % 64)) & 1U) {
            if (T_RecordHits) {
                if (!word.hitBits) { data.wordsp[data.numTouchedWords++].touchedWord = wordIdx; }
                word.hitBits |= uint64_t{1} << (idx % 64);
            }
            // Explicit selections consume automatic tuples independently of iff.
            return;
        }
        incrementAuto(idx);
    }
    template <bool T_ApplyIffs>
    void sampleSingleTuple(uint32_t idx, const bool* binIffsp);
    template <bool T_ApplyIffs, uint32_t T_Touched, bool T_Dense>
    void sampleBins(const bool* binIffsp);
    template <bool T_ApplyIffs, bool T_Dense>
    void sampleHitWords(const bool* binIffsp);
    uint32_t autoIndex(uint32_t i) const {
        return hasExplicitBins() ? m_explicitp->autoBins[i] : i;
    }
    std::string autoBinName(uint32_t flat) const;

protected:
    // CONSTRUCTORS
    VlCoverCross(uint32_t dims, uint32_t tuples)
        : m_dims{dims}
        , m_numAutoBins{tuples} {}
    void bindStorage(Dimension* dimensionsp, uint32_t* countsp, Explicit* explicitp = nullptr) {
        m_dimensionsp = dimensionsp;
        m_flatCountsp = countsp;
        m_explicitp = explicitp;
    }
    void shape(uint32_t dims, uint32_t tuples) {
        m_dims = dims;
        m_numAutoBins = tuples;
    }
    void addBinImpl(VlCovBinKind kind, const uint64_t* selectionp, uint32_t words,
                    const char* namep, const char* filep, int line, int col, uint32_t iffIndex);

public:
    VL_UNCOPYABLE(VlCoverCross);

    // METHODS
    // ---- configuration (from generated constructor, after coverpoints init'd) ----
    virtual void init(const char* hier, uint32_t atLeast, uint32_t dims, VlCoverpoint* const* cps,
                      const char* file, int line, int col);
    /// Add a cross bin using a verilation-time bitmap of selected Normal-bin tuples.
    void addBin(VlCovBinKind kind, std::initializer_list<uint64_t> selection, const char* namep,
                const char* filep, int line, int col);
    /// Retain only automatic cross bins not selected by any explicit bin.
    virtual void finalizeBins();
    /// Register the bins in the coverage database; see VlCoverpoint::registerBins().
    void registerBins(VerilatedCovContext* covcontextp, const char* page, uint32_t itemWeight,
                      uint32_t groupWeight, bool mergeInstances);

    // ---- hot path (from generated sample(), after all coverpoints sampled) ----
    /// Sample automatic and explicit bins, optionally applying per-bin iff guards.
    /// Reads the feeding coverpoints saved by init(), so the caller passes no coverpoints.
    void sample(const bool* binIffsp = nullptr);

    // ---- VlCoverpointIf ----
    // Explicit bins (including ignore/illegal) precede retained automatic bins.
    uint32_t binCount() const override {
        return hasExplicitBins()
                   ? static_cast<uint32_t>(m_explicitp->bins.size() + m_explicitp->autoBins.size())
                   : m_numAutoBins;
    }
    std::string binName(uint32_t i) const override;
    void coverageParts(double& covered, double& total) const override {
        total = hasExplicitBins() ? m_explicitp->normalBins + m_explicitp->autoBins.size()
                                  : m_numAutoBins;
        // With option.at_least 0, every bin is covered before any sample
        covered = m_atLeast ? m_numCovered : total;
    }
    void mergeInto(VlCovMergedItems& items) const override;
};

//=============================================================================
// VlCoverCrossT
/// Cross storage with verilation-time dimensions and bin capacities. All bin
/// data stays at the registry-owned object's address; no per-buffer allocations
/// or per-shape copies of the sampling algorithm are needed.

template <uint32_t Dims, uint32_t Tuples, uint32_t Bins, uint32_t AutoBins, uint64_t BinWords>
class VlCoverCrossT final : public VlCoverCross {
    static constexpr uint32_t WORDS = Tuples / 64 + (Tuples % 64 != 0);
    static_assert(Bins > 0, "Explicit cross storage requires bins");

    std::array<Dimension, Dims> m_dimensions;
    std::array<uint32_t, Tuples> m_counts{};
    std::array<Bin, Bins> m_bins;
    std::array<Word, WORDS> m_words{};
    std::array<uint32_t, AutoBins> m_autoBins;
    std::array<uint32_t, BinWords> m_binWords;
    std::array<uint64_t, static_cast<uint64_t>(Bins) * WORDS> m_selections;
    Explicit m_explicit;  // Explicit bins, referencing the bins array

public:
    VlCoverCrossT()
        : VlCoverCross{Dims, Tuples}
        , m_explicit{{m_bins.data(), Bins},
                     m_words.data(),
                     {m_autoBins.data(), AutoBins},
                     {m_binWords.data(), BinWords},
                     m_selections.data()} {
        bindStorage(m_dimensions.data(), m_counts.data(), &m_explicit);
    }
};

/// Automatic-only crosses omit every explicit-bin array and its bookkeeping.
template <uint32_t Dims, uint32_t Tuples>
class VlCoverCrossT<Dims, Tuples, 0, 0, 0> final : public VlCoverCross {
    std::array<Dimension, Dims> m_dimensions;
    std::array<uint32_t, Tuples> m_counts{};

public:
    VlCoverCrossT()
        : VlCoverCross{Dims, Tuples} {
        bindStorage(m_dimensions.data(), m_counts.data());
    }
};

// Construction-time cross layout over finalized coverpoints, sharing the sampling core.
class VlCoverCrossDyn final : public VlCoverCross {
    class Layout;
    std::unique_ptr<Layout> m_layoutp;  // Owned cross storage and construction-time selections

public:
    // CONSTRUCTORS
    VlCoverCrossDyn();
    ~VlCoverCrossDyn() override;

    // METHODS
    /// Initialize after all feeding coverpoints have finalized their live bins.
    void init(const char* hier, uint32_t atLeast, uint32_t dims, VlCoverpoint* const* cps,
              const char* file, int line, int col) override;
    /// Build cross-bin selections in postfix order.
    void selectAll();
    /// Start a binsof term over the live bins declared in [first, end) of dimension 'dim'.
    void selectDim(uint32_t dim, uint32_t first, uint32_t end, bool negated, bool intersect);
    /// These are bin bounds, not samples: generated value/mask metadata already represents X/Z.
    void selectRange(QData lo, QData hi);
    void selectRangeW(WDataAnyInP lop, WDataAnyInP hip);
    void selectDimEnd();
    void selectAnd();
    void selectOr();
    /// Select, of the bin tuples of the selection, those with enough value tuples for which a
    /// 'with' filter is true (IEEE 1800-2023 19.6.1.2): 'matches' of them, or all for 0 ('$');
    /// 'positive' is false for a count below one, which is invalid.  The filter is evaluated for
    /// the value tuples of each distinct choice of bins of the dimensions 'dims', until decided;
    /// with more value tuples than a filter may evaluate, the bin 'namep' is ignored.
    void withBegin(std::initializer_list<uint32_t> dims, QData matches, bool positive,
                   const char* namep, const char* filep, int line);
    /// Advance to the next value tuple to evaluate the filter for; false after the last
    bool withNext();
    /// The value of the dimension 'dim', one the filter reads, of the value tuple
    QData withValue(uint32_t dim) const;
    void withValueW(uint32_t dim, WDataAnyOutP valuep) const;
    /// Whether the filter is true for the value tuple
    void withTest(bool keep);
    /// Replace the selection with the bin tuples the filter selected
    void withEnd();
    // Save a selection without renumbering guards when empty bins are removed.
    void selectBin(VlCovBinKind kind, const char* namep, const char* filep, int line, int col,
                   uint32_t iffIndex);
    /// Apply cross exclusions and bind finalized storage to the sampling core.
    void finalizeBins() override;
};

class VlCovergroupType;

//=============================================================================
// VlCovergroupInst
/// One covergroup instance: owns the coverpoint/cross runtimes created by one
/// SV 'new'.  The generated class holds borrowed pointers to them, so the bins
/// outlive the SV object -- the coverage database registers raw count pointers
/// and reads them at write() time, long after the object may have been freed.
///
/// Attach-counted: every VlCovInstHandle bound here holds one count, and the
/// node is retired (see VlCovergroupType::retire) when the last one drops.

class VlCovergroupInst final {
    // MEMBERS
    // Coverpoint and cross runtimes of this instance; creation == declaration order
    std::vector<std::unique_ptr<VlCoverpointIf>> m_items;
    VlCovergroupType* const m_typep;  // Owning type; outlives this node
    const uint32_t m_instId;  // Stable identity across churn; NOT the slot
#if !VM_COVERAGE
    // Only retire()'s free path uses this; under VM_COVERAGE the node is never
    // unlinked, so the slot would be dead.  VlCovergroupType sets it.
    uint32_t m_slot = 0;  // Index into m_typep->m_insts; unlink-by-swap rewrites
#endif
    uint32_t m_attachCount = 1;  // SV handles bound here; 1 from construction
    // option.weight of the SV object that created this node, while that object
    // lives; borrowed through VlCovInstHandle::lendWeight().
    const IData* m_weightp = nullptr;
    IData m_loadedWeight = 1;  // Last option.weight loaded through m_weightp
    int32_t m_weight = 1;  // Weight in use, never negative; kept once the object is gone
    VlFileLineDebug m_fileline;  // Covergroup declaration, where a negative weight is reported
    bool m_retained = false;  // VM_COVERAGE: dead, but kept for registered count pointers

    // Reads m_items to fold the residue and merge an item; owns m_slot and m_retained.
    friend class VlCovergroupType;

public:
    // CONSTRUCTORS
    VlCovergroupInst(VlCovergroupType* typep, uint32_t instId)
        : m_typep{typep}
        , m_instId{instId} {}
    VL_UNCOPYABLE(VlCovergroupInst);

    // METHODS
    // ---- construction (from the generated covergroup constructor) ----
    template <uint32_t MaxHits>
    VlCoverpointT<MaxHits>* addCoverpoint() {
        VlCoverpointT<MaxHits>* const cpp = new VlCoverpointT<MaxHits>{};
        m_items.emplace_back(cpp);
        return cpp;  // borrowed by the generated class
    }
    template <uint32_t Dims, uint32_t Tuples, uint32_t Bins, uint32_t AutoBins, uint64_t BinWords>
    VlCoverCrossT<Dims, Tuples, Bins, AutoBins, BinWords>* addCross() {
        auto* const cxp = new VlCoverCrossT<Dims, Tuples, Bins, AutoBins, BinWords>{};
        m_items.emplace_back(cxp);
        return cxp;  // borrowed by the generated class
    }
    VlCoverCrossDyn* addCrossDyn();

    // ---- attach counting (from VlCovInstHandle) ----
    void attachInc() { ++m_attachCount; }
    // Drops one handle; true if it was the last and the caller must retire the
    // node.  Retiring is the caller's job because VlCovergroupType is incomplete
    // here, and because it frees 'this'.
    bool attachDec() { return --m_attachCount == 0; }

    // ---- instance weight (from VlCovInstHandle) ----
    void lendWeight(const IData* weightp, VlFileLineDebug fileline) {
        m_weightp = weightp;
        m_fileline = fileline;
        loadWeight();
    }
    // Cache each item weight before its generated covergroup owner is destroyed.
    void unlendItemWeights() {
        for (const auto& itemp : m_items) itemp->unlendWeight();
    }
    // The lending object is being destroyed.  Its members may already be gone, so
    // the weight is not read again; the last loaded value stays in effect.
    void unlendWeight(const IData* weightp) {
        if (m_weightp == weightp) m_weightp = nullptr;
    }
    /// Load option.weight from the lending object.  SV writes the member directly
    /// (assignments, ref and output arguments, $value$plusargs, ...), so this is
    /// where a new value is seen, and checked once: a negative weight is reported as
    /// an error, and counts as zero.
    void loadWeight();
    /// Weight of this instance in its type's coverage (option.weight, IEEE
    /// 1800-2023 19.11.3), as last loaded; never negative.
    int32_t weight() const { return m_weight; }

    // ---- introspection ----
    VlCovergroupType* typep() const { return m_typep; }
    uint32_t instId() const { return m_instId; }
    // True once retired but kept alive because the coverage database holds raw
    // pointers into this node's bin counts (VM_COVERAGE); see retire().
    bool retained() const { return m_retained; }
    /// IEEE 1800-2023 19.11 sums over the items whose coverage has a nonzero
    /// denominator: {the sum of each item's option.weight times its coverage
    /// (0..100), the sum of those weights}.
    std::pair<double, double> coverageSums() const;
    /// Merge the items into 'items', the covergroup type's items merged over the instances
    void mergeInto(VlCovMergedItems& items) const;
    /// Instance coverage, as returned by get_inst_coverage(), in 0..100.
    double coverage();
    /// Coverage of 'itemp', an item of this instance, with the instances of the type merged;
    /// see VlCovergroupType::mergedCoverage()
    double mergedCoverage(const VlCoverpointIf* itemp) const;
};

//=============================================================================
// VlCovRetiredAvg
/// Per-type residue: what survives an instance's death.  Fixed size, so it does
/// not grow with churn.  Each instance contributes with its option.weight.

struct VlCovRetiredAvg final {
    uint64_t count = 0;  // Retired instances that contributed (nonzero denominator)
    double sumCoverage = 0.0;  // Sigma of per-instance weight * coverage (0..100)
    double sumWeight = 0.0;  // Sigma of per-instance weight
};

//=============================================================================
// VlCovMergedItem
/// A coverpoint or cross merged over the instances of its covergroup type: the union of their
/// coverable bins, which share a bin when they share its name, with the counts summed (IEEE
/// 1800-2023 19.11.3, type_option.merge_instances true).

class VlCovMergedItem final {
    // MEMBERS
    uint32_t m_atLeast = 0;  // The largest option.at_least of the instances
    int32_t m_typeWeight = 1;  // Its type_option.weight
    std::map<std::string, uint64_t> m_counts;  // Coverable bin name -> count, summed

public:
    // METHODS
    /// Merge the options of an instance: a merged bin is covered once hit the largest
    /// option.at_least of the instances (IEEE 1800-2023 19.11.1); type_option.weight is the
    /// same for every instance
    void options(uint32_t atLeast, int32_t typeWeight) {
        m_atLeast = std::max(m_atLeast, atLeast);
        m_typeWeight = typeWeight;
    }
    void addBin(const std::string& name, uint64_t count) { m_counts[name] += count; }
    int32_t typeWeight() const { return m_typeWeight; }
    /// Merged bins that reached option.at_least, and all merged bins
    void coverageParts(double& covered, double& total) const;
    /// As coverageParts(), of this and 'other' merged
    void coverageParts(const VlCovMergedItem& other, double& covered, double& total) const;
};

//=============================================================================
// VlCovMergedItems
/// The items of a covergroup type merged over its instances, by item name.

class VlCovMergedItems final {
    // MEMBERS
    std::map<std::string, VlCovMergedItem> m_items;  // By "covergroup.item" name

public:
    // METHODS
    VlCovMergedItem& findNewItem(const std::string& name) { return m_items[name]; }
    /// Sums as VlCovergroupInst::coverageSums(), of these items and those of 'other' merged,
    /// with each item weighted by its type_option.weight (IEEE 1800-2023 19.7.1).  Without
    /// merging them into a copy, as 'other', those of the instances that have died, may be large.
    std::pair<double, double> coverageSums(const VlCovMergedItems& other) const;
    /// Coverage of the item 'name', which these items have, merged with that of 'other', in
    /// 0..100.  Without bins, 0, or 100 if its type_option.weight is 0 (IEEE 1800-2023 19.11.1).
    double coverage(const std::string& name, const VlCovMergedItems& other) const;
};

//=============================================================================
// VlCovergroupType
/// One covergroup type: owns its live instances, in creation order, plus the
/// residue of the ones that have died.

class VlCovergroupType final {
    // MEMBERS
    // Live nodes, and -- under VM_COVERAGE -- retired-but-retained ones.  Slot
    // order is creation order only until the first unlink-by-swap.
    std::vector<std::unique_ptr<VlCovergroupInst>> m_insts;
    uint32_t m_createdInsts = 0;  // Instances ever created; never decremented
    uint32_t m_nextInstId = 0;  // Monotonic; slots are reused, ids never are
    VlCovRetiredAvg m_retired;  // Contribution of every instance that has died
    // The bins of every instance that has died, kept only if the type may merge its instances
    VlCovMergedItems m_mergedRetired;
    bool m_mayMerge = false;  // type_option.merge_instances is, or may become, true
    IData m_loadedTypeWeight = 1;  // Last type_option.weight loaded by coverage()
    int32_t m_typeWeight = 1;  // type_option.weight in use, never negative

    // PRIVATE METHODS
    // Harvest instp's contribution into m_retired, and m_mergedRetired.  Must run before
    // instp is unlinked: it reads the instance's items.
    void foldResidue(VlCovergroupInst* instp);
    // The items of the live instances merged; those of the dead ones are in m_mergedRetired
    VlCovMergedItems mergeLive() const;

public:
    // CONSTRUCTORS
    VlCovergroupType() = default;
    VL_UNCOPYABLE(VlCovergroupType);

    // METHODS
    // mayMerge: type_option.merge_instances is, or may become, true
    VlCovergroupInst* newInstance(bool mayMerge);
    // Called when the last handle to instp drops.  Folds the residue, then
    // unlinks and frees the node -- except under VM_COVERAGE, where the coverage
    // database still holds raw pointers into it and it is only marked retained.
    void retire(VlCovergroupInst* instp);
    // True if any node here still has an SV handle bound to it, and so can be
    // retired again after the registry is destroyed.  See ~VlCovRegistry.
    bool anyAttached() const;
    /// Type coverage, as returned by get_coverage(), in 0..100 (IEEE 1800-2023 19.11.3).
    /// Unless mergeInstances (type_option.merge_instances), the average of every
    /// instance's coverage, weighted by its option.weight; else the coverage of the union
    /// of the instances' bins, with each item weighted by its type_option.weight.
    /// typeWeight is type_option.weight, which decides the result when no instance or item
    /// contributes; like option.weight, it is checked as it is loaded.
    double coverage(IData typeWeight, bool mergeInstances, VlFileLineDebug fileline);
    /// Coverage of the item 'name' with the instances merged, as a union of their bins, which
    /// is the item's get_coverage() with type_option.merge_instances (IEEE 1800-2023 19.11.3),
    /// in 0..100.  The bins of the instances that have died count if the type may merge them.
    double mergedCoverage(const std::string& name) const;

    // ---- introspection ----
    // Test and debug only; generated code never calls these, and SV reaches them
    // only via explicit $c.  They let a regression test pin node accumulation
    // (otherwise visible only as memory growth) and the residue fold.
    //
    // Instance nodes still reachable from SV.  Under VM_COVERAGE this is smaller
    // than m_insts.size(), which also holds retained (dead) nodes.
    uint32_t liveInstanceCount() const;
    // Instances ever created, live or not.  Wraps after 4G instances, which no
    // introspection use cares about.
    uint32_t createdInstanceCount() const { return m_createdInsts; }
    // Instances that have died and contributed to the residue.
    uint32_t retiredInstanceCount() const { return static_cast<uint32_t>(m_retired.count); }
    // Weighted mean coverage over the retired instances only, in 0..100; -1.0 if
    // none contributed or their weights sum to zero.
    double retiredCoverage() const;
};

//=============================================================================
// VlCovRegistry
/// Every covergroup type and instance in one VerilatedContext.  Owned by the
/// VerilatedContext (not by the coverage database, which is only linked under
/// --coverage and is a *consumer* of this data), reached through
/// VerilatedContext::covergroupRegistryp().

class VlCovRegistry final : public VerilatedVirtualBase {
    // MEMBERS
    std::vector<std::unique_ptr<VlCovergroupType>> m_types;  // Creation order
    std::unordered_map<std::string, VlCovergroupType*> m_byName;  // Lookup, borrowed

    // PRIVATE METHODS
    VlCovergroupType* findType(const char* typeName) const;  // nullptr if unknown
    VlCovergroupType* findOrCreateType(const char* typeName);

public:
    // CONSTRUCTORS
    VlCovRegistry() = default;
    ~VlCovRegistry() override;
    VL_UNCOPYABLE(VlCovRegistry);

    // METHODS
    // Find-or-create the type node, then add an instance to it.  typeName is the
    // covergroup type's name, as $typename names it (e.g. "pkg::cls::cg"), already
    // --protect-ids obfuscated, and is the same string that keys the coverage
    // database's hier/page.  mayMerge: type_option.merge_instances is, or may
    // become, true.
    VlCovergroupInst* newCovergroupInst(const char* typeName, bool mayMerge);
    /// Type coverage of a covergroup type (get_coverage()); see
    /// VlCovergroupType::coverage().  typeWeight is its type_option.weight, and
    /// mergeInstances its type_option.merge_instances.
    double typeCoverage(const char* typeName, IData typeWeight, bool mergeInstances,
                        VlFileLineDebug fileline);

    // ---- introspection (see VlCovergroupType) ----
    // typeName is the obfuscated generated name, so a test using these under
    // --protect-ids must pass the obfuscated string; the no-argument form does not.
    uint32_t liveInstanceCount() const;  // Summed over every type
    uint32_t createdInstanceCount() const;  // Summed over every type
    uint32_t liveInstanceCount(const char* typeName) const;  // 0 if type unknown
    uint32_t createdInstanceCount(const char* typeName) const;  // 0 if type unknown
    uint32_t retiredInstanceCount(const char* typeName) const;  // 0 if type unknown
    double retiredCoverage(const char* typeName) const;  // -1.0 if type unknown or none
};

//=============================================================================
// VlCovInstHandle
/// The generated covergroup class's link to its instance node.  Attach-counting:
/// the registry owns the node, but the handles are what keep it reachable, and
/// the last one to go retires it.
///
/// Must stay copyable: every generated clone() copy-constructs.  A copy shares
/// the node, and so the bin counts -- pre-existing covergroup-copy aliasing.
/// Attach counting makes that lifetime-safe, not correct.

class VlCovInstHandle final {
    // MEMBERS
    VlCovergroupInst* m_p = nullptr;  // Attach-counted; the registry owns the node
    const IData* m_weightp = nullptr;  // Owning object's option.weight, if lent to m_p

    // PRIVATE METHODS
    // Drop one attach count, retiring the node if that was the last handle.
    // Nothing may touch instp afterwards: retire() may have freed it.
    static void release(VlCovergroupInst* instp, const IData* weightp) {
        if (VL_UNCOVERABLE(!instp)) return;  // Never attach()ed; codegen always does
        instp->unlendWeight(weightp);
        if (weightp) instp->unlendItemWeights();
        if (instp->attachDec()) instp->typep()->retire(instp);
    }

public:
    // CONSTRUCTORS
    VlCovInstHandle() = default;
    // The copy's owning object lends no weight; the node keeps reading the lender's.
    VlCovInstHandle(const VlCovInstHandle& o)
        : m_p{o.m_p} {
        if (VL_UNCOVERABLE(!m_p)) return;  // Unbound source; see release above
        m_p->attachInc();
    }
    // Deleted, not implemented: nothing generates an assignment, and the
    // implicit one would copy m_p raw -- no attachInc, no release.
    VlCovInstHandle& operator=(const VlCovInstHandle&) = delete;
    ~VlCovInstHandle() { release(m_p, m_weightp); }

    // METHODS
    // Bind to a freshly created node, taking over the attach count of 1 it was
    // created with.  Called once, from the generated covergroup constructor.
    void attach(VlCovergroupInst* p) { m_p = p; }
    // Let the node read the owning object's option.weight until this handle is
    // destroyed.  Called once, from the generated constructor, after attach().
    void lendWeight(const IData* weightp, VlFileLineDebug fileline) {
        m_weightp = weightp;
        m_p->lendWeight(weightp, fileline);
    }
    VlCovergroupInst* p() const { return m_p; }
};

#endif  // Guard
