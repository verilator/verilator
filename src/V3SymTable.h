// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Symbol table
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

#ifndef VERILATOR_V3SYMTABLE_H_
#define VERILATOR_V3SYMTABLE_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3File.h"
#include "V3Global.h"
#include "V3String.h"

#include <algorithm>
#include <cstdarg>
#include <iomanip>
#include <memory>
#include <unordered_set>
#include <utility>
#include <vector>

class VSymGraph;
class VSymEnt;

//######################################################################
// Symbol table

using VSymConstMap = std::unordered_set<const VSymEnt*>;

class VSymEnt final {
    // Symbol table that can have a "superior" table for resolving upper references
    // TYPES
    // Open-addressed flat hash map keyed by symbol name, using a case-insensitive hash so
    // exact lookups and case-similar diagnostics share the same probe chain without a
    // separate lowercased set. Insert-only (reinsert overwrites values in place).
    class IdNameMap final {
    public:
        struct Entry final {
            std::string first;  // Symbol key name
            VSymEnt* second = nullptr;  // Entry pointer (nullptr marks an empty slot)
            uint64_t hash = 0;  // Case-insensitive hash of first
        };

        class const_iterator final {
            const Entry* m_ptr = nullptr;  // Current slot pointer
            const Entry* m_endp = nullptr;  // End-of-table sentinel pointer
            void advance() {
                while (m_ptr != m_endp && !m_ptr->second) ++m_ptr;
            }

        public:
            using iterator_category = std::forward_iterator_tag;
            using value_type = const Entry;
            using difference_type = std::ptrdiff_t;
            using pointer = const Entry*;
            using reference = const Entry&;

            const_iterator() = default;
            const_iterator(const Entry* ptr, const Entry* endp)
                : m_ptr{ptr}
                , m_endp{endp} {
                advance();
            }
            const Entry& operator*() const { return *m_ptr; }
            const Entry* operator->() const { return m_ptr; }
            const_iterator& operator++() {
                ++m_ptr;
                advance();
                return *this;
            }
            const_iterator operator++(int) {
                const const_iterator tmp = *this;
                ++(*this);
                return tmp;
            }
            bool operator==(const const_iterator& other) const { return m_ptr == other.m_ptr; }
            bool operator!=(const const_iterator& other) const { return m_ptr != other.m_ptr; }
        };

    private:
        friend class VSymEnt;
        static constexpr size_t INITIAL_CAPACITY = 8;
        std::vector<Entry> m_entries;  // Open-addressed hash table slots
        size_t m_size = 0;  // Number of occupied entries

        static unsigned char toLowerAscii(unsigned char c) VL_PURE {
            return (c >= 'A' && c <= 'Z') ? static_cast<unsigned char>(c | 0x20) : c;
        }

        void rehash(size_t newCap) {
            std::vector<Entry> next(newCap);
            const size_t mask = newCap - 1;
            for (Entry& entry : m_entries) {
                if (!entry.second) continue;
                size_t idx = static_cast<size_t>(entry.hash) & mask;
                while (next[idx].second) idx = (idx + 1) & mask;
                next[idx] = std::move(entry);
            }
            m_entries.swap(next);
        }

        void ensureCapacity() {
            if (m_entries.empty()) {
                m_entries.resize(INITIAL_CAPACITY);
            } else if ((m_size + 1) * 4 > m_entries.size() * 3) {
                rehash(m_entries.size() * 2);
            }
        }

    public:
        static uint64_t ciHash(const std::string& str) VL_PURE {
            uint64_t h = 0xcbf29ce484222325ULL;
            for (const unsigned char c : str) {
                h ^= toLowerAscii(c);
                h *= 0x100000001b3ULL;
            }
            h ^= h >> 33;
            h *= 0xff51afd7ed558ccdULL;
            h ^= h >> 33;
            return h;
        }

        static bool ciEqual(const std::string& a, const std::string& b) VL_PURE {
            if (a.size() != b.size()) return false;
            for (size_t i = 0; i < a.size(); ++i) {
                if (toLowerAscii(static_cast<unsigned char>(a[i]))
                    != toLowerAscii(static_cast<unsigned char>(b[i]))) {
                    return false;
                }
            }
            return true;
        }

        bool empty() const { return m_size == 0; }
        size_t size() const { return m_size; }

        const_iterator begin() const {
            if (m_entries.empty()) return end();
            return const_iterator{m_entries.data(), m_entries.data() + m_entries.size()};
        }
        const_iterator end() const {
            const Entry* const endp
                = m_entries.empty() ? nullptr : (m_entries.data() + m_entries.size());
            return const_iterator{endp, endp};
        }

        VSymEnt* findWithHash(const std::string& key, uint64_t hash) const {
            if (m_entries.empty()) return nullptr;
            const size_t mask = m_entries.size() - 1;
            size_t idx = static_cast<size_t>(hash) & mask;
            while (true) {
                const Entry& entry = m_entries[idx];
                if (!entry.second) return nullptr;
                if (entry.hash == hash && entry.first == key) return entry.second;
                idx = (idx + 1) & mask;
            }
        }

        const_iterator find(const std::string& key) const {
            if (m_entries.empty()) return end();
            const uint64_t hash = ciHash(key);
            const size_t mask = m_entries.size() - 1;
            size_t idx = static_cast<size_t>(hash) & mask;
            while (true) {
                const Entry& entry = m_entries[idx];
                if (!entry.second) return end();
                if (entry.hash == hash && entry.first == key) {
                    return const_iterator{&entry, m_entries.data() + m_entries.size()};
                }
                idx = (idx + 1) & mask;
            }
        }

        size_t count(const std::string& key) const {
            return findWithHash(key, ciHash(key)) ? 1 : 0;
        }

        void insertNew(const std::string& key, VSymEnt* entp, uint64_t hash) {
            ensureCapacity();
            const size_t mask = m_entries.size() - 1;
            size_t idx = static_cast<size_t>(hash) & mask;
            while (m_entries[idx].second) idx = (idx + 1) & mask;
            m_entries[idx].first = key;
            m_entries[idx].second = entp;
            m_entries[idx].hash = hash;
            ++m_size;
        }

        VSymEnt* findOrInsert(const std::string& key, VSymEnt* entp, uint64_t hash, bool replace,
                              VSymEnt*& existingOutp) {
            ensureCapacity();
            const size_t mask = m_entries.size() - 1;
            size_t idx = static_cast<size_t>(hash) & mask;
            while (true) {
                Entry& entry = m_entries[idx];
                if (!entry.second) {
                    entry.first = key;
                    entry.second = entp;
                    entry.hash = hash;
                    ++m_size;
                    existingOutp = nullptr;
                    return nullptr;
                }
                if (entry.hash == hash && entry.first == key) {
                    existingOutp = entry.second;
                    if (replace) {
                        VSymEnt* const replacedp = entry.second;
                        entry.second = entp;
                        return replacedp;
                    }
                    return nullptr;
                }
                idx = (idx + 1) & mask;
            }
        }

        VSymEnt* findSimilar(const std::string& name) const {
            if (m_entries.empty()) return nullptr;
            const uint64_t hash = ciHash(name);
            const size_t mask = m_entries.size() - 1;
            size_t idx = static_cast<size_t>(hash) & mask;
            VSymEnt* bestp = nullptr;
            const std::string* bestKeyp = nullptr;
            while (true) {
                const Entry& entry = m_entries[idx];
                if (!entry.second) break;
                if (entry.hash == hash && entry.first != name && ciEqual(entry.first, name)
                    && checkSimilarname(entry.second->nodep()) && !entry.second->m_wildImported) {
                    if (!bestKeyp || entry.first < *bestKeyp) {
                        bestKeyp = &entry.first;
                        bestp = entry.second;
                    }
                }
                idx = (idx + 1) & mask;
            }
            return bestp;
        }
    };
    // Most entries (variables, imported symbols) never get children, so only allocate on insert
    struct Names final {
        IdNameMap m_idName;  // Hash of variables by name
    };
    std::unique_ptr<Names> m_namesp;
    // Packages imported with 'import pkg::*', in import order. Per IEEE 1800-2023 26.3 their
    // symbols are only candidates, imported into the name map on first lookup, as copying
    // every symbol is O(package size) per importing scope.
    std::vector<const VSymEnt*> m_wildImportps;
    VSymGraph* const m_graphp;  // Graph that owns this entry
    AstNode* m_nodep;  // Node that entry belongs to
    VSymEnt* m_fallbackp = nullptr;  // Table "above" this in name scope, for fallback resolution
    VSymEnt* m_parentp = nullptr;  // Table that created this
    VSymEnt* m_shadowedp = nullptr;  // Same-named entry of an earlier generate alternative
    AstNodeModule* m_classOrPackagep = nullptr;  // Package node is in (for V3LinkDot, unused here)
    string m_symPrefix;  // String to prefix symbols with (for V3LinkDot, unused here)
    bool m_exported = true;  // Allow importing
    bool m_imported = false;  // Was imported
    bool m_wildImported = false;  // Was imported on lookup through a wildcard import
#ifdef VL_DEBUG
    VL_DEFINE_DEBUG_FUNCTIONS;
#else
    static constexpr int debug() { return 0; }  // NOT runtime, too hot of a function
#endif
public:
    using const_iterator = IdNameMap::const_iterator;
    const IdNameMap& idNameMap() const {  // Read access only, as lazy-stored empty
        static const IdNameMap s_empty;
        return m_namesp ? m_namesp->m_idName : s_empty;
    }
    Names& namesWritable() {  // Going to insert, dynamically create if does not exist
        if (!m_namesp) m_namesp = std::make_unique<Names>();
        return *m_namesp;
    }
    const_iterator begin() const {
        const IdNameMap& nameMapr = idNameMap();
        return nameMapr.begin();
    }
    const_iterator end() const {
        const IdNameMap& nameMapr = idNameMap();
        return nameMapr.end();
    }

    std::vector<std::pair<std::string, VSymEnt*>> sortedEntries() const {
        std::vector<std::pair<std::string, VSymEnt*>> out;
        if (!m_namesp) return out;
        out.reserve(m_namesp->m_idName.size());
        for (const IdNameMap::Entry& itr : m_namesp->m_idName) {
            out.emplace_back(itr.first, itr.second);
        }
        std::stable_sort(
            out.begin(), out.end(),
            [](const std::pair<std::string, VSymEnt*>& a,
               const std::pair<std::string, VSymEnt*>& b) { return a.first < b.first; });
        return out;
    }

    void dumpIterate(std::ostream& os, VSymConstMap& doneSymsr, const string& indent,
                     int numLevels, const string& searchName) const {
        os << indent << "+ " << std::left << std::setw(30) << ("'"s + searchName + "'"s)
           << std::setw(0) << std::right;
        os << "  se" << cvtToHex(this) << std::setw(0);
        os << "  fallb=se" << cvtToHex(m_fallbackp);
        if (m_imported || m_exported) {
            os << "  ";
            if (m_imported) os << "[I]";
            if (m_exported) os << "[E]";
        }
        if (m_symPrefix != "") os << "  symPrefix=" << m_symPrefix;
        if (nodep()) os << "  n=" << nodep();
        os << '\n';
        if (VL_UNCOVERABLE(!doneSymsr.insert(this).second)) {
            os << indent << "| ^ duplicate, so no children printed\n";  // LCOV_EXCL_LINE
        } else {
            if (numLevels >= 1) {
                for (const std::pair<std::string, VSymEnt*>& itr : sortedEntries()) {
                    itr.second->dumpIterate(os, doneSymsr, indent + "| ", numLevels - 1,
                                            itr.first);
                }
            }
            for (const VSymEnt* const pkgSymp : m_wildImportps) {
                os << indent << "| * wildcard import se" << cvtToHex(pkgSymp)
                   << "  n=" << cvtToHex(pkgSymp->nodep()) << '\n';
            }
        }
    }
    void dumpSelf(std::ostream& os, const string& indent = "", int numLevels = 1) const {
        VSymConstMap doneSyms;
        dumpIterate(os, doneSyms, indent, numLevels, "TOP");
    }

    // METHODS
    VSymEnt(VSymGraph* graphp, const VSymEnt* symp);  // Below
    VSymEnt(VSymGraph* graphp, AstNode* nodep);  // Below
    ~VSymEnt() {
        // Change links so we coredump if used
#ifdef VL_DEBUG
        m_nodep = reinterpret_cast<AstNode*>(1);
        m_fallbackp = reinterpret_cast<VSymEnt*>(1);
        m_parentp = reinterpret_cast<VSymEnt*>(1);
        m_classOrPackagep = reinterpret_cast<AstNodeModule*>(1);
#endif
    }
#if (defined(VL_DEBUG) || defined(VL_ALLOC_RANDOM_CHECKS)) && !defined(VL_LEAK_CHECKS)
    // For testing, leak so above destructor 1 assignments work
    void* operator new(size_t size) { return std::malloc(size); }
    void operator delete(void* objp, size_t size) {}
#endif
    void fallbackp(VSymEnt* entp) { m_fallbackp = entp; }
    VSymEnt* fallbackp() const { return m_fallbackp; }
    void parentp(VSymEnt* entp) { m_parentp = entp; }
    VSymEnt* parentp() const { return m_parentp; }
    void shadowedp(VSymEnt* entp) { m_shadowedp = entp; }
    VSymEnt* shadowedp() const { return m_shadowedp; }
    // True if symp is a parent of this table, without going above stopp
    bool isEnclosedBy(const VSymEnt* symp, const VSymEnt* stopp) const {
        for (const VSymEnt* curp = this; curp != stopp; curp = curp->parentp()) {
            if (curp->parentp() == symp) return true;
        }
        return false;
    }
    void classOrPackagep(AstNodeModule* entp) { m_classOrPackagep = entp; }
    AstNodeModule* classOrPackagep() const { return m_classOrPackagep; }
    AstNode* nodep() const { return m_nodep; }
    string symPrefix() const { return m_symPrefix; }
    void symPrefix(const string& name) { m_symPrefix = name; }
    bool exported() const { return m_exported; }
    void exported(bool flag) { m_exported = flag; }
    bool imported() const { return m_imported; }
    void imported(bool flag) { m_imported = flag; }
    VSymEnt* insert(const string& name, VSymEnt* entp) {
        UINFO(9, "     SymInsert se" << cvtToHex(this) << " '" << name << "' se" << cvtToHex(entp)
                                     << "  " << entp->nodep());
        IdNameMap& nameMap = namesWritable().m_idName;
        const uint64_t hash = IdNameMap::ciHash(name);
        if (name.empty()) {
            nameMap.insertNew(name, entp, hash);
        } else {
            VSymEnt* existingp = nullptr;
            nameMap.findOrInsert(name, entp, hash, false, existingp);
            if (existingp) {
                // If didn't already report warning
                if (!V3Error::errorCount()) {  // LCOV_EXCL_START
                    if (VL_UNLIKELY(debug() >= 9 || V3Error::debugDefault())) {
                        dumpSelf(std::cout, "- err-dump: ", 1);
                    }
                    entp->nodep()->v3fatalSrc("Inserting two symbols with same name: " << name);
                }  // LCOV_EXCL_STOP
            }
        }
        return entp;
    }
    VSymEnt* reinsert(const string& name, VSymEnt* entp) {  // Returns entry replaced, if any
        IdNameMap& nameMap = namesWritable().m_idName;
        const uint64_t hash = IdNameMap::ciHash(name);
        if (name.empty()) {
            UINFO(9, "     SymInsert se" << cvtToHex(this) << " '" << name << "' se"
                                         << cvtToHex(entp) << "  " << entp->nodep());
            nameMap.insertNew(name, entp, hash);
            return nullptr;
        }
        VSymEnt* existingp = nullptr;
        VSymEnt* const replacedp = nameMap.findOrInsert(name, entp, hash, true, existingp);
        if (replacedp) {
            UINFO(9, "     SymReinsert se" << cvtToHex(this) << " '" << name << "' se"
                                           << cvtToHex(entp) << "  " << entp->nodep());
            return replacedp;
        }
        UINFO(9, "     SymInsert se" << cvtToHex(this) << " '" << name << "' se" << cvtToHex(entp)
                                     << "  " << entp->nodep());
        return nullptr;
    }
    // Lookup `name` (exact and optional case-similar) and insert/replace with `entp` in one
    // probe. Sets `existingOutp` to any pre-existing or wildcard-imported entry before
    // replacement.
    VSymEnt* reinsertWithCheck(const string& name, VSymEnt* entp, bool wantSimilar,
                               const VSymEnt*& existingOutp, const VSymEnt*& similarOutp) {
        UINFO(9, "     SymReinsertChk se" << cvtToHex(this) << " '" << name << "' se"
                                          << cvtToHex(entp) << "  " << entp->nodep());
        IdNameMap& nameMap = namesWritable().m_idName;
        const uint64_t hash = IdNameMap::ciHash(name);
        nameMap.ensureCapacity();
        const size_t mask = nameMap.m_entries.size() - 1;
        size_t idx = static_cast<size_t>(hash) & mask;
        const std::string* bestSimKeyp = nullptr;
        const VSymEnt* bestSimp = nullptr;
        while (true) {
            IdNameMap::Entry& entry = nameMap.m_entries[idx];
            if (!entry.second) {
                for (const VSymEnt* const pkgSymp : m_wildImportps) {
                    VSymEnt* const pkgEntp = pkgSymp->idNameMap().findWithHash(name, hash);
                    if (pkgEntp && pkgEntp->exported()) {
                        VSymEnt* const impSymp = newImportedSymbol(pkgEntp);
                        impSymp->m_wildImported = true;
                        entry.first = name;
                        entry.second = entp;
                        entry.hash = hash;
                        ++nameMap.m_size;
                        existingOutp = impSymp;
                        similarOutp = nullptr;
                        return impSymp;
                    }
                }
                entry.first = name;
                entry.second = entp;
                entry.hash = hash;
                ++nameMap.m_size;
                existingOutp = nullptr;
                similarOutp = bestSimp;
                return nullptr;
            }
            if (entry.hash == hash) {
                if (entry.first == name) {
                    VSymEnt* const replacedp = entry.second;
                    entry.second = entp;
                    existingOutp = replacedp;
                    similarOutp = nullptr;
                    return replacedp;
                }
                if (wantSimilar && IdNameMap::ciEqual(entry.first, name)
                    && checkSimilarname(entry.second->nodep()) && !entry.second->m_wildImported) {
                    if (!bestSimKeyp || entry.first < *bestSimKeyp) {
                        bestSimKeyp = &entry.first;
                        bestSimp = entry.second;
                    }
                }
            }
            idx = (idx + 1) & mask;
        }
    }
    void insertIfAbsent(const string& name, VSymEnt* entp) {
        IdNameMap& nameMap = namesWritable().m_idName;
        const uint64_t hash = IdNameMap::ciHash(name);
        nameMap.ensureCapacity();
        const size_t mask = nameMap.m_entries.size() - 1;
        size_t idx = static_cast<size_t>(hash) & mask;
        while (true) {
            IdNameMap::Entry& entry = nameMap.m_entries[idx];
            if (!entry.second) {
                for (const VSymEnt* const pkgSymp : m_wildImportps) {
                    VSymEnt* const pkgEntp = pkgSymp->idNameMap().findWithHash(name, hash);
                    if (pkgEntp && pkgEntp->exported()) {
                        VSymEnt* const impSymp = newImportedSymbol(pkgEntp);
                        impSymp->m_wildImported = true;
                        entry.first = name;
                        entry.second = impSymp;
                        entry.hash = hash;
                        ++nameMap.m_size;
                        return;
                    }
                }
                entry.first = name;
                entry.second = entp;
                entry.hash = hash;
                ++nameMap.m_size;
                return;
            }
            if (entry.hash == hash && entry.first == name) return;
            idx = (idx + 1) & mask;
        }
    }
    VSymEnt* findIdFlatWithHash(const string& name, uint64_t hash) {
        // Find identifier without looking upward through symbol hierarchy
        // First, scan this begin/end block or module for the name
        VSymEnt* const entp = idNameMap().findWithHash(name, hash);
        UINFO(
            9, "     SymFind   se"
                   << cvtToHex(this) << " '" << name << "' -> "
                   << (!entp ? "NONE" : "se" + cvtToHex(entp) + " n=" + cvtToHex(entp->nodep())));
        if (entp) return entp;
        // Then import it from the first wildcard imported package that exports it
        for (const VSymEnt* const pkgSymp : m_wildImportps) {
            VSymEnt* const pkgEntp = pkgSymp->idNameMap().findWithHash(name, hash);
            if (pkgEntp && pkgEntp->exported()) {
                VSymEnt* const symp = newImportedSymbol(pkgEntp);
                symp->m_wildImported = true;
                namesWritable().m_idName.insertNew(name, symp, hash);
                return symp;
            }
        }
        return nullptr;
    }
    VSymEnt* findIdFlat(const string& name) {
        return findIdFlatWithHash(name, IdNameMap::ciHash(name));
    }
    VSymEnt* findIdFlatOrShadowed(const string& name) {
        // Find identifier without looking upward, also in the same-named entries of earlier
        // generate alternatives, as V3Param has yet to choose between them (IEEE 1800-2023 27.5)
        const uint64_t hash = IdNameMap::ciHash(name);
        for (VSymEnt* symp = this; symp; symp = symp->m_shadowedp) {
            if (VSymEnt* const foundp = symp->findIdFlatWithHash(name, hash)) return foundp;
        }
        return nullptr;
    }
    static bool checkSimilarname(const AstNode* nodep) {
        // Only declarations that can contribute a name to the netlist handed
        // to a backend tool.
        if (const AstVar* const varp = VN_CAST(nodep, Var)) {
            return !varp->isParam() && !varp->isGenVar();
        }
        return VN_IS(nodep, Cell)  //
               || VN_IS(nodep, NodeBlock)  //
               || VN_IS(nodep, GenBlock)  //
               || VN_IS(nodep, NodeFTask);
    }
    VSymEnt* findSimilarIdFlat(const string& name) const {
        // Find identifier without looking upward through symbol hierarchy
        // Were looking for symbols that are the same when compared without
        // caring about case, but that are not the same name
        if (!m_namesp || m_namesp->m_idName.empty()) return nullptr;
        if (name.find("__DOT__") != std::string::npos)  // ignore hierarchical equivalents
            return nullptr;
        return m_namesp->m_idName.findSimilar(name);
    }
    VSymEnt* findIdFallback(const string& name) {
        // Find identifier looking upward through symbol hierarchy
        const uint64_t hash = IdNameMap::ciHash(name);
        for (VSymEnt* curp = this; curp; curp = curp->m_fallbackp) {
            if (VSymEnt* const entp = curp->findIdFlatWithHash(name, hash)) return entp;
        }
        return nullptr;
    }
    void candidateIdFlat(VSpellCheck* spellerp, const VNodeMatcher* matcherp,
                         bool includeType) const {
        // Suggest alternative symbol candidates without looking upward through symbol
        // hierarchy. Sort by name to keep VSpellCheck tie-breaking deterministic.
        for (const std::pair<std::string, VSymEnt*>& itr : sortedEntries()) {
            candidateId(spellerp, matcherp, includeType, itr.second->nodep());
        }
        for (const VSymEnt* const pkgSymp : m_wildImportps) {
            for (const std::pair<std::string, VSymEnt*>& itr : pkgSymp->sortedEntries()) {
                if (itr.second->exported()) {
                    candidateId(spellerp, matcherp, includeType, itr.second->nodep());
                }
            }
        }
    }
    void candidateIdFallback(VSpellCheck* spellerp, const VNodeMatcher* matcherp) const {
        // Suggest alternative symbol candidates with looking upward through symbol hierarchy
        // Note VSpellCheck wants the most important (closest) items pushed first
        candidateIdFlat(spellerp, matcherp, false);
        // Then suggest the upper begin/end block or module
        if (m_fallbackp) m_fallbackp->candidateIdFallback(spellerp, matcherp);
    }

private:
    static void candidateId(VSpellCheck* spellerp, const VNodeMatcher* matcherp, bool includeType,
                            const AstNode* itemp) {
        if (itemp && (!matcherp || matcherp->nodeMatch(itemp))) {
            if (includeType) {
                spellerp->pushCandidate(itemp->prettyName(), itemp->prettyTypeNameQ());
            } else {
                spellerp->pushCandidate(itemp->prettyName());
            }
        }
    }
    VSymEnt* newImportedSymbol(const VSymEnt* srcp) const {
        VSymEnt* const symp = new VSymEnt{m_graphp, srcp};
        symp->exported(false);  // Can't reimport an import without an export
        symp->imported(true);
        return symp;
    }
    void addWildImport(const VSymEnt* pkgSymp) {
        // Repeated imports of a package would only slow lookups that miss
        if (std::find(m_wildImportps.begin(), m_wildImportps.end(), pkgSymp)
            == m_wildImportps.end()) {
            m_wildImportps.push_back(pkgSymp);
        }
    }
    void importOneSymbol(const string& name, const VSymEnt* srcp, bool honorExport) {
        if (honorExport && !srcp->exported()) return;
        // An explicit import hides a wildcard import, but not a declaration or other import
        const IdNameMap& nameMapr = idNameMap();
        const auto it = nameMapr.find(name);
        if (it == nameMapr.end() || it->second->m_wildImported) {
            reinsert(name, newImportedSymbol(srcp));
        }
    }
    void exportOneSymbol(const string& name, const VSymEnt* srcp) {
        // Export the declaration srcp, importing it if a wildcard import makes it a candidate,
        // through any package, per IEEE 1800-2023 26.6. Exporting a name that is not imported
        // is reported by V3LinkDot.
        if (!srcp->exported()) return;
        const IdNameMap& nameMapr = idNameMap();
        const auto it = nameMapr.find(name);
        if (it != nameMapr.end() && !it->second->m_wildImported) {
            if (it->second->nodep() == srcp->nodep()) it->second->exported(true);
            return;
        }
        for (const VSymEnt* const pkgSymp : m_wildImportps) {
            const IdNameMap& pkgNameMapr = pkgSymp->idNameMap();
            const auto pkgIt = pkgNameMapr.find(name);
            if (pkgIt != pkgNameMapr.end() && pkgIt->second->exported()
                && pkgIt->second->nodep() == srcp->nodep()) {
                VSymEnt* const symp = newImportedSymbol(srcp);
                symp->exported(true);
                reinsert(name, symp);
                return;
            }
        }
    }

public:
    void importFromClass(const VSymEnt* srcp) {
        // Import tokens from source symbol table into this symbol table
        // Used for classes in early parsing only to handle "extends"

        // If an "extern foo" exists, then we can't import "foo" from the base class.
        // But ok for "extern foo" and "foo" to both come from base (so must check before
        // insert)
        std::unordered_set<std::string> haveExterns;
        for (const auto& itr : srcp->idNameMap()) {
            if (idNameMap().count("extern " + itr.first)) haveExterns.emplace(itr.first);
        }
        for (const auto& itr : srcp->idNameMap()) {
            if (!haveExterns.count(itr.first)) importOneSymbol(itr.first, itr.second, false);
        }
    }
    void importFromPackage(const VSymEnt* srcp, const string& id_or_star) {
        // Import tokens from source symbol table into this symbol table
        if (id_or_star != "*") {
            const IdNameMap& srcNameMapr = srcp->idNameMap();
            const auto it = srcNameMapr.find(id_or_star);
            if (it != srcNameMapr.end()) importOneSymbol(it->first, it->second, true);
        } else {
            addWildImport(srcp);  // Symbols are imported on lookup, see findIdFlat
        }
    }
    void exportFromPackage(const VSymEnt* srcp, const string& id_or_star) {
        // Export tokens from source symbol table into this symbol table
        const IdNameMap& srcNameMapr = srcp->idNameMap();
        if (id_or_star != "*") {
            const auto it = vlstd::as_const(srcNameMapr).find(id_or_star);
            if (it != srcNameMapr.end()) exportOneSymbol(it->first, it->second);
        } else {
            for (const auto& itr : srcNameMapr) exportOneSymbol(itr.first, itr.second);
        }
    }
    void exportStarStar() {
        // Export *:*: Export all tokens from imported packages
        for (const VSymEnt* const pkgSymp : m_wildImportps) {
            for (const auto& itr : pkgSymp->idNameMap()) {
                findIdFlat(itr.first);  // Import, so marked exported below
            }
        }
        for (const auto& itr : idNameMap()) {
            VSymEnt* const symp = itr.second;
            if (!symp->exported()) symp->exported(true);
        }
    }
    void importFromIface(const VSymEnt* srcp, bool onlyUnmodportable = false) {
        // Import interface tokens from source symbol table into this symbol table, recursively
        UINFO(9, "     importIf  se" << cvtToHex(this) << " from se" << cvtToHex(srcp));
        // Not for a modport, as only its items are visible through it; modport parameter and
        // type lookups fall back to the interface itself, which resolves its wildcard imports
        if (!onlyUnmodportable) {
            for (const VSymEnt* const pkgSymp : srcp->m_wildImportps) addWildImport(pkgSymp);
        }
        for (const auto& itr : srcp->idNameMap()) {
            const string& name = itr.first;
            VSymEnt* const subSrcp = itr.second;
            const AstVar* const varp = VN_CAST(subSrcp->nodep(), Var);
            if (!onlyUnmodportable || (varp && varp->isParam())) {
                VSymEnt* const subSymp = new VSymEnt{m_graphp, subSrcp};
                reinsert(name, subSymp);
                // And recurse to create children, except under an AstVar: an interface reference
                // may be of the interface being imported, so would recurse forever, and lookups
                // through it go to its own symbol or its interface, never this copy.
                if (!varp) subSymp->importFromIface(subSrcp);
            }
        }
    }
    string cellErrorScopes(const AstNode* lookp, string prettyName = "") {
        if (prettyName == "") prettyName = lookp->prettyName();
        string scopes;
        for (const std::pair<std::string, VSymEnt*>& itr : sortedEntries()) {
            const AstNode* const itemp = itr.second->nodep();
            if (VN_IS(itemp, Cell) || (VN_IS(itemp, Module) && VN_AS(itemp, Module)->isTop())) {
                if (scopes != "") scopes += ", ";
                scopes += AstNode::prettyName(itr.first);
            }
        }
        if (scopes == "") scopes = "<no instances found>";
        if (debug()) dumpSelf(std::cerr, "       KnownScope: ", 1);
        return V3Error::warnMore() + "... Known scopes under '" + prettyName + "': " + scopes
               + '\n';
    }
};

//######################################################################
// Symbol tables

class VSymGraph final {
    // Collection of symbol tables
    // TYPES
    using SymStack = std::vector<VSymEnt*>;

    // MEMBERS
    VSymEnt* m_symRootp;  // Root symbol table
    SymStack m_symsp;  // All symbol tables, to cleanup

    // CONSTRUCTORS
    VL_UNCOPYABLE(VSymGraph);

    VL_DEFINE_DEBUG_FUNCTIONS;

public:
    explicit VSymGraph(AstNetlist* nodep) { m_symRootp = new VSymEnt{this, nodep}; }
    ~VSymGraph() {
        for (const VSymEnt* entp : m_symsp) delete entp;
    }

    // METHODS
    VSymEnt* rootp() const { return m_symRootp; }
    size_t importedCount() const {
        return std::count_if(m_symsp.begin(), m_symsp.end(),
                             [](const VSymEnt* const entp) { return entp->imported(); });
    }
    // Debug
    void dumpSelf(std::ostream& os, const string& indent = "") {
        VSymConstMap doneSyms;
        os << "SymEnt Dump:\n";
        m_symRootp->dumpIterate(os, doneSyms, indent, 9999, "$root");
        bool first = true;
        for (const auto& itr : m_symsp) {
            if (doneSyms.find(itr) == doneSyms.end()) {
                if (first) {
                    first = false;
                    os << "%%Warning: SymEnt Orphans:\n";
                }
                (itr)->dumpIterate(os, doneSyms, indent, 9999, "Orphan");
            }
        }
    }
    void dumpFilePrefixed(const string& nameComment) {
        if (dumpTreeLevel()) {
            const string filename = v3Global.debugFilename(nameComment) + ".txt";
            UINFO(2, "Dumping " << filename);
            const std::unique_ptr<std::ofstream> logp{V3File::new_ofstream(filename)};
            if (logp->fail()) v3fatal("Can't write file: " << filename);
            dumpSelf(*logp, "");
        }
    }

protected:
    friend class VSymEnt;
    void pushNewEnt(VSymEnt* entp) { m_symsp.push_back(entp); }
};

//######################################################################

inline VSymEnt::VSymEnt(VSymGraph* graphp, AstNode* nodep)
    : m_graphp{graphp}
    , m_nodep{nodep} {
    // No argument to set fallbackp, as generally it's wrong to set it in the new call,
    // Instead it needs to be set on a "findOrNew()" return, as it may have been new'ed
    // by an earlier search insertion.
    graphp->pushNewEnt(this);
}

inline VSymEnt::VSymEnt(VSymGraph* graphp, const VSymEnt* symp)
    : m_graphp{graphp}
    , m_nodep{symp->m_nodep}
    , m_fallbackp{symp->m_fallbackp}
    , m_parentp{symp->m_parentp}
    , m_classOrPackagep{symp->m_classOrPackagep}
    , m_exported{symp->m_exported}
    , m_imported{symp->m_imported} {
    graphp->pushNewEnt(this);
}

#endif  // guard
