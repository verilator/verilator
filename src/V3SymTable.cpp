// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Symbol table implementation and self-tests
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
//
// Implements out-of-line operations for VSymEnt::IdNameMap (an insert-only
// open-addressed flat hash table keyed by case-insensitive hash) and VSymEnt.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3SymTable.h"

#include <algorithm>
#include <utility>

void VSymEnt::IdNameMap::rehash(size_t newCap) {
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

bool VSymEnt::IdNameMap::ciEqual(const std::string& a, const std::string& b) VL_PURE {
    if (a.size() != b.size()) return false;
    for (size_t i = 0; i < a.size(); ++i) {
        if (toLowerAscii(static_cast<unsigned char>(a[i]))
            != toLowerAscii(static_cast<unsigned char>(b[i]))) {
            return false;
        }
    }
    return true;
}

VSymEnt* VSymEnt::IdNameMap::findSimilar(const std::string& name) const {
    if (m_entries.empty()) return nullptr;
    const uint64_t hash = ciHash(name);
    const size_t mask = m_entries.size() - 1;
    size_t idx = static_cast<size_t>(hash) & mask;
    VSymEnt* bestp = nullptr;
    const std::string* bestKeyp = nullptr;
    while (true) {
        const Entry& entry = m_entries[idx];
        if (!entry.second) break;
        // Only report a declaration that is itself checked and not a wildcard import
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

std::vector<const VSymEnt::Entry*> VSymEnt::sortedEntries() const {
    std::vector<const Entry*> out;
    if (!m_namesp) return out;
    out.reserve(m_namesp->m_idName.size());
    for (const Entry& itr : m_namesp->m_idName) out.push_back(&itr);
    std::sort(out.begin(), out.end(),
              [](const Entry* ap, const Entry* bp) { return ap->first < bp->first; });
    return out;
}

VSymEnt* VSymEnt::insert(const string& name, VSymEnt* entp) {
    UINFO(9, "     SymInsert se" << cvtToHex(this) << " '" << name << "' se" << cvtToHex(entp)
                                 << "  " << entp->nodep());
    IdNameMap& nameMap = namesWritable().m_idName;
    const uint64_t hash = IdNameMap::ciHash(name);
    if (VL_UNLIKELY(nameMap.findWithHash(name, hash))) {
        // If didn't already report warning
        if (!V3Error::errorCount()) {  // LCOV_EXCL_START
            if (VL_UNLIKELY(debug() >= 9 || V3Error::debugDefault())) {
                dumpSelf(std::cout, "- err-dump: ", 1);
            }
            entp->nodep()->v3fatalSrc("Inserting two symbols with same name: " << name);
        }  // LCOV_EXCL_STOP
    } else {
        nameMap.insertNew(name, entp, hash);
    }
    return entp;
}

VSymEnt* VSymEnt::reinsert(const string& name, VSymEnt* entp) {  // Returns entry replaced, if any
    IdNameMap& nameMap = namesWritable().m_idName;
    const uint64_t hash = IdNameMap::ciHash(name);
    if (name.empty()) {
        UINFO(9, "     SymInsert se" << cvtToHex(this) << " '" << name << "' se" << cvtToHex(entp)
                                     << "  " << entp->nodep());
        nameMap.insertNew(name, entp, hash);
        return nullptr;
    }
    VSymEnt* const replacedp = nameMap.findOrInsert(name, entp, hash);
    if (replacedp) {
        UINFO(9, "     SymReinsert se" << cvtToHex(this) << " '" << name << "' se"
                                       << cvtToHex(entp) << "  " << entp->nodep());
        return replacedp;
    }
    UINFO(9, "     SymInsert se" << cvtToHex(this) << " '" << name << "' se" << cvtToHex(entp)
                                 << "  " << entp->nodep());
    return nullptr;
}

void VSymEnt::selfTest() {
    FileLine* const flp = new FileLine{FileLine::commandLineFilename()};
    AstBegin* const blockp = new AstBegin{flp, "b", nullptr, false};
    VSymGraph graph{nullptr};
    VSymEnt* const e1p = new VSymEnt{&graph, blockp};
    VSymEnt* const e2p = new VSymEnt{&graph, blockp};
    VSymEnt* const e3p = new VSymEnt{&graph, blockp};

    IdNameMap map;
    UASSERT_SELFTEST(map.find("missing") == map.end(), true);
    UASSERT_SELFTEST(map.findSimilar("missing"), nullptr);
    UASSERT_SELFTEST(IdNameMap::ciEqual("Abc", "aBC"), true);
    UASSERT_SELFTEST(IdNameMap::ciEqual("Abc", "Ab"), false);
    UASSERT_SELFTEST(IdNameMap::ciEqual("Abc", "Abd"), false);

    // Force identical hashes to cover length-mismatch, char-mismatch, and tie-breaking
    const uint64_t colHash = IdNameMap::ciHash("foo");
    map.insertNew("fo", e1p, colHash);
    map.insertNew("bar", e1p, colHash);
    map.insertNew("foo", e2p, colHash);
    map.insertNew("Foo", e2p, colHash);
    map.insertNew("FOO", e3p, colHash);
    UASSERT_SELFTEST(map.findSimilar("foo"), e3p);

    IdNameMap::const_iterator it = map.begin();
    const IdNameMap::const_iterator prev = it++;
    UASSERT_SELFTEST(prev == map.begin(), true);
    UASSERT_SELFTEST(it != map.begin(), true);

    e1p->reinsert("", e2p);
    UASSERT_SELFTEST(e1p->findSimilarIdFlat("a__DOT__b"), nullptr);

    VL_DO_DANGLING(blockp->deleteTree(), blockp);
}
