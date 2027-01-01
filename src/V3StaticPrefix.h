// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Longest static prefixes of expressions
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

#ifndef VERILATOR_V3STATICPREFIX_H_
#define VERILATOR_V3STATICPREFIX_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Container.h"

#include <unordered_map>
#include <vector>

class AstNode;
class AstVarRef;
class AstVarScope;

//============================================================================

// The longest static prefixes of the variable references under a node, by access. What the
// node does with them, e.g. whether it writes conditionally, is for the user to interpret.
class V3StaticPrefix final {
    friend class StaticPrefixVisitor;

public:
    // TYPES
    // Grains (see AstNodeDType::grains()) of a variable, by how the node references them. A
    // 'may' set holds the longest static prefixes of the references, the grains they may access.
    // A 'def' set holds the same, but only of references whose selects are all static, so the
    // grains they access exactly.
    struct Refs final {
        VIntervalSet<uint64_t> m_mayRd;  // VAccess::READ potentially references
        VIntervalSet<uint64_t> m_mayRw;  // VAccess::READWRITE potentially references
        VIntervalSet<uint64_t> m_mayWr;  // VAccess::WRITE potentially references
        // Part of 'm_mayRd' not potentially written by an earlier reference, in tree order
        VIntervalSet<uint64_t> m_mayRdFirst;
        VIntervalSet<uint64_t> m_defRd;  // VAccess::READ exactly references
        VIntervalSet<uint64_t> m_defRw;  // VAccess::READWRITE exactly references
        VIntervalSet<uint64_t> m_defWr;  // VAccess::WRITE exactly references
    };

private:
    // STATE
    std::unordered_map<AstVarScope*, Refs> m_varRefs;  // Grains referenced, by variable

public:
    // CONSTRUCTORS
    // If requested, follow recursive calls and collect their non-local references.
    explicit V3StaticPrefix(AstNode* nodep,
                            std::vector<AstVarRef*>* callRefsp = nullptr) VL_MT_DISABLED;

    // ACCESSORS
    // Grains referenced, by variable. At least one set of each variable is not empty.
    const std::unordered_map<AstVarScope*, Refs>& varRefs() const { return m_varRefs; }
};

#endif  // Guard
