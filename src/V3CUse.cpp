// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Handle SV classes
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
// V3CUse's Transformations:
//
// Each module:
//   Each cell:
//      Create CUse for cell forward declaration
//   Search for dtypes referencing class, and create CUse for forward declaration
//   Each class extends:
//      Create CUse for base class interface include
//      Create CUse for implementation include of classes used by base class members
//   Each function:
//      Create CUse for implementation include of classes used by its locals, statements
//      and parameters of called functions
//   Each node is visited at most twice, once for header and once for implementation uses
// Constant pool:
//   Create CUse for implementation include of classes used by variable types
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3CUse.h"

#include "V3Stats.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################

// Visit within a module all nodes and data types they reference, finding
// any classes so we can make sure they are defined when Verilated code
// compiles
class CUseVisitor final : public VNVisitorConst {
    // NODE STATE
    //  AstNode::user1()     -> VisitState.
    const VNUser1InUse m_inuser1;

    // TYPES
    enum VisitState : std::uint8_t {
        VS_NONE,  // Not visited
        VS_IMPL,  // Visited in implementation only
        VS_FULL,  // Visited fully
    };
    struct UseInfo final {
        FileLine* m_flp;  // Fileline of node
        VUseType m_useType;  // Type of node
        int m_precompiledLibIdx;  // Lib Idx of node
    };

    // MEMBERS
    AstNodeModule* const m_modp;  // Current module
    std::map<std::string, UseInfo> m_didUse;  // What we already used
    bool m_impOnly = false;  // Inside implementation, no need to include in header

    // METHODS
    bool alreadyVisited(AstNode* const nodep) const {
        const VisitState currVisitState = m_impOnly ? VS_IMPL : VS_FULL;
        if (nodep->user1() >= currVisitState) return true;
        nodep->user1(currVisitState);
        return false;
    }
    void addNewUse(const AstNode* const nodep, VUseType useType, const AstNodeModule* const modp) {
        if (modp == m_modp) return;
        if (m_impOnly) {
            // Implementation files include Syms header, which should have every non-class already
            // included
            if (!VN_IS(modp, Class)) return;
            useType = VUseType::IMP_INCLUDE;
        }
        // We also need to propagate the precompiledLibIdx to the AstCUse
        auto e = m_didUse.emplace(modp->name(),
                                  UseInfo{nodep->fileline(), useType, modp->precompiledLibIdx()});
        if (e.second || ((e.first->second.m_useType & useType) != useType)) {
            e.first->second.m_useType = e.first->second.m_useType | useType;
        }
    }

    // VISITORS
    void visit(AstClassRefDType* nodep) override {
        addNewUse(nodep, VUseType::INT_FWD_CLASS | VUseType::IMP_INCLUDE, nodep->classp());
    }
    void visit(AstClassExtends* nodep) override {
        if (alreadyVisited(nodep)) return;
        addNewUse(nodep, VUseType::INT_INCLUDE, nodep->classp());
        // clone() in implementation file uses copy constructor, which copies base class members;
        // copying VlClassRef<T> needs T complete. Regular parent's member accesses are handled by
        // the regular visit
        VL_RESTORER(m_impOnly);
        m_impOnly = true;
        nodep->classp()->foreachMember(
            [&](AstClass*, AstVar* varp) { iterateConst(varp->dtypep()); });
    }
    void visit(AstCFunc* nodep) override {
        if (alreadyVisited(nodep)) return;
        iterateAndNextConstNull(nodep->argsp());
        VL_RESTORER(m_impOnly);
        m_impOnly = true;
        // Types of local variables are needed too
        iterateAndNextConstNull(nodep->varsp());
        iterateAndNextConstNull(nodep->stmtsp());
    }
    void visit(AstNodeCCall* nodep) override {
        UASSERT_OBJ(m_impOnly, nodep, "Call outside of implementation file");
        if (alreadyVisited(nodep)) return;
        // Parameter types are needed even if argument has other type.
        iterateAndNextConstNull(nodep->funcp()->argsp());
        iterateConstNull(nodep->dtypep());
        iterateChildrenConst(nodep);
    }
    void visit(AstCReturn* nodep) override {
        UASSERT_OBJ(m_impOnly, nodep, "Return outside of implementation file");
        UASSERT_OBJ(!alreadyVisited(nodep), nodep, "Visited same return twice");
        iterateConst(nodep->lhsp()->dtypep());
    }
    void visit(AstNodeDType* nodep) override {
        if (alreadyVisited(nodep)) return;  // Process once
        if (nodep->virtRefDTypep()) iterateConst(nodep->virtRefDTypep());
        if (nodep->virtRefDType2p()) iterateConst(nodep->virtRefDType2p());
        if (nodep->skipRefp() != nodep) iterateConst(nodep->skipRefp());

        // Add a CUse for every struct that requires a declaration
        AstNodeUOrStructDType* const stypep = VN_CAST(nodep, NodeUOrStructDType);
        if (stypep && stypep->classOrPackagep()) {
            addNewUse(nodep, VUseType::INT_INCLUDE, stypep->classOrPackagep());
            iterateChildrenConst(stypep);
        } else if (const AstIfaceRefDType* const ifacep = VN_CAST(nodep, IfaceRefDType)) {
            addNewUse(nodep, VUseType::INT_FWD_CLASS, ifacep->ifaceViaCellp());
        }
    }
    void visit(AstNode* nodep) override {
        if (alreadyVisited(nodep)) return;  // Process once
        if (nodep->dtypep()) iterateConst(nodep->dtypep());
        iterateChildrenConst(nodep);
    }
    void visit(AstCell* nodep) override {
        if (alreadyVisited(nodep)) return;  // Process once
        if (nodep->modp()->isConstPool()) return;  // Special emit rules
        // Currently no IMP_INCLUDE because we include __Syms which has them all
        addNewUse(nodep, VUseType::INT_FWD_CLASS, nodep->modp());
        iterateChildrenConst(nodep);
    }

public:
    // CONSTRUCTORS
    explicit CUseVisitor(AstNodeModule* modp)
        : m_modp{modp} {
        if (modp->isConstPool()) {
            // Constant pool has no header file, so all its uses are implementation includes
            VL_RESTORER(m_impOnly);
            m_impOnly = true;
            // Only variables' dtypes need visiting, values use the same types; avoids walking
            // large tables
            for (const AstNode* const nodep : modp->stmtspList()) {
                if (const AstVar* const varp = VN_CAST(nodep, Var)) iterateConst(varp->dtypep());
            }
        } else {
            iterateConst(modp);
        }
        uint64_t statFwdDeclarations = 0;
        uint64_t statIntIncludes = 0;
        uint64_t statImplIncludes = 0;
        for (const auto& used : m_didUse) {
            AstCUse* const newp = new AstCUse{used.second.m_flp, used.second.m_useType, used.first,
                                              used.second.m_precompiledLibIdx};
            m_modp->addStmtsp(newp);
            UINFO(8, "Insert " << newp);
            if (newp->useType().containsAny(VUseType::INT_FWD_CLASS)) ++statFwdDeclarations;
            if (newp->useType().containsAny(VUseType::INT_INCLUDE)) ++statIntIncludes;
            if (newp->useType().containsAny(VUseType::IMP_INCLUDE)) ++statImplIncludes;
        }

        V3Stats::addStatSum("CUse, Interface class forward declarations", statFwdDeclarations);
        V3Stats::addStatSum("CUse, Interface includes", statIntIncludes);
        V3Stats::addStatSum("CUse, Implementation includes", statImplIncludes);
    }
    ~CUseVisitor() override = default;
    VL_UNCOPYABLE(CUseVisitor);
};

//######################################################################
// Class class functions

void V3CUse::cUseAll() {
    UINFO(2, __FUNCTION__ << ":");
    // Call visitor separately for each module, so visitor state is cleared
    for (AstNodeModule* const modp : v3Global.rootp()->modulespList()) {
        // Insert under this module; someday we should e.g. make Ast
        // for each output file and put under that
        CUseVisitor{modp};
    }
    V3Global::dumpCheckGlobalTree("cuse", 0, dumpTreeEitherLevel() >= 3);
}
