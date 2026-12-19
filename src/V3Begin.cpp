// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Removal of named begin blocks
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
// V3Begin's Transformations:
//
// Each module:
//      Look for BEGINs
//          BEGIN(VAR...) -> VAR ... {renamed}
//      FOR -> WHILEs
//      Move static function variables and their AstInitialStatic blocks before a function
//
// There are two scopes; named BEGINs change %m and variable scopes.
// Unnamed BEGINs change only variable, not $display("%m") scope.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Begin.h"

#include "V3ConstPool.h"
#include "V3Stats.h"
#include "V3String.h"
#include "V3UniqueNames.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################

class BeginVisitor final : public VNVisitor {
    // NODE STATE
    // AstNode::user1      -> bool, mark processed to avoid repeated traversals
    // AstVar::user2p      -> AstVarRef*, const pool entry of a parameter
    const VNUser1InUse m_user1InUse;
    const VNUser2InUse m_user2InUse;

    // STATE - nodes to fix up at the end, when all renames are done
    std::vector<AstNodeVarRef*> m_paramRefps;  // References to parameters
    std::vector<AstMemberRef*> m_paramMemberRefps;  // Member references to parameters
    std::vector<AstNodeFTaskRef*> m_ftaskRefps;  // References to tasks
    std::vector<AstIfaceRefDType*> m_ifaceRefDTypeps;  // Interface types of cells

    // STATE - for current visit position (use VL_RESTORER)
    AstNodeModule* m_modp = nullptr;  // Current module
    AstCellInline* m_inlinesp = nullptr;  // AstCellInlines to add to m_modp
    AstNodeFTask* m_ftaskp = nullptr;  // Current function/task
    AstNodeProcedure* m_procedurep = nullptr;  // Current procedure
    AstNode* m_liftedp = nullptr;  // Local nodes we are lifting into m_ftaskp
    string m_displayScope;  // Name of %m in $display/AstScopeName
    string m_namedScope;  // Name of begin blocks above us
    string m_ftaskNamedScope;  // m_namedScope outside of current function/task
    string m_unnamedScope;  // Name of begin blocks, including unnamed blocks
    int m_ifDepth = 0;  // Current if depth
    bool m_skipBeginInHierName = false;  // Does the begin name have to be skipped in hierarchical
                                         // names (false if not or if we are not inside begin)

    // METHODS

    string dot(const string& a, const string& b) { return VString::dot(a, "__DOT__", b); }

    void dotNames(const std::string& name, FileLine* const flp, const char* const blockName) {
        UINFO(8, "nname " << m_namedScope);
        // If unneeded unnamed block, whatever that means :)
        if (name == "") return;

        // Create data for dotted variable resolution
        std::string dottedname = name + "__DOT__";  // So always found
        std::string::size_type pos;
        while ((pos = dottedname.find("__DOT__")) != std::string::npos) {
            const std::string ident = dottedname.substr(0, pos);
            dottedname = dottedname.substr(pos + std::strlen("__DOT__"));
            if (name != "") {
                m_displayScope = dot(m_displayScope, ident);
                m_namedScope = dot(m_namedScope, ident);
            }
            m_unnamedScope = dot(m_unnamedScope, ident);
            // Create CellInline for dotted var resolution
            if (!m_ftaskp) {
                AstCellInline* const inlinep = new AstCellInline{flp, m_unnamedScope, blockName};
                m_inlinesp = AstNode::addNextNull(m_inlinesp, inlinep);
            }
        }
    }

    void liftNode(AstNode* nodep) {
        nodep->unlinkFrBack();
        if (m_ftaskp) {
            // AstBegin under ftask, just move into the ftask
            if (!m_liftedp) {
                m_liftedp = nodep;
            } else {
                m_liftedp->addNext(nodep);
            }
        } else {
            // Move to module
            m_modp->addStmtsp(nodep);
        }
    }

    void moveToConstPool(AstNodeExpr* nodep, AstVar* varp) {
        // Parameters are constants, so repoint references to a constant pool entry.
        // The variable itself stays, e.g. for VPI, until V3Dead finds it unused.
        if (!varp->user2p()) {
            AstNodeExpr* const valuep = VN_AS(varp->valuep(), NodeExpr);
            UASSERT_OBJ(valuep, varp, "Parameter without a value");
            UASSERT_OBJ(valuep->isConstantTree(), varp, "Parameter with a non-constant value");
            AstVarRef* const refp = V3ConstPool::find(valuep);
            pushDeletep(refp);  // Always cloned, delete at the end
            varp->user2p(refp);
        }
        AstNode* const newp = varp->user2p()->cloneTree(false);
        newp->fileline(nodep->fileline());
        nodep->replaceWithKeepDType(newp);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }

    // VISITORS
    void visit(AstForeach* nodep) override {
        if (nodep->user1SetOnce()) return;
        VL_DO_DANGLING(V3Begin::convertToWhile(nodep), nodep);
    }
    void visit(AstNodeModule* nodep) override {
        if (nodep->user1SetOnce()) return;
        VL_RESTORER(m_modp);
        m_modp = nodep;
        // Rename it (e.g. class under a generate)
        if (m_unnamedScope != "") {
            nodep->name(dot(m_unnamedScope, nodep->name()));
            UINFO(8, "     rename to " << nodep->name());
        }
        VL_RESTORER_CLEAR(m_displayScope);
        VL_RESTORER_CLEAR(m_namedScope);
        VL_RESTORER_CLEAR(m_unnamedScope);
        VL_RESTORER(m_inlinesp);
        m_inlinesp = nullptr;
        iterateChildren(nodep);
        // Must be parsed before any AstCells, so put them first
        nodep->prependStmtsp(m_inlinesp);
    }
    void visit(AstNodeProcedure* nodep) override {
        if (nodep->user1SetOnce()) return;
        VL_RESTORER(m_procedurep);
        m_procedurep = nodep;
        iterateChildren(nodep);
    }
    void visit(AstNodeFTask* nodep) override {
        if (nodep->user1SetOnce()) return;
        UINFO(8, "  " << nodep);
        // Rename it
        if (m_unnamedScope != "") {
            nodep->name(dot(m_unnamedScope, nodep->name()));
            UINFO(8, "     rename to " << nodep->name());
        }
        // BEGIN wrapping a function rename that function, but don't affect
        // the inside function's variables.  We then restart with empty
        // naming; so that any begin's inside the function will rename
        // inside the function.
        // Process children
        VL_RESTORER_COPY(m_displayScope);
        VL_RESTORER(m_ftaskp);
        VL_RESTORER(m_liftedp);
        VL_RESTORER_CLEAR(m_ftaskNamedScope);
        m_ftaskNamedScope = m_namedScope;
        VL_RESTORER_CLEAR(m_namedScope);
        VL_RESTORER_CLEAR(m_unnamedScope);
        m_displayScope = dot(m_displayScope, nodep->name());

        m_ftaskp = nodep;
        m_liftedp = nullptr;
        iterateChildren(nodep);
        nodep->foreach([&](AstInitialStatic* const initp) {
            initp->unlinkFrBack();
            m_ftaskp->addHereThisAsNext(initp);
        });
        // Place lifted nodes at beginning of declsp, so Var nodes appear before referenced
        nodep->prependDeclsp(m_liftedp);
    }
    void visit(AstGenBlock* nodep) override {
        if (nodep->user1SetOnce()) return;
        // GenBlocks were only useful in variable creation, change names and delete
        UINFO(8, "  " << nodep);
        VL_RESTORER_COPY(m_displayScope);
        VL_RESTORER_COPY(m_namedScope);
        VL_RESTORER_COPY(m_unnamedScope);
        dotNames(nodep->name(), nodep->fileline(), "__BEGIN__");
        iterateAndNextNull(nodep->itemsp());
        // Repalce node with body then delete
        if (AstNode* const itemsp = nodep->itemsp()) {
            nodep->addNextHere(itemsp->unlinkFrBackWithNext());
        }
        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
    }
    void visit(AstFork* nodep) override {
        if (nodep->user1SetOnce()) return;
        VL_RESTORER_COPY(m_displayScope);
        VL_RESTORER_COPY(m_namedScope);
        VL_RESTORER_COPY(m_unnamedScope);
        dotNames(nodep->name(), nodep->fileline(), "__FORK__");
        iterateChildren(nodep);
        if (AstNode* const declsp = nodep->declsp()) {
            // Only blocks made after V3LinkDot keep declarations to here, in functions; lift them
            // to the function
            UASSERT_OBJ(m_ftaskp, nodep, "Unlifted declarations outside a function");
            m_liftedp = AstNode::addNextNull(m_liftedp, declsp->unlinkFrBackWithNext());
        }
        AstNode* addsp = nullptr;
        if (AstNode* const stmtsp = nodep->stmtsp()) {
            stmtsp->unlinkFrBackWithNext();
            addsp = AstNode::addNext(addsp, stmtsp);
        }
        if (addsp) nodep->addHereThisAsNext(addsp);
        nodep->name("");
    }
    void visit(AstBegin* nodep) override {
        if (nodep->user1SetOnce()) return;
        // Begin blocks were only useful in variable creation, change names and delete
        UINFO(8, "  " << nodep);
        VL_RESTORER(m_skipBeginInHierName);
        VL_RESTORER_COPY(m_displayScope);
        VL_RESTORER_COPY(m_namedScope);
        VL_RESTORER_COPY(m_unnamedScope);
        m_skipBeginInHierName = nodep->skipInHierName();
        if (!m_skipBeginInHierName) dotNames(nodep->name(), nodep->fileline(), "__BEGIN__");
        iterateChildren(nodep);

        // Cleanup
        if (AstNode* const declsp = nodep->declsp()) {
            // Only blocks made after V3LinkDot keep declarations to here, in functions; lift them
            // to the function
            UASSERT_OBJ(m_ftaskp, nodep, "Unlifted declarations outside a function");
            m_liftedp = AstNode::addNextNull(m_liftedp, declsp->unlinkFrBackWithNext());
        }
        AstNode* addsp = nullptr;
        if (AstNode* const stmtsp = nodep->stmtsp()) {
            stmtsp->unlinkFrBackWithNext();
            addsp = AstNode::addNext(addsp, stmtsp);
        }
        if (addsp) {
            nodep->replaceWith(addsp);
        } else {
            nodep->unlinkFrBack();
        }
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstVar* nodep) override {
        if (nodep->user1SetOnce()) return;
        // If static variable, move it outside a function.
        if (nodep->lifetime().isStatic() && m_ftaskp) {
            const std::string newName
                = m_ftaskp->name() + "__Vstatic__" + dot(m_unnamedScope, nodep->name());
            if (nodep->isIO()) {
                if (nodep->direction().isRef()) {
                    nodep->v3error(
                        "It is illegal to use argument passing by reference for subroutines with "
                        "a lifetime of static (IEEE 1800-2023 13.5.2)");
                }
                // Create a port that is used for passing value between argument and static
                // variable
                AstVar* const portp = nodep->cloneTreePure(false);
                nodep->replaceWith(portp);
                // The clone has user1 set, as cloning copies it, so the port is skipped when
                // visited next in place of this variable. So visit its children here.
                iterateChildren(portp);

                FileLine* const flp = nodep->fileline();

                // Copy in
                if (nodep->isInput() || nodep->isInout()) {
                    m_ftaskp->prependStmtsp(
                        new AstAssign{flp, new AstVarRef{flp, nodep, VAccess::WRITE},
                                      new AstVarRef{flp, portp, VAccess::READ}});
                }

                // Copy out
                if (nodep->isWritable()) {
                    m_ftaskp->addStmtsp(new AstAssign{flp,
                                                      new AstVarRef{flp, portp, VAccess::WRITE},
                                                      new AstVarRef{flp, nodep, VAccess::READ}});
                }
            } else {
                nodep->unlinkFrBack();
            }
            nodep->name(newName);
            m_ftaskp->addHereThisAsNext(nodep);
            nodep->funcLocal(false);
        } else if (m_unnamedScope != "" || m_skipBeginInHierName) {
            // Rename it
            nodep->name(dot(m_unnamedScope, nodep->name()));
            // Move it under enclosing tree
            liftNode(nodep);
        }
        // Only now, as the port cloned above would otherwise copy user1 of the visited children
        iterateChildren(nodep);
    }
    void visit(AstInitialAutomaticStmt* nodep) override {
        if (nodep->user1SetOnce()) return;
        // Automatic sets go at the current location
        nodep->replaceWith(nodep->stmtsp()->unlinkFrBackWithNext());
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstInitialStaticStmt* nodep) override {
        if (nodep->user1SetOnce()) return;
        // As we moved static variables, move static initializers too
        AstNode* wasUnderp = m_ftaskp;
        if (!m_ftaskp) wasUnderp = m_procedurep;
        if (wasUnderp) {
            if (nodep->stmtsp()) {
                AstNode* const newp = new AstInitialStatic{
                    nodep->fileline(), nodep->stmtsp()->unlinkFrBackWithNext()};
                wasUnderp->addHereThisAsNext(newp);
                iterateChildren(newp);
            }
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
        } else {
            nodep->v3fatalSrc("InitialStaticStmt under unexpected grand-parent");
        }
    }
    void visit(AstTypedef* nodep) override {
        if (nodep->user1SetOnce()) return;
        // Lift out of functions too, as later passes expect typedefs only under the module
        const std::string scope
            = m_ftaskp ? dot(m_ftaskp->name(), m_unnamedScope) : m_unnamedScope;
        if (scope.empty()) return;
        // Rename it
        nodep->name(dot(scope, nodep->name()));
        // Move it under enclosing module
        m_modp->addStmtsp(nodep->unlinkFrBack());
    }
    void visit(AstCell* nodep) override {
        if (nodep->user1SetOnce()) return;
        UINFO(8, "   CELL " << nodep);
        if (m_namedScope != "") {
            // Rename it
            nodep->name(dot(m_namedScope, nodep->name()));
            UINFO(8, "     rename to " << nodep->name());
            // Move to module
            nodep->unlinkFrBack();
            m_modp->addStmtsp(nodep);
        }
        iterateChildren(nodep);
    }
    void visit(AstVarRef* nodep) override {
        if (nodep->user1SetOnce()) return;
        if (nodep->varp()->isParam()) m_paramRefps.push_back(nodep);
    }
    void visit(AstVarXRef* nodep) override {
        if (nodep->user1SetOnce()) return;
        if (nodep->varp()->isParam()) m_paramRefps.push_back(nodep);
        const std::string& scope = m_ftaskp ? m_ftaskNamedScope : m_namedScope;
        if (scope != "" && nodep->inlinedDots() == "") nodep->inlinedDots(scope);
    }
    void visit(AstMemberRef* nodep) override {
        if (nodep->user1SetOnce()) return;
        if (nodep->varp()->isParam()) m_paramMemberRefps.push_back(nodep);
        iterateChildren(nodep);
    }
    void visit(AstNodeFTaskRef* nodep) override {
        if (nodep->user1SetOnce()) return;
        m_ftaskRefps.push_back(nodep);
        const std::string& scope = m_ftaskp ? m_ftaskNamedScope : m_namedScope;
        if (scope != "" && nodep->inlinedDots() == "") nodep->inlinedDots(scope);
        iterateChildren(nodep);
    }
    void visit(AstIfaceRefDType* nodep) override {
        if (nodep->user1SetOnce()) return;
        if (nodep->cellp()) m_ifaceRefDTypeps.push_back(nodep);
        iterateChildren(nodep);
    }
    void visit(AstScopeName* nodep) override {
        if (nodep->user1SetOnce()) return;
        // If there's a %m in the display text, we add a special node that will contain the name()
        // Similar code in V3Inline
        // DPI svGetScope doesn't include function name, but %m does
        const std::string scname = nodep->forFormat() ? m_displayScope : m_namedScope;
        // To keep correct visual order, must add before exising
        if (!scname.empty()) nodep->scopeAttr("__DOT__"s + scname + nodep->scopeAttr());
        iterateChildren(nodep);
    }
    void visit(AstNodeCoverDecl* nodep) override {
        if (nodep->user1SetOnce()) return;
        // Don't need to fix path in coverage statements, they're not under
        // any BEGINs, but V3Coverage adds them all under the module itself.
        iterateChildren(nodep);
    }
    void visit(AstCase* nodep) override {
        if (nodep->user1SetOnce()) return;
        iterateChildren(nodep);
    }
    // VISITORS - LINT CHECK
    void visit(AstIf* nodep) override {
        if (nodep->user1SetOnce()) return;
        // Check IFDEPTH warning - could be in other transform files if desire
        VL_RESTORER(m_ifDepth);
        if (m_ifDepth == -1 || v3Global.opt.ifDepth() < 1) {  // Turned off
        } else if (nodep->uniquePragma() || nodep->unique0Pragma() || nodep->priorityPragma()) {
            m_ifDepth = -1;
        } else if (++m_ifDepth > v3Global.opt.ifDepth()) {
            nodep->v3warn(IFDEPTH,
                          "Deep 'if' statement; suggest unique/priority to avoid slow logic");
            nodep->fileline()->modifyWarnOff(V3ErrorCode::IFDEPTH, true);  // Warn only once
            m_ifDepth = -1;
        }
        iterateChildren(nodep);
    }
    void visit(AstNode* nodep) override {
        if (nodep->user1SetOnce()) return;
        iterateChildren(nodep);
    }

    // CONSTRUCTORS
    explicit BeginVisitor(AstNetlist* nodep) {
        iterate(nodep);
        // Fix up references, now that all renames are done
        for (AstNodeVarRef* const refp : m_paramRefps) moveToConstPool(refp, refp->varp());
        for (AstMemberRef* const refp : m_paramMemberRefps) moveToConstPool(refp, refp->varp());
        for (AstNodeFTaskRef* const refp : m_ftaskRefps) refp->name(refp->taskp()->name());
        for (AstIfaceRefDType* const dtypep : m_ifaceRefDTypeps) {
            dtypep->cellName(dtypep->cellp()->name());
        }
    }

public:
    static void apply(AstNetlist* nodep) { BeginVisitor{nodep}; }
};

//######################################################################
// Task class functions

void V3Begin::debeginAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    BeginVisitor::apply(nodep);
    V3Global::dumpCheckGlobalTree("begin", 0, dumpTreeEitherLevel() >= 3);
}

static AstNodeStmt* createForeachLoop(AstForeach* /*nodep*/, AstBegin* blockp, AstNodeStmt* bodysp,
                                      bool arrayMayResize, AstNodeExpr* subfromp, AstVar* varp,
                                      AstNodeExpr* leftp, AstNodeExpr* rightp, VNType nodeType) {
    FileLine* const fl = varp->fileline();
    AstNodeExpr* varRefp = new AstVarRef{fl, varp, VAccess::READ};
    AstNodeExpr* condp;
    bool inc = true;
    switch (nodeType) {
    case VNType::LteS: condp = new AstLteS{fl, varRefp, rightp}; break;
    case VNType::Lt: condp = new AstLt{fl, varRefp, rightp}; break;
    case VNType::GteS:
        condp = new AstGteS{fl, varRefp, rightp};
        inc = false;
        break;
    default: varp->v3fatalSrc("Missing comparison handling"); break;
    }
    AstNodeExpr* incp;
    if (inc)
        incp = new AstAdd{fl, varRefp->cloneTree(false), new AstConst{fl, 1}};
    else
        incp = new AstSub{fl, varRefp->cloneTree(false), new AstConst{fl, 1}};

    AstLoop* const loopp = new AstLoop{fl};
    loopp->addStmtsp(new AstLoopTest{fl, loopp, condp});
    AstVar* sizeVarp = nullptr;
    AstNodeExpr* sizeGetp = nullptr;
    if (arrayMayResize) {
        sizeVarp = new AstVar{fl, VVarType::BLOCKTEMP, varp->name() + "__Vloopsize",
                              varp->findUInt32DType()};
        sizeVarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
        sizeVarp->funcLocal(varp->isFuncLocal());
        sizeVarp->usedLoopIdx(true);  // Not technically an index, but used only inside loop
        blockp->addDeclsp(sizeVarp);
        sizeGetp
            = new AstCMethodHard{fl, subfromp->cloneTreePure(false), VCMethod::DYN_SIZE, nullptr};
        sizeGetp->dtypeSetUInt32();
        loopp->addStmtsp(new AstAssign{fl, new AstVarRef{fl, sizeVarp, VAccess::WRITE}, sizeGetp});
    }
    loopp->addStmtsp(bodysp);
    AstNodeStmt* incStmtp = new AstAssign{fl, new AstVarRef{fl, varp, VAccess::WRITE}, incp};
    if (arrayMayResize) {
        incStmtp = new AstIf{fl,
                             new AstLte{fl, new AstVarRef{fl, sizeVarp, VAccess::READ},
                                        sizeGetp->cloneTreePure(false)},
                             incStmtp};
    }
    loopp->addStmtsp(incStmtp);
    // New statements for outer loop
    AstNodeStmt* const stmtsp = new AstAssign{fl, new AstVarRef{fl, varp, VAccess::WRITE}, leftp};
    stmtsp->addNext(loopp);
    return stmtsp;
}
static AstNodeStmt* createForeachLoopRanged(AstForeach* nodep, AstBegin* blockp,
                                            AstNodeStmt* bodysp, AstNodeExpr* subfromp,
                                            AstVar* varp, const VNumRange& declRange) {
    FileLine* const fl = varp->fileline();
    V3Number left{nodep, 32};
    V3Number right{nodep, 32};
    left.isSigned(true);
    right.isSigned(true);
    left.setLongS(declRange.left());
    right.setLongS(declRange.right());
    AstNodeExpr* const leftp = new AstConst{fl, left};
    AstNodeExpr* const rightp = new AstConst{fl, right};
    return createForeachLoop(nodep, blockp, bodysp, false /*fixed array size*/, subfromp, varp,
                             leftp, rightp,
                             declRange.left() <= declRange.right() ? VNType::LteS : VNType::GteS);
}
static AstNodeStmt* createForeachAssoc(FileLine* fl, AstBegin* blockp, AstVar* varp,
                                       AstNodeExpr* subfromp, AstNodeDType* fromDtp,
                                       AstNodeStmt* bodyPointp) {
    AstVar* const next_varp  // Iterator containing next element (to handle mid-array delete)
        = new AstVar{fl, VVarType::BLOCKTEMP, varp->name() + "__Vnext", varp};
    next_varp->usedLoopIdx(true);
    next_varp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
    next_varp->funcLocal(varp->isFuncLocal());
    blockp->addDeclsp(next_varp);

    AstVar* const more_varp  // bool var. 0 = loop empty/done, 1 = continue with loop
        = new AstVar{fl, VVarType::BLOCKTEMP, varp->name() + "__Vmore", VFlagBitPacked{}, 1};
    more_varp->usedLoopIdx(true);  // Not technically an index, but used only inside loop
    more_varp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
    more_varp->funcLocal(varp->isFuncLocal());
    blockp->addDeclsp(more_varp);

    AstNodeExpr* const firstp
        = new AstCMethodHard{fl, subfromp->cloneTreePure(false), VCMethod::ASSOC_FIRST,
                             new AstVarRef{fl, next_varp, VAccess::READWRITE}};
    firstp->dtypeSetInt();
    AstNodeExpr* const nextp
        = new AstCMethodHard{fl, subfromp->cloneTreePure(false), VCMethod::ASSOC_NEXT,
                             new AstVarRef{fl, next_varp, VAccess::READWRITE}};
    nextp->dtypeSetInt();

    // _Vmore = array.first(__Vnext)
    AstNodeStmt* const loopp = new AstAssign{fl, new AstVarRef{fl, more_varp, VAccess::WRITE},
                                             new AstNeq{fl, new AstConst{fl, 0}, firstp}};

    // LOOP(if (!_Vmore) break;  ...)
    AstLoop* const lp = new AstLoop{fl};
    loopp->addNext(lp);
    lp->addStmtsp(new AstLoopTest{fl, lp, new AstVarRef{fl, more_varp, VAccess::READ}});

    // index = __Vnext
    lp->addStmtsp(new AstAssign{fl, new AstVarRef{fl, varp, VAccess::WRITE},
                                new AstVarRef{fl, next_varp, VAccess::READ}});
    // _Vmore = array.next(__Vnext)
    lp->addStmtsp(new AstAssign{fl, new AstVarRef{fl, more_varp, VAccess::WRITE},
                                new AstNeq{fl, new AstConst{fl, 0}, nextp}});
    lp->addStmtsp(bodyPointp);
    return loopp;
}

static bool arrayMayResizeCheck(AstNode* nodesp, AstVar* fromVarp) {
    // IEEE 1800-2023 12.7.3 "If the dimensions of a dynamically sized
    // array are changed while iterating over a foreach-loop construct, th
    // results are undefined".  However UVM calls delete within a foreach
    // in the uvm_reg code and in the tests, and expects the foreach to see
    // all elements post-delete.
    //
    // Cannot just check body for delete() because the body may call a
    // function that does a delete.  Cannot easily have the verilated_types
    // code set a flag on delete, because might be multiple foreach in
    // flight. Could use generation counter and each loop checks, but adds
    // time to every array modification. So, we assume if the array
    // shrinks, we should repeat the loop.
    if (!nodesp) return false;
    return nodesp->existsAndNext([&](const AstNode* nodep) -> bool {
        if (const AstNodeVarRef* varrefp = VN_CAST(nodep, NodeVarRef)) {
            // Any variable written, as might have indirect ref to array
            if (varrefp->access().isWriteOrRW()) {
                if (!fromVarp) return true;
                if (varrefp->varp() == fromVarp) return true;
            }
        }
        // No idea what a function might be doing
        if (VN_IS(nodep, MethodCall) || VN_IS(nodep, NodeFTaskRef)) return true;
        return false;
    });
}

AstNode* V3Begin::convertToWhile(AstForeach* nodep) {
    // UINFOTREE(1, nodep, "", "foreach-old");
    const AstForeachHeader* const headerp = nodep->headerp();
    AstNodeExpr* const fromp = headerp->fromp();
    UASSERT_OBJ(fromp->dtypep(), fromp, "Missing data type");
    AstVar* const fromVarp = VN_IS(fromp, VarRef) ? VN_CAST(fromp, VarRef)->varp() : nullptr;
    AstNodeDType* fromDtp = fromp->dtypep()->skipRefp();
    const bool arrayMayResize = arrayMayResizeCheck(nodep->bodyp(), fromVarp);
    // Split into for loop, in a block declaring the loop variables
    AstBegin* const blockp = new AstBegin{nodep->fileline(), "", nullptr, true};
    // We record where the body needs to eventually go with bodyPointp
    AstNodeStmt* const bodyPointp
        = new AstBegin{nodep->fileline(), "[EditWrapper]", nullptr, false};
    blockp->addStmtsp(bodyPointp);
    // subfromp used to traverse each dimension of multi-d variable-sized unpacked array (queue,
    // dyn-arr and associative-arr)
    AstNodeExpr* subfromp = fromp->cloneTreePure(false);
    // Major dimension first
    for (AstNode* const argsp : headerp->elementspList()) {
        const bool empty = VN_IS(argsp, Empty);
        AstVar* const varp = VN_CAST(argsp, Var);
        UASSERT_OBJ(varp || empty, argsp, "Missing foreach loop variable");
        if (varp) varp->unlinkFrBack()->usedLoopIdx(true);
        UASSERT_OBJ(fromDtp, argsp, "more loop vars than dimensions");
        fromDtp = fromDtp->skipRefp();

        FileLine* const fl = argsp->fileline();
        if (varp) {
            blockp->addDeclsp(varp);
            AstNodeStmt* loopp = nullptr;
            VNRelinker handle;
            bodyPointp->unlinkFrBack(&handle);
            if (const AstNodeArrayDType* const adtypep = VN_CAST(fromDtp, NodeArrayDType)) {
                loopp = createForeachLoopRanged(nodep, blockp, bodyPointp, subfromp, varp,
                                                adtypep->declRange());
                if (VN_IS(adtypep, UnpackArrayDType)) {
                    // Descend so later queue/dynamic/associative dimensions see this element.
                    // ArraySel indices are zero based, the loop variable is in the declared range
                    AstNodeExpr* indexp = new AstVarRef{fl, varp, VAccess::READ};
                    if (const int lo = adtypep->declRange().lo()) {
                        V3Number loNum{nodep, 32};
                        loNum.isSigned(true);
                        loNum.setLongS(lo);
                        indexp = new AstSub{fl, indexp, new AstConst{fl, loNum}};
                        indexp->dtypeSetInt();
                    }
                    subfromp = new AstArraySel{fl, subfromp, indexp};
                }
            } else if (const AstBasicDType* const adtypep = VN_CAST(fromDtp, BasicDType)) {
                if (adtypep->isString()) {
                    AstConst* const leftp = new AstConst{fl, 0};
                    AstNodeExpr* const rightp = new AstLenN{fl, fromp->cloneTreePure(false)};
                    loopp = createForeachLoop(nodep, blockp, bodyPointp, arrayMayResize, subfromp,
                                              varp, leftp, rightp, VNType::Lt);
                } else {
                    UASSERT_OBJ(adtypep->isRanged(), varp, "foreach on basic " << adtypep);
                    loopp = createForeachLoopRanged(nodep, blockp, bodyPointp, subfromp, varp,
                                                    adtypep->declRange());
                }
            } else if (const AstStructDType* const sdtypep = VN_CAST(fromDtp, StructDType)) {
                // Packed struct, as a [n-1:0] vector (unpacked is rejected in V3Width)
                UASSERT_OBJ(sdtypep->packed(), nodep, "foreach on unpacked " << sdtypep);
                loopp = createForeachLoopRanged(nodep, blockp, bodyPointp, subfromp, varp,
                                                sdtypep->declRange());
            } else if (VN_IS(fromDtp, DynArrayDType) || VN_IS(fromDtp, QueueDType)) {
                AstConst* const leftp = new AstConst{fl, 0};
                AstNodeExpr* const rightp
                    = new AstCMethodHard{fl, subfromp->cloneTreePure(false), VCMethod::DYN_SIZE};
                AstVarRef* varRefp = new AstVarRef{fl, varp, VAccess::READ};
                rightp->dtypeSetInt();
                rightp->protect(false);
                loopp = createForeachLoop(nodep, blockp, bodyPointp, arrayMayResize, subfromp,
                                          varp, leftp, rightp, VNType::Lt);
                if (VN_IS(fromDtp, DynArrayDType)) {
                    subfromp = new AstDynArraySel{fl, subfromp, varRefp};
                } else {
                    subfromp = new AstQueueSel{fl, subfromp, varRefp};
                }
            } else if (VN_IS(fromDtp, AssocArrayDType) || VN_IS(fromDtp, WildcardArrayDType)) {
                // Make this: var KEY_TYPE index;
                //            bit index__Vfirst;
                //            index__Vfirst = 0;
                //            if (0 != array.first(index))
                //                 do body while (index__Vfirst || 0 != array.next(index))
                loopp = createForeachAssoc(fl, blockp, varp, subfromp, fromDtp, bodyPointp);
                AstVarRef* varRefp = new AstVarRef{fl, varp, VAccess::READ};
                if (VN_IS(fromDtp, AssocArrayDType)) {
                    subfromp = new AstAssocSel{fl, subfromp, varRefp};
                } else {
                    subfromp = new AstWildcardSel{fl, subfromp, varRefp};
                }
            }
            UASSERT_OBJ(loopp, argsp, "unable to foreach " << fromDtp);
            // New loop goes UNDER previous loop
            handle.relink(loopp);
        }
        // Prep for next
        fromDtp = fromDtp->subDTypep();
    }
    VL_DO_DANGLING(subfromp->deleteTree(), subfromp);
    // The parser validates we don't have "foreach (array[,,,])"
    AstNodeStmt* const bodyp = nodep->bodyp();
    if (!blockp->declsp()) {
        nodep->v3warn(NOEFFECT, "foreach with no loop variable has no effect");
        VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        VL_DO_DANGLING(blockp->deleteTree(), blockp);
        return nullptr;
    }
    if (bodyp) {
        bodyPointp->replaceWith(bodyp->unlinkFrBackWithNext());
    } else {
        bodyPointp->unlinkFrBack();
    }
    VL_DO_DANGLING(bodyPointp->deleteTree(), bodyPointp);
    nodep->replaceWith(blockp);
    VL_DO_DANGLING(nodep->deleteTree(), nodep);
    // UINFOTREE(1, blockp, "", "foreach-new");
    return blockp;
}
