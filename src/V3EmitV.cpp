// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Emit Verilog from tree
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2004-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************

#include "V3PchAstMT.h"

#include "V3EmitV.h"

#include "V3EmitCBase.h"
#include "V3PrecompiledLib.h"
#include "V3String.h"

#include <unordered_map>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

// ######################################################################
//  Emit statements and expressions

class EmitVBaseVisitorConst VL_NOT_FINAL : public VNVisitorConst {
    // STATE - across all visitors
    const bool m_suppressUnknown;  // Do not error on unknown node

    // STATE - for current visit position (use VL_RESTORER)
    AstSenTree* m_sentreep = nullptr;  // Domain for printing one a ALWAYS under a ACTIVE
    bool m_suppressSemi = false;  // Non-statement, don't print ;
    bool m_suppressVarSemi = false;  // Suppress emitting semicolon for AstVars
    bool m_suppressSampled = false;  // Suppress emitting sampled in assertion properties
    bool m_arrayPost = false;  // Print array information that goes after identifier (vs after)
    bool m_prefixed = true;  // Whether constants need to be prefixed
    std::deque<AstNodeArrayDType*> m_packedps;  // Packed arrays to print with BasicDType
    std::unordered_map<AstJumpBlock*, size_t> m_labelNumbers;  // Label numbers for JumpBlocks
    AstClass* m_activeClassp = nullptr;  // Current active class
    // METHODS
    virtual void puts(const string& str) = 0;
    virtual void putbs(const string& str) = 0;
    virtual void putfs(AstNode* nodep, const string& str) = 0;  // Fileline and node %% mark
    virtual void putqs(AstNode* nodep, const string& str) = 0;  // Fileline quiet w/o %% mark
    virtual void putsNoTracking(const string& str) = 0;
    virtual void putsQuoted(const string& str) {
        // Quote \ and " for use inside C programs
        // Don't use to quote a filename for #include - #include doesn't \ escape.
        // Duplicate in V3File - here so we can print to string
        putsNoTracking("\"");
        putsNoTracking(V3OutFormatter::quoteNameControls(str));
        putsNoTracking("\"");
    }

    // 'const int x[2]' nests the ConstDType inside the array dtype, and V3Width sets
    // AstVar::isConst only when it is outermost
    static bool isConstDecl(const AstVar* varp) {
        if (varp->isConst()) return true;
        for (const AstNodeDType* dtp = varp->subDTypep(); dtp;) {
            if (VN_IS(dtp, ConstDType)) return true;
            const AstNodeDType* const subp = dtp->subDTypep();
            // Prevent possible infinite loop
            if (subp == dtp) break;
            dtp = subp;
        }
        return false;
    }
    void iterateAndCommaConstNull(AstNode* nodesp) {
        for (AstNode* const nodep : VNList<AstNode>{nodesp}) {
            iterateConst(nodep);
            if (nodep->nextp()) puts(", ");
        }
    }
    void emitPacked() {
        for (AstNodeArrayDType* packedp : m_packedps) {
            puts(" ");
            iterateConstNull(packedp->rangep());
        }
        m_packedps.clear();
    }
    void emitNodesWithText(AstNode* nodesp, bool tracking, const std::string& separator) {
        for (AstNode* const nodep : VNList<AstNode>{nodesp}) {
            if (const AstText* const textp = VN_CAST(nodep, Text)) {
                if (tracking) {
                    puts(textp->text());
                } else {
                    putsNoTracking(textp->text());
                }
            } else {
                iterateConst(nodep);
            }
            if (nodep->nextp()) puts(separator);
        }
    }
    void emitDType(AstNodeDType* dtp) {
        VL_RESTORER(m_arrayPost);
        m_arrayPost = false;
        iterateConst(dtp);
        m_arrayPost = true;
        iterateConst(dtp);
    }
    void emitInitValue(AstNode* valuep, const AstNodeDType* declDTypep) {
        VL_RESTORER(m_arrayPost);
        m_arrayPost = false;  // expression context: dtype visitors must print
        const AstNodeDType* const dtp = declDTypep->skipRefToEnumOrNullp();
        const AstConst* const constp = VN_CAST(valuep, Const);
        if (constp) {
            if (const AstEnumDType* const enump = VN_CAST(dtp, EnumDType)) {
                for (const AstEnumItem* itemp = enump->itemsp(); itemp;
                     itemp = VN_AS(itemp->nextp(), EnumItem)) {
                    const AstConst* const ivalp = VN_CAST(itemp->valuep(), Const);
                    if (ivalp && ivalp->num().isCaseEq(constp->num())) {
                        puts(itemp->verilogIdent());
                        return;
                    }
                }
            }
        }
        iterateConst(valuep);
    }
    void emitDpiImport(AstNodeFTask* nodep) {
        // 'import' must be in the same puts() call as 'function'/'task': V3OutFormatter
        // suppresses the block indent only while it sees both in one string
        string decl = "import \"DPI-C\" ";
        if (nodep->dpiPure()) {
            decl += "pure ";
        } else if (nodep->dpiContext()) {
            decl += "context ";
        }
        if (nodep->cname() != nodep->prettyName()) decl += nodep->cname() + " = ";
        decl += nodep->dpiTask() ? "task " : "function ";
        puts(decl);
        if (!nodep->dpiTask()) {
            if (AstVar* const fvp = nodep->fvarp()) {
                iterateConstNull(fvp->subDTypep());
                puts(" ");
            } else {
                puts("void ");
            }
        }
        puts(nodep->verilogIdent());
        puts("(");
        emitPortList(nodep);
        puts(");\n");
    }
    void emitDpiExport(AstNodeFTask* nodep) {
        puts("export \"DPI-C\" " + nodep->verilogKwd() + " ");
        putqs(nodep, nodep->verilogIdent() + ";\n");
    }
    void emitPortList(AstNodeFTask* nodep) {
        bool first = true;
        for (AstNode* const itemp : nodep->declspList()) {
            const AstVar* const portp = VN_CAST(itemp, Var);
            if (!portp || !portp->isIO()) continue;
            if (portp->isFuncReturn()) continue;
            if (!first) puts(", ");
            first = false;
            puts(portp->verilogKwd());
            puts(" ");
            {
                VL_RESTORER(m_arrayPost);
                m_arrayPost = false;
                iterateConstNull(portp->subDTypep());  // type before the name
                puts(" ");
                puts(portp->verilogIdent());
                m_arrayPost = true;
                iterateConstNull(portp->subDTypep());  // "[$]", "[]", "[string]", "[4]"
            }  // m_arrayPost restored: the default is an ordinary expression
            if (portp->valuep()) {
                puts(" = ");
                emitInitValue(portp->valuep(), portp->subDTypep());
            }
        }
    }
    // VISITORS
    void visit(AstNetlist* nodep) override { iterateAndNextConstNull(nodep->modulesp()); }
    void visit(AstNodeModule* nodep) override {
        putfs(nodep, nodep->verilogKwd() + " ");
        puts(nodep->verilogIdent());
        puts(";\n");
        iterateChildrenConst(nodep);
        putqs(nodep, "end" + nodep->verilogKwd() + "\n");
    }
    void visit(AstPackage* nodep) override {
        if (nodep->isDollarUnit()) {
            iterateChildrenConst(nodep);
            return;
        }
        putfs(nodep, nodep->verilogKwd() + " ");
        puts(nodep->verilogIdent());
        puts(";\n");
        iterateChildrenConst(nodep);
        putqs(nodep, "end" + nodep->verilogKwd() + "\n");
    }
    void visit(AstPort* nodep) override {}
    void visit(AstNodeFTask* nodep) override {
        if (nodep->dpiImport()) {
            emitDpiImport(nodep);
            return;
        }
        if (nodep->dpiExport()) emitDpiExport(nodep);
        string qual;
        if (nodep->isHideLocal()) {
            qual += "local ";
        } else if (nodep->isHideProtected()) {
            qual += "protected ";
        }
        if (nodep->isStatic()) qual += "static ";
        if (nodep->pureVirtual()) {
            qual = "pure virtual " + qual;  // A pure virtual is a declaration, never 'extern'
        } else {
            if (nodep->isVirtual()) qual += "virtual ";
            if (nodep->isExternProto()) qual = "extern " + qual;
        }

        putfs(nodep, qual + nodep->verilogKwd());
        puts(" ");
        if (VN_IS(nodep, Func) && !nodep->isConstructor()) {
            if (AstVar* const fvarp = nodep->fvarp()) {
                emitDType(fvarp->subDTypep());
            } else {
                puts("void");
            }
            puts(" ");
        }
        puts(nodep->isConstructor() ? "new" : nodep->verilogIdent());
        puts("(");
        emitPortList(nodep);
        puts(");\n");

        // A declaration has no body and no 'end...'
        if (nodep->prototype() || nodep->isExternProto() || nodep->pureVirtual()) return;

        // Only putfs the first time for each visitor; later for same node is putqs
        for (AstNode* const declp : nodep->declspList()) {
            if (declp == nodep->fvarp()) continue;
            // The ports were emitted above; emitting them here redeclares them
            const AstVar* const varp = VN_CAST(declp, Var);
            if (varp && varp->isIO()) continue;
            iterateConst(declp);
        }
        iterateAndNextConstNull(nodep->stmtsp());
        putqs(nodep, "end" + nodep->verilogKwd() + "\n");
    }
    void visit(AstNodeSchema* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        puts(" ");
        puts(nodep->verilogIdent());
        puts(";\n");
        iterateChildrenConst(nodep);
        putqs(nodep, "end" + nodep->verilogKwd() + "\n");
    }

    void visit(AstGenBlock* nodep) override {
        const std::string name = nodep->name().empty() ? "" : " : " + nodep->verilogIdent();
        putbs("/* generate */ begin" + name + '\n');
        iterateChildrenConst(nodep);
        puts("end" + name + '\n');
    }
    void visit(AstGenCase* nodep) override {
        putfs(nodep, "/* generate */ case (");
        iterateAndNextConstNull(nodep->exprp());
        puts(")\n");
        iterateAndNextConstNull(nodep->itemsp());
        putqs(nodep, "endcase\n");
    }
    void visit(AstGenCaseItem* nodep) override {
        if (nodep->condsp()) {
            iterateAndNextConstNull(nodep->condsp());
        } else {
            putbs("default");
        }
        iterateAndNextConstNull(nodep->itemsp());
    }
    void visit(AstGenFor* nodep) override {
        putfs(nodep, "/* generate */ for (");
        {
            VL_RESTORER(m_suppressSemi);
            m_suppressSemi = true;
            iterateAndNextConstNull(nodep->initsp());
            puts(";");
            iterateAndNextConstNull(nodep->condp());
            puts(";");
            iterateAndNextConstNull(nodep->incsp());
        }
        puts(") begin\n");
        iterateAndNextConstNull(nodep->itemsp());
        putqs(nodep, "end\n");
    }
    void visit(AstGenIf* nodep) override {
        putfs(nodep, "");
        puts("/* generate */ if (");
        iterateAndNextConstNull(nodep->condp());
        puts(") begin\n");
        iterateAndNextConstNull(nodep->thensp());
        if (nodep->elsesp()) {
            putqs(nodep, "end else begin\n");
            iterateAndNextConstNull(nodep->elsesp());
        }
        putqs(nodep, "end\n");
    }
    void visit(AstBegin* nodep) override {
        if (nodep->name() == "") {
            putbs("begin\n");
        } else {
            putbs("begin : " + nodep->verilogIdent() + "\n");
        }
        iterateChildrenConst(nodep);
        puts("end\n");
    }
    void visit(AstFork* nodep) override {
        if (nodep->name() == "") {
            putbs("fork\n");
        } else {
            putbs("fork : " + nodep->verilogIdent() + "\n");
        }
        iterateChildrenConst(nodep);
        puts(nodep->joinType().verilogKwd());
        puts("\n");
    }
    void visit(AstForkItem* nodep) override {
        putbs("begin\n");
        iterateChildrenConst(nodep);
        puts("end\n");
    }
    void visit(AstFinal* nodep) override {
        putfs(nodep, "final begin\n");
        iterateChildrenConst(nodep);
        putqs(nodep, "end\n");
    }
    void visit(AstInitial* nodep) override {
        putfs(nodep, "initial begin\n");
        iterateChildrenConst(nodep);
        putqs(nodep, "end\n");
    }
    void visit(AstInitialAutomatic* nodep) override { iterateChildrenConst(nodep); }
    void visit(AstInitialStatic* nodep) override { iterateChildrenConst(nodep); }
    void visit(AstInitialAutomaticStmt* nodep) override { iterateChildrenConst(nodep); }
    void visit(AstInitialStaticStmt* nodep) override { iterateChildrenConst(nodep); }
    void visit(AstAlways* nodep) override {
        if (nodep->keyword() == VAlwaysKwd::ASSERT_COVER) {
            iterateAndNextConstNull(nodep->stmtsp());
            return;
        }
        if (const AstAssignW* const ap = VN_CAST(nodep->stmtsp(), AssignW)) {
            if (!ap->nextp()) {
                putfs(nodep, "assign ");
                if (AstNode* const tcp = ap->timingControlp()) {
                    iterateAndNextConstNull(tcp);
                    putbs(" ");
                }
                iterateAndNextConstNull(ap->lhsp());
                putbs(" = ");
                iterateAndNextConstNull(ap->rhsp());
                if (!m_suppressSemi) puts(";\n");
                return;
            }
        }
        putfs(nodep, "always ");
        if (m_sentreep) {
            iterateAndNextConstNull(m_sentreep);
        }  // In active
        else {
            iterateAndNextConstNull(nodep->sentreep());
        }
        putbs(" begin\n");
        iterateAndNextConstNull(nodep->stmtsp());
        putqs(nodep, "end\n");
    }
    void visit(AstAlwaysPre* nodep) override {
        putfs(nodep, "always /* PRE */ begin\n");
        iterateAndNextConstNull(nodep->stmtsp());
        putqs(nodep, "end\n");
    }
    void visit(AstAlwaysPost* nodep) override {
        putfs(nodep, "always /* POST */ begin\n");
        iterateAndNextConstNull(nodep->stmtsp());
        putqs(nodep, "end\n");
    }
    void visit(AstNodeAssign* nodep) override {
        if (VN_IS(nodep, AssignForce)) puts("force ");
        iterateAndNextConstNull(nodep->lhsp());
        putfs(nodep, " " + nodep->verilogKwd() + " ");
        iterateAndNextConstNull(nodep->rhsp());
        if (!m_suppressSemi) puts(";\n");
    }
    void visit(AstAlias* nodep) override {
        putbs("alias ");
        iterateConst(nodep->itemsp());
        for (AstNode* const itemp : VNList<AstNode>{nodep->itemsp()->nextp()}) {
            putfs(nodep, " = ");
            iterateConst(itemp);
        }
        if (!m_suppressSemi) puts(";\n");
    }
    void visit(AstAssignW* nodep) override {
        putfs(nodep, "continuous assign ");
        iterateAndNextConstNull(nodep->lhsp());
        putbs(" = ");
        iterateAndNextConstNull(nodep->rhsp());
        if (!m_suppressSemi) puts(";\n");
    }
    void visit(AstRelease* nodep) override {
        puts("release ");
        iterateAndNextConstNull(nodep->lhsp());
        if (!m_suppressSemi) puts(";\n");
    }
    void visit(AstBreak*) override {
        putbs("break");
        if (!m_suppressSemi) puts(";\n");
    }
    void visit(AstSenTree* nodep) override {
        // AstSenItem is called for dumping in isolation by V3Order
        putfs(nodep, "@(");
        for (AstNode* const expp : nodep->sensespList()) {
            iterateConst(expp);
            if (expp->nextp()) putqs(expp->nextp(), " or ");
        }
        puts(")");
    }
    void visit(AstSenItem* nodep) override {
        putfs(nodep, "");
        if (nodep->edgeType() != VEdgeType::ET_CHANGED) puts(nodep->edgeType().verilogKwd());
        if (nodep->sensp()) puts(" ");
        iterateChildrenConst(nodep);
    }
    void visit(AstCReset* /*nodep*/) override { puts("/*CRESET*/"); }
    void visit(AstCase* nodep) override {
        putfs(nodep, "");
        if (nodep->priorityPragma()) puts("priority ");
        if (nodep->uniquePragma()) puts("unique ");
        if (nodep->unique0Pragma()) puts("unique0 ");
        puts(nodep->verilogKwd());
        puts(" (");
        iterateAndNextConstNull(nodep->exprp());
        puts(")\n");
        if (nodep->fullPragma() || nodep->parallelPragma()) {
            puts(" // synopsys");
            if (nodep->fullPragma()) puts(" full_case");
            if (nodep->parallelPragma()) puts(" parallel_case");
        }
        iterateAndNextConstNull(nodep->itemsp());
        putqs(nodep, "endcase\n");
    }
    void visit(AstCaseItem* nodep) override {
        if (nodep->condsp()) {
            iterateAndNextConstNull(nodep->condsp());
        } else {
            putbs("default");
        }
        putfs(nodep, ": begin ");
        iterateAndNextConstNull(nodep->stmtsp());
        putqs(nodep, "end\n");
    }
    void visit(AstComment* nodep) override {
        puts("// "s + nodep->name() + "\n");
        iterateChildrenConst(nodep);
    }
    void visit(AstContinue*) override {
        putbs("continue");
        if (!m_suppressSemi) puts(";\n");
    }
    void visit(AstNodeCoverDecl*) override {}  // N/A
    void visit(AstCoverInc*) override {}  // N/A
    void visit(AstCoverInsert*) override {}  // N/A
    void visit(AstCoverToggle* nodep) override {
        putfs(nodep, "$_COVERTOGGLE(");
        iterateConst(nodep->origp());
        putbs(", ");
        iterateConst(nodep->changep());
        puts(");\n");
    }

    void visit(AstCovergroup* nodep) override {
        // AstCovergroup appears as a member inside the lowered AstClass body.
        // The outer covergroup/endcovergroup wrapper is already emitted by the
        // AstNodeModule visitor (verilogKwd()="covergroup" on AstClass::isCovergroup).
        // Here we only emit the clocking event, if any.
        if (nodep->eventp()) {
            putfs(nodep, "");
            iterateConst(nodep->eventp());
        }
    }
    void visit(AstCoverpoint* nodep) override {
        putfs(nodep, nodep->verilogIdent() + ": coverpoint ");
        iterateAndNextConstNull(nodep->exprp());
        if (nodep->binsp() || nodep->optionsp()) {
            puts(" {\n");
            iterateAndNextConstNull(nodep->optionsp());
            iterateAndNextConstNull(nodep->binsp());
            puts("}");
        }
        puts(";\n");
    }
    // An option or type_option assignment, from a covergroup, coverpoint, or cross
    void emitCoverageOption(AstNode* nodep, bool typeOption, VCoverOptionType optType,
                            AstNodeExpr* valuep) {
        putfs(nodep,
              std::string{typeOption ? "type_option." : "option."} + optType.ascii() + " = ");
        iterateConst(valuep);
        puts(";\n");
    }
    void visit(AstCgOptionAssign* nodep) override {
        emitCoverageOption(nodep, nodep->typeOption(), nodep->optType(), nodep->valuep());
    }
    void visit(AstCoverOption* nodep) override {
        emitCoverageOption(nodep, nodep->typeOption(), nodep->optType(), nodep->valuep());
    }
    void visit(AstCoverBin* nodep) override {
        putfs(nodep, std::string{nodep->isWildcard() ? "wildcard " : ""}
                         + nodep->binsType().verilogKwd() + " ");
        puts(nodep->verilogIdent());
        if (nodep->isArray()) {
            puts("[");
            if (nodep->arraySizep()) iterateConst(nodep->arraySizep());
            puts("]");
        }
        if (nodep->isDefault()) {
            puts(" = default");
        } else if (nodep->transp()) {
            puts(" = ");
            for (AstNode* const setp : nodep->transpList()) {
                if (setp != nodep->transp()) puts(", ");
                iterateConst(setp);
            }
        } else if (nodep->isSetExpr() || VN_IS(nodep->rangesp(), CoverWith)) {
            puts(" = ");
            iterateConst(nodep->rangesp());
        } else if (nodep->rangesp()) {  // LCOV_EXCL_BR_LINE - false: CoverBin always has
                                        // transp/rangesp/default
            puts(" = {");
            for (AstNode* const rangep : nodep->rangespList()) {
                if (rangep != nodep->rangesp()) puts(", ");
                iterateConst(rangep);
            }
            puts("}");
        }
        if (nodep->iffp()) {
            puts(" iff (");
            iterateConst(nodep->iffp());
            puts(")");
        }
        puts(";\n");
    }
    void visit(AstCoverWith* nodep) override {
        const bool rangeList = !VN_IS(nodep->subp(), CoverpointRef);
        if (rangeList) putfs(nodep, "{");
        iterateAndCommaConstNull(nodep->subp());
        if (rangeList) puts("}");
        puts(" with (");
        iterateConst(nodep->filterp());
        puts(")");
    }
    void visit(AstCoverBinsof* nodep) override {
        putfs(nodep, nodep->isNegated() ? "!binsof(" : "binsof(");
        iterateConst(nodep->pointp());
        if (!nodep->name().empty()) puts("." + nodep->verilogIdent());
        puts(")");
        if (nodep->rangesp()) {
            puts(" intersect {");
            iterateAndCommaConstNull(nodep->rangesp());
            puts("}");
        }
    }
    void visit(AstCoverCrossBin* nodep) override {
        putfs(nodep, nodep->verilogKwd() + " " + nodep->verilogIdent() + " = ");
        iterateConstNull(nodep->selectp());
        if (nodep->iffp()) {
            puts(" iff (");
            iterateConst(nodep->iffp());
            puts(")");
        }
        puts(";\n");
    }
    void visit(AstCoverCrossRef* nodep) override { putfs(nodep, nodep->verilogIdent()); }
    void visit(AstCoverCrossSelect* nodep) override {
        putfs(nodep, "(");
        iterateConstNull(nodep->lhsp());
        putbs(" " + nodep->verilogKwd() + " ");
        iterateConstNull(nodep->rhsp());
        puts(")");
    }
    void visit(AstCoverCrossWith* nodep) override {
        // A selection with a count is filtered further only in parentheses
        if (nodep->countp()) putfs(nodep, "(");
        iterateConstNull(nodep->selectp());
        putfs(nodep, " with (");
        iterateConst(nodep->filterp());
        puts(")");
        if (nodep->countp()) {
            puts(" matches ");
            iterateConst(nodep->countp());
            puts(")");
        }
    }
    void visit(AstCoverpointRef* nodep) override {
        putfs(nodep, nodep->verilogIdent());
        iterateConstNull(nodep->exprp());
    }
    void visit(AstCoverCross* nodep) override {
        putfs(nodep, nodep->verilogIdent() + ": cross ");
        for (AstNode* const itemp : nodep->itemspList()) {
            if (itemp != nodep->itemsp()) puts(", ");
            iterateConst(itemp);
        }
        if (nodep->iffp()) {
            puts(" iff (");
            iterateConst(nodep->iffp());
            puts(")");
        }
        if (nodep->binsp() || nodep->optionsp()) {
            puts(" {\n");
            iterateAndNextConstNull(nodep->optionsp());
            iterateAndNextConstNull(nodep->binsp());
            puts("}\n");
        } else {
            puts(";\n");
        }
    }
    void visit(AstCoverTransSet* nodep) override {
        puts("(");
        for (AstNode* const itemp : nodep->itemspList()) {
            if (itemp != nodep->itemsp()) puts(" => ");
            iterateConst(itemp);
        }
        puts(")");
    }
    void visit(AstCoverTransItem* nodep) override { iterateChildrenConst(nodep); }

    void visit(AstCvtPackString* nodep) override {
        putfs(nodep, "");
        if (AstConst* const lhsConstp = VN_CAST(nodep->lhsp(), Const)) {
            putsQuoted(lhsConstp->num().toString());
        } else {
            puts("string'(");
            iterateAndNextConstNull(nodep->lhsp());
            puts(")");
        }
    }
    void visit(AstTestPlusArgs* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        iterateChildrenConst(nodep);
        puts(")");
    }
    void visit(AstValuePlusArgs* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        iterateConstNull(nodep->searchp());
        putbs(", ");
        iterateConstNull(nodep->outp());
        puts(")");
    }
    void visitNodeDisplay(AstNode* nodep, AstNode* fileOrStrgp, const string& text,
                          AstNode* exprsp, AstNode* formatp = nullptr) {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        if (fileOrStrgp) {
            iterateConstNull(fileOrStrgp);
            putbs(", ");
        }
        if (formatp) {
            iterateConst(formatp);
        } else {
            putsQuoted(text);
        }
        for (AstNode* const expp : VNList<AstNode>{exprsp}) {
            puts(", ");
            iterateConstNull(expp);
        }
        puts(");\n");
    }
    void visit(AstDisable* nodep) override { putbs("disable " + nodep->name() + ";\n"); }
    void visit(AstDisplay* nodep) override {
        visitNodeDisplay(nodep, nodep->filep(), nodep->fmtp()->text(), nodep->fmtp()->exprsp());
    }
    void visit(AstElabDisplay* nodep) override {
        visitNodeDisplay(nodep, nullptr, nodep->fmtp()->text(), nodep->fmtp()->exprsp());
    }
    void visit(AstFScanF* nodep) override {
        visitNodeDisplay(nodep, nodep->filep(), nodep->text(), nodep->exprsp(), nodep->formatp());
    }
    void visit(AstSScanF* nodep) override {
        visitNodeDisplay(nodep, nodep->fromp(), nodep->text(), nodep->exprsp(), nodep->formatp());
    }
    void visit(AstSFormat* nodep) override {
        visitNodeDisplay(nodep, nodep->lhsp(), nodep->fmtp()->text(), nodep->fmtp()->exprsp());
    }
    void visit(AstToStringN* nodep) override { iterateConst(nodep->lhsp()); }
    void visit(AstSFormatArg* nodep) override { iterateConst(nodep->exprp()); }
    void visit(AstSFormatF* nodep) override {
        visitNodeDisplay(nodep, nullptr, nodep->text(), nodep->exprsp());
    }
    void visit(AstFOpen* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        iterateAndNextConstNull(nodep->filenamep());
        putbs(", ");
        iterateAndNextConstNull(nodep->modep());
        puts(");\n");
    }
    void visit(AstFOpenMcd* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        iterateAndNextConstNull(nodep->filenamep());
        puts(");\n");
    }
    void visit(AstFClose* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        if (nodep->filep()) iterateAndNextConstNull(nodep->filep());
        puts(");\n");
    }
    void visit(AstFFlush* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        if (nodep->filep()) iterateAndNextConstNull(nodep->filep());
        puts(");\n");
    }
    void visit(AstJumpBlock* nodep) override {
        // Allocate label number
        const size_t n = m_labelNumbers.size();
        const bool newEntry = m_labelNumbers.emplace(nodep, n).second;
        UASSERT_OBJ(newEntry, nodep, "AstJumpBlock visited twide");
        // Emit
        putbs("begin : label" + std::to_string(n) + "\n");
        iterateAndNextConstNull(nodep->stmtsp());
        puts("end\n");
    }
    void visit(AstJumpGo* nodep) override {
        // Retrieve target label number - Sometimes EmitV is used by debug code,
        // so allow printing with an unknown target
        const auto it = m_labelNumbers.find(nodep->blockp());
        const std::string label
            = it != m_labelNumbers.end() ? "label" + std::to_string(it->second) : "<UNKNOWN>";
        putbs("disable " + label + ";\n");
    }
    void visit(AstNodeReadWriteMem* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        if (nodep->filenamep()) iterateAndNextConstNull(nodep->filenamep());
        putbs(", ");
        if (nodep->memp()) iterateAndNextConstNull(nodep->memp());
        if (nodep->lsbp()) {
            putbs(", ");
            iterateAndNextConstNull(nodep->lsbp());
        }
        if (nodep->msbp()) {
            putbs(", ");
            iterateAndNextConstNull(nodep->msbp());
        }
        puts(");\n");
    }
    void visit(AstSysIgnore* nodep) override {
        putfs(nodep, nodep->verilogKwd());
        putbs("(");
        iterateAndNextConstNull(nodep->exprsp());
        puts(");\n");
    }
    void visit(AstRepeat* nodep) override {
        putfs(nodep, "repeat (");
        iterateAndNextConstNull(nodep->countp());
        puts(") begin\n");
        iterateAndNextConstNull(nodep->stmtsp());
        putfs(nodep, "end\n");
    }
    void visit(AstLoop* nodep) override {
        // Special case when the AstLoopTest is first for output readability
        if (AstLoopTest* const testp = VN_CAST(nodep->stmtsp(), LoopTest)) {
            putfs(nodep, "while (");
            iterateConst(testp->condp());
            puts(") begin\n");
            iterateAndNextConstNull(testp->nextp());
            puts("end\n");
            return;
        }
        // Special case when the AstLoopTest is last for output readability
        if (AstNode* lastp = nodep->stmtsp()) {
            while (AstNode* const nextp = lastp->nextp()) lastp = nextp;
            if (AstLoopTest* const testp = VN_CAST(lastp, LoopTest)) {
                putfs(nodep, "do begin\n");
                for (AstNode* p = nodep->stmtsp(); p != lastp; p = p->nextp()) iterateConst(p);
                puts("end while (");
                iterateConst(testp->condp());
                puts(")\n");
                return;
            }
        }
        // Generic case
        putfs(nodep, "while (true) begin\n");
        iterateAndNextConstNull(nodep->stmtsp());
        iterateAndNextConstNull(nodep->contsp());
        putfs(nodep, "end\n");
    }
    void visit(AstLoopTest* nodep) override {
        putfs(nodep, "if (!(");
        iterateAndNextConstNull(nodep->condp());
        puts(")) break;\n");
    }
    void visit(AstIf* nodep) override {
        putfs(nodep, "");
        if (nodep->priorityPragma()) puts("priority ");
        if (nodep->uniquePragma()) puts("unique ");
        if (nodep->unique0Pragma()) puts("unique0 ");
        puts("if (");
        iterateAndNextConstNull(nodep->condp());
        puts(") begin\n");
        iterateAndNextConstNull(nodep->thensp());
        if (nodep->elsesp()) {
            putqs(nodep, "end\n");
            putqs(nodep, "else begin\n");
            iterateAndNextConstNull(nodep->elsesp());
        }
        putqs(nodep, "end\n");
    }
    void visit(AstPast* nodep) override {
        putfs(nodep, "$past(");
        iterateAndNextConstNull(nodep->exprp());
        if (nodep->ticksp() || nodep->sentreep()) {
            puts(", ");
            iterateAndNextConstNull(nodep->ticksp());
            if (nodep->sentreep()) {
                puts(", , ");
                iterateAndNextConstNull(nodep->sentreep());
            }
        }
        puts(")");
    }
    void visit(AstSampled* nodep) override {
        if (!m_suppressSampled) {
            putfs(nodep, "$sampled(");
            iterateAndNextConstNull(nodep->exprp());
            puts(")");
        }
    }
    void visit(AstRising* nodep) override {
        putfs(nodep, "$rising(");
        iterateAndNextConstNull(nodep->exprp());
        puts(")");
    }
    void visit(AstRose* nodep) override {
        putfs(nodep, "$rose(");
        iterateAndNextConstNull(nodep->exprp());
        if (nodep->sentreep()) {
            puts(", ");
            iterateAndNextConstNull(nodep->sentreep());
        }
        puts(")");
    }
    void visit(AstFell* nodep) override {
        putfs(nodep, "$fell(");
        iterateAndNextConstNull(nodep->exprp());
        if (nodep->sentreep()) {
            puts(", ");
            iterateAndNextConstNull(nodep->sentreep());
        }
        puts(")");
    }
    void visit(AstFalling* nodep) override {
        putfs(nodep, "$falling(");
        iterateAndNextConstNull(nodep->exprp());
        puts(")");
    }
    void visit(AstFuture* nodep) override {
        putfs(nodep, "$future(");
        iterateAndNextConstNull(nodep->exprp());
        puts(")");
    }
    void visit(AstStable* nodep) override {
        putfs(nodep, "$stable(");
        iterateAndNextConstNull(nodep->exprp());
        if (nodep->sentreep()) {
            puts(", ");
            iterateAndNextConstNull(nodep->sentreep());
        }
        puts(")");
    }
    void visit(AstSteady* nodep) override {
        putfs(nodep, "$steady(");
        iterateAndNextConstNull(nodep->exprp());
        puts(")");
    }
    void visit(AstReturn* nodep) override {
        putfs(nodep, "return ");
        iterateAndNextConstNull(nodep->lhsp());
        puts(";\n");
    }
    void visit(AstCReturn* nodep) override {
        putfs(nodep, "return ");
        iterateAndNextConstNull(nodep->lhsp());
        puts(";\n");
    }
    void visit(AstStop* nodep) override {
        emitVerilogFormat(nodep, nodep->emitVerilog());
        puts(";\n");
    }
    void visit(AstFinish* nodep) override { putfs(nodep, "$finish;\n"); }
    void visit(AstFinishFork* nodep) override { putfs(nodep, "$finish;\n"); }
    void visit(AstStmtExpr* nodep) override {
        iterateConst(nodep->exprp());
        puts(";\n");
    }

    // Nodes involing AstText
    void visit(AstText* nodep) override {
        // All Text should be under TextBlock/CStmt/CStmtUser/CExpr/CExprUser
        nodep->v3fatalSrc("Text node in unexpected position");
    }
    void visit(AstTextBlock* nodep) override {
        VL_RESTORER(m_suppressVarSemi);
        m_suppressVarSemi = !nodep->separator().empty();
        puts(nodep->prefix());
        emitNodesWithText(nodep->nodesp(), true, nodep->separator());
        puts(nodep->suffix());
    }
    void visit(AstCStmt* nodep) override {
        putfs(nodep, "$_CSTMT(");
        emitNodesWithText(nodep->nodesp(), true, "");
        puts(");\n");
    }
    void visit(AstCExpr* nodep) override {
        putfs(nodep, "$_CEXPR(");
        emitNodesWithText(nodep->nodesp(), true, "");
        puts(")");
    }
    void visit(AstCStmtUser* nodep) override {
        putfs(nodep, "$c(");
        emitNodesWithText(nodep->nodesp(), false, "");
        puts(");\n");
    }
    void visit(AstCExprUser* nodep) override {
        putfs(nodep, "$c(");
        emitNodesWithText(nodep->nodesp(), false, "");
        puts(")");
    }

    void visit(AstScopeName* nodep) override {}
    void visit(AstExprStmt* nodep) override {
        putfs(nodep, "$_EXPRSTMT(\n");
        iterateAndNextConstNull(nodep->stmtsp());
        putbs(", ");
        iterateAndNextConstNull(nodep->resultp());
        puts(");\n");
    }

    void visit(AstCMethodHard* nodep) override {
        iterateConst(nodep->fromp());
        puts("." + nodep->name() + "(");
        iterateAndCommaConstNull(nodep->pinsp());
        puts(")");
        iterateConstNull(nodep->withp());
    }
    void visit(AstCMethodCall* nodep) override {
        iterateConst(nodep->fromp());
        puts("." + nodep->name() + "(");
        iterateAndCommaConstNull(nodep->argsp());
        puts(")");
    }

    // Operators
    virtual void emitVerilogFormat(AstNode* nodep, const string& format, AstNode* lhsp = nullptr,
                                   AstNode* const rhsp = nullptr, AstNode* thsp = nullptr,
                                   AstNode* fhsp = nullptr) {
        // Look at emitVerilog() format for term/uni/dual/triops,
        // and write out appropriate text.
        //      %f      Potential fileline-if-change and line break
        //      %l      lhsp - if appropriate
        //      %r      rhsp - if appropriate
        //      %t      thsp - if appropriate
        //      %o      fhsp - if appropriate
        //      %d      dtypep - if appropriate
        //      %k      Potential line break
        bool inPct = false;
        putbs("");
        for (const char c : format) {
            if (!inPct && c == '%') {
                inPct = true;
            } else if (!inPct) {  // Normal text
                string s;
                s += c;
                puts(s);
            } else {  // Format character
                inPct = false;
                switch (c) {
                case '%': puts("%"); break;
                case 'f': putfs(nodep, ""); break;
                case 'k': putbs(""); break;
                case 'l': {
                    UASSERT_OBJ(lhsp, nodep, "emitVerilog() references undef node");
                    iterateAndNextConstNull(lhsp);
                    break;
                }
                case 'r': {
                    UASSERT_OBJ(rhsp, nodep, "emitVerilog() references undef node");
                    iterateAndNextConstNull(rhsp);
                    break;
                }
                case 't': {
                    UASSERT_OBJ(thsp, nodep, "emitVerilog() references undef node");
                    iterateAndNextConstNull(thsp);
                    break;
                }
                case 'o': {
                    UASSERT_OBJ(thsp, nodep, "emitVerilog() references undef node");
                    iterateAndNextConstNull(fhsp);
                    break;
                }
                case 'd': {
                    UASSERT_OBJ(nodep->dtypep(), nodep, "emitVerilog() references undef node");
                    iterateAndNextConstNull(nodep->dtypep());
                    break;
                }
                default: nodep->v3fatalSrc("Unknown emitVerilog format code: %" << c); break;
                }
            }
        }
    }

    void visit(AstNodeTermop* nodep) override { emitVerilogFormat(nodep, nodep->emitVerilog()); }
    void visit(AstNodeUniop* nodep) override {
        emitVerilogFormat(nodep, nodep->emitVerilog(), nodep->lhsp());
    }
    void visit(AstNodeBiop* nodep) override {
        emitVerilogFormat(nodep, nodep->emitVerilog(), nodep->lhsp(), nodep->rhsp());
    }
    void visit(AstNodeTriop* nodep) override {
        emitVerilogFormat(nodep, nodep->emitVerilog(), nodep->lhsp(), nodep->rhsp(),
                          nodep->thsp());
    }
    void visit(AstNodeQuadop* nodep) override {
        emitVerilogFormat(nodep, nodep->emitVerilog(), nodep->lhsp(), nodep->rhsp(), nodep->thsp(),
                          nodep->fhsp());
    }
    void visit(AstMemberRef* nodep) override {
        iterateConst(nodep->fromp());
        puts(".");
        puts(nodep->verilogIdent());
    }
    void visit(AstStructSel* nodep) override {
        iterateConst(nodep->fromp());
        puts(".");
        puts(nodep->verilogIdent());
    }
    void visit(AstAttrOf* nodep) override {
        putfs(nodep, "$_ATTROF(");
        iterateAndNextConstNull(nodep->fromp());
        if (nodep->dimp()) {
            putbs(", ");
            iterateAndNextConstNull(nodep->dimp());
        }
        puts(")");
    }
    void visit(AstConsArray* nodep) override {
        putfs(nodep, "'{");
        for (const AstConsArrayItem* itemp = nodep->itemsp(); itemp;
             itemp = VN_AS(itemp->nextp(), ConsArrayItem)) {
            if (itemp != nodep->itemsp()) putbs(", ");
            puts(cvtToStr(itemp->index()));
            puts(":");
            iterateConst(itemp->valuep());
        }
        puts("}");
    }
    void visit(AstConsDynArray* nodep) override {
        putfs(nodep, nodep->sizep() ? "'{" : "{");
        iterateAndCommaConstNull(nodep->itemsp());
        if (nodep->defaultp()) {
            puts(nodep->itemsp() ? ", default: " : "default: ");
            iterateConst(nodep->defaultp());
        }
        puts("}");
    }
    void visit(AstConsDynArrayItem* nodep) override {
        if (nodep->keyp()) {
            iterateConst(nodep->keyp());
            puts(": ");
        }
        iterateConst(nodep->valuep());
    }
    void visit(AstConsQueue* nodep) override {
        putfs(nodep, nodep->sizep() ? "'{" : "{");
        iterateAndCommaConstNull(nodep->itemsp());
        if (nodep->defaultp()) {
            puts(nodep->itemsp() ? ", default: " : "default: ");
            iterateConst(nodep->defaultp());
        }
        puts("}");
    }
    void visit(AstConsQueueItem* nodep) override {
        if (nodep->keyp()) {
            iterateConst(nodep->keyp());
            puts(": ");
        }
        iterateConst(nodep->valuep());
    }
    void visit(AstCond* nodep) override {
        putbs("(");
        iterateAndNextConstNull(nodep->condp());
        putfs(nodep, " ? ");
        iterateAndNextConstNull(nodep->thenp());
        putbs(" : ");
        iterateAndNextConstNull(nodep->elsep());
        puts(")");
    }
    void visit(AstInsideRange* nodep) override {
        puts("[");
        iterateAndNextConstNull(nodep->lhsp());
        puts(":");
        iterateAndNextConstNull(nodep->rhsp());
        puts("]");
    }
    void visit(AstRange* nodep) override {
        puts("[");
        if (VN_IS(nodep->leftp(), Const) && VN_IS(nodep->rightp(), Const)) {
            // Looks nicer if we print [1:0] rather than [32'sh1:32sh0]
            puts(cvtToStr(nodep->leftConst()));
            puts(":");
            puts(cvtToStr(nodep->rightConst()));
        } else {
            iterateAndNextConstNull(nodep->leftp());
            puts(":");
            iterateAndNextConstNull(nodep->rightp());
        }
        puts("]");
    }
    void visit(AstRand* nodep) override {
        emitVerilogFormat(nodep, nodep->emitVerilog(), nodep->seedp());
    }
    void visit(AstSel* nodep) override {
        const bool svSelectable = VN_IS(nodep->fromp(), VarRef) || VN_IS(nodep->fromp(), VarXRef)
                                  || VN_IS(nodep->fromp(), MemberRef)
                                  || VN_IS(nodep->fromp(), StructSel)
                                  || VN_IS(nodep->fromp(), ArraySel) || VN_IS(nodep->fromp(), Sel);
        if (!svSelectable) {
            // No source syntax for selecting out of an expression; emit the
            // value-equivalent truncation instead
            // Force $unsigned, as to conform with IEEE 1800-2023 11.8.1
            puts("$unsigned(" + cvtToStr(nodep->widthConst()) + "'(");
            const AstConst* const lsbp = VN_CAST(nodep->lsbp(), Const);
            if (lsbp && lsbp->toSInt() == 0) {
                iterateAndNextConstNull(nodep->fromp());
            } else {
                puts("(");
                iterateAndNextConstNull(nodep->fromp());
                puts(") >> (");
                iterateAndNextConstNull(nodep->lsbp());
                puts(")");
            }
            puts("))");
            return;
        }

        iterateAndNextConstNull(nodep->fromp());
        int offset = 0;
        AstNodeDType* const dtypep = nodep->fromp()->dtypep();
        if (VN_IS(dtypep, BasicDType)) {
            AstBasicDType* const basicDtypep = VN_AS(dtypep, BasicDType);
            offset = basicDtypep->lo();
        }
        puts("[");
        if (VN_IS(nodep->lsbp(), Const)) {
            if (nodep->widthConst() == 1) {
                puts(cvtToStr(VN_AS(nodep->lsbp(), Const)->toSInt() + offset));
            } else {
                puts(cvtToStr(VN_AS(nodep->lsbp(), Const)->toSInt() + nodep->widthConst() + offset
                              - 1));
                puts(":");
                puts(cvtToStr(VN_AS(nodep->lsbp(), Const)->toSInt() + offset));
            }
        } else {
            iterateAndNextConstNull(nodep->lsbp());
            if (offset != 0) {
                puts(" + ");
                puts(cvtToStr(offset));
            }
            putfs(nodep, "+:");
            puts(cvtToStr(nodep->widthConst()));
        }
        puts("]");
    }
    void visit(AstSliceSel* nodep) override {
        iterateAndNextConstNull(nodep->fromp());
        puts(cvtToStr(nodep->declRange()));
    }
    void visit(AstThisRef* /*nodep*/) override { puts("this"); }
    void visit(AstTypedef* nodep) override {
        VL_RESTORER(m_arrayPost);
        putfs(nodep, "typedef ");
        m_arrayPost = false;
        iterateConstNull(nodep->subDTypep());
        puts(" " + nodep->verilogIdent());
        m_arrayPost = true;
        iterateConstNull(nodep->subDTypep());
        puts(";\n");
    }
    void visit(AstNodeCoverOrAssert* nodep) override {
        putfs(nodep, nodep->verilogKwd() + " ");
        if (nodep->userType() == VAssertType::OBSERVED_DEFERRED_IMMEDIATE) {
            puts("#0 ");
        } else if (nodep->userType() == VAssertType::FINAL_DEFERRED_IMMEDIATE) {
            puts("final ");
        } else if (nodep->userType() == VAssertType::CONCURRENT) {
            puts("property ");
        }
        iterateConstNull(nodep->sentreep());
        puts("(");
        if (AstSampled* const sampledp = VN_CAST(nodep->propp(), Sampled)) {
            iterateAndNextConstNull(sampledp->exprp());
        } else {
            iterateAndNextConstNull(nodep->propp());
        }
        if (!VN_IS(nodep, Restrict)) {
            puts(") begin\n");
            iterateAndNextConstNull(nodep->passsp());
            puts("end\n");
        } else {
            puts(");\n");
        }

        if (const AstAssert* const assertp = VN_CAST(nodep, Assert)) {
            puts("else begin\n");
            iterateAndNextConstNull(assertp->failsp());
            puts("end\n");
        } else if (const AstAssertIntrinsic* const assertp = VN_CAST(nodep, AssertIntrinsic)) {
            puts("else begin\n");
            iterateAndNextConstNull(assertp->failsp());
            puts("end\n");
        }
    }
    void visit(AstAssocArrayDType* nodep) override {
        if (!m_arrayPost) {
            iterateConst(nodep->subDTypep());
        } else {
            VL_RESTORER(m_arrayPost);
            m_arrayPost = false;
            puts("[");
            iterateConst(nodep->keyDTypep());
            puts("]");
            m_arrayPost = true;
            iterateConst(nodep->subDTypep());  // For post's key
        }
    }
    void visit(AstBasicDType* nodep) override {
        if (m_arrayPost) return;
        // V3Width rewrites std::process::m_process from chandle to a C++ process reference
        // Revert and emit it as in the source
        if (nodep->keyword() == VBasicDTypeKwd::PROCESS_REFERENCE) {
            puts("chandle");
            return;
        }
        // If nodep was marked as implicit, no type name was written in the source
        if (!nodep->implicit()) {
            putfs(nodep, nodep->prettyName());
            if (!nodep->keyword().isDouble()) {
                if (nodep->isSigned() && !nodep->keyword().isSigned()) puts(" signed");
                if (!nodep->isSigned() && nodep->keyword().isSigned()) puts(" unsigned");
            }
            // Only bit/logic vectors can carry a packed range
            if (!nodep->keyword().isBitLogic()) return;
        }
        emitPacked();
        if (nodep->rangep()) {
            puts(" ");
            iterateAndNextConstNull(nodep->rangep());
            puts(" ");
        } else if (nodep->isRanged()) {
            puts(" [" + cvtToStr(nodep->left()) + ":" + cvtToStr(nodep->right()) + "] ");
        }
    }
    void visit(AstConstDType* nodep) override {
        // 'const' is printed by the declaration in visit(AstVar* instead)
        // This visitor cannot guarentee qualifier ordering (e.g, putting protected before const)
        iterateConst(nodep->subDTypep());
    }
    void visit(AstDynArrayDType* nodep) override {
        if (!m_arrayPost) {
            iterateConst(nodep->subDTypep());
        } else {
            puts("[]");
            iterateConst(nodep->subDTypep());  // For post's key
        }
    }
    void visit(AstUnsizedArrayDType* nodep) override {
        if (!m_arrayPost) {
            iterateConst(nodep->subDTypep());
            if (nodep->packed()) puts(" []");
        } else {
            if (!nodep->packed()) puts("[]");
            iterateConst(nodep->subDTypep());  // For post's key
        }
    }
    void visit(AstClass* nodep) override {
        VL_RESTORER(m_activeClassp);
        m_activeClassp = nodep;

        if (nodep->isVirtual()) puts("virtual ");
        puts(nodep->verilogKwd() + " ");
        puts(nodep->verilogIdent());
        // A specialization's name is mangled, so only the generic carries the '#()' header
        if (nodep->name() == nodep->origName()) {
            bool first = true;
            for (const AstNode* const stmtp : nodep->memberspList()) {
                if (const AstParamTypeDType* const ptp = VN_CAST(stmtp, ParamTypeDType)) {
                    if (!ptp->isGParam()) continue;
                    puts(first ? " #(" : ", ");
                    first = false;
                    UASSERT_OBJ(ptp->childDTypep(), ptp, "Type parameter without a dtype");
                    puts("type " + ptp->verilogIdent() + " = ");
                    emitDType(ptp->childDTypep());
                } else if (const AstVar* const varp = VN_CAST(stmtp, Var)) {
                    if (!varp->isGParam()) continue;
                    puts(first ? " #(" : ", ");
                    first = false;
                    UASSERT_OBJ(varp->childDTypep(), varp, "Value parameter without a dtype");
                    // An implicit type has nothing to print ahead of the name
                    const AstBasicDType* const basicp = VN_CAST(varp->childDTypep(), BasicDType);
                    if (!(basicp && basicp->implicit())) {
                        emitDType(varp->childDTypep());
                        puts(" ");
                    }
                    puts(varp->verilogIdent());
                    if (varp->valuep()) {
                        puts(" = ");
                        emitInitValue(varp->valuep(), varp->subDTypep());
                    }
                }
            }
            if (!first) puts(")");
        }

        for (AstClassExtends* extp = nodep->extendsp(); extp;
             extp = VN_AS(extp->nextp(), ClassExtends)) {
            puts(" " + extp->verilogKwd() + " ");
            if (AstNodeDType* const cdtp = extp->childDTypep()) emitDType(cdtp);
        }
        puts(";\n");

        for (AstNode* const itemp : nodep->memberspList()) {
            // Type parameters are emitted in the #() header, not the body
            if (!VN_IS(itemp, ParamTypeDType)) iterateConst(itemp);
        }
        putqs(nodep, "end" + nodep->verilogKwd() + "\n");
    }
    void visit(AstEnumDType* nodep) override {
        if (m_arrayPost) return;
        putfs(nodep, "enum ");
        iterateConst(nodep->subDTypep());
        puts("{\n");
        iterateAndNextConstNull(nodep->itemsp());
        puts("}");
    }
    void visit(AstEnumItemRef* nodep) override {
        if (AstNodeModule* const classOrPackagep = nodep->classOrPackagep()) {
            putfs(nodep,
                  classOrPackagep->isDollarUnit() ? "$unit" : classOrPackagep->verilogIdent());
            puts("::");
        }
        putfs(nodep, nodep->verilogIdent());
    }
    void visit(AstEnumItem* nodep) override {
        putfs(nodep, nodep->verilogIdent());
        iterateConstNull(nodep->rangep());
        if (nodep->valuep()) {
            puts(" = ");
            iterateConst(nodep->valuep());
        }
        if (nodep->nextp()) puts(",");
        puts("\n");
    }
    void visit(AstNodeArrayDType* nodep) override {
        if (!m_arrayPost) {
            if (VN_IS(nodep, PackArrayDType)) {
                // Unpacked ranges handled in BasicDType, as they print "backwards"
                m_packedps.push_back(nodep);
            }
            iterateConst(nodep->subDTypep());
        } else {
            if (VN_IS(nodep, UnpackArrayDType)) {
                VL_RESTORER(m_arrayPost);
                m_arrayPost = false;
                iterateAndNextConstNull(nodep->rangep());
                m_arrayPost = true;
            }
            iterateConst(nodep->subDTypep());  // For post's key
        }
    }
    void visit(AstIfaceRefDType* nodep) override {
        if (m_arrayPost) {
            puts(" (");
            if (nodep->cellp()) {
                iterateConst(nodep->cellp());
            } else {
                puts("????");
            }
            puts(")");
            return;
        }
        puts(AstNode::verilogIdent(nodep->ifaceName()));
    }
    void visit(AstRefDType* nodep) override {
        if (!nodep->subDTypep()) {
            puts("\n???? // "s + nodep->prettyTypeNameQ() + " -> UNLINKED\n");
            return;
        }
        if (const AstTypedef* const tdefp = nodep->typedefp()) {
            // Any dimensions belong to the typedef, not to what references it
            if (m_arrayPost) return;
            puts(tdefp->verilogIdent());
            return;
        }
        iterateConst(nodep->skipRefp());
    }
    void visit(AstClassRefDType* nodep) override {
        if (m_arrayPost) return;
        // A retired template may refer to a removed class template
        puts(nodep->classp() ? nodep->classp()->verilogIdent() : nodep->name());
        if (nodep->paramsp()) {
            puts(" #(");
            iterateAndCommaConstNull(nodep->paramsp());
            puts(")");
        }
    }
    void visit(AstRequireDType* nodep) override { iterateConst(nodep->lhsp()); }
    void visit(AstModport* nodep) override {
        puts(nodep->verilogKwd());
        puts(" ");
        puts(nodep->verilogIdent());
        puts(" (\n");
        if (nodep->varsp()) {
            iterateConst(nodep->varsp());
        } else {
            puts("????");
        }
        puts(");\n");
    }
    void visit(AstModportVarRef* nodep) override {
        puts(nodep->direction().verilogKwd());
        puts(" ");
        if (nodep->varp()) {
            VL_RESTORER(m_suppressVarSemi);
            m_suppressVarSemi = true;
            iterateConst(nodep->varp());
        } else {
            puts(nodep->verilogIdent());
        }
        if (nodep->nextp()) puts(", ");
    }
    void visit(AstNodeUOrStructDType* nodep) override {
        if (m_arrayPost) return;
        puts(nodep->verilogKwd() + " ");
        if (nodep->packed()) puts("packed ");
        {
            puts("{\n");
            VL_RESTORER_CLEAR(m_packedps);
            for (AstMemberDType* const itemp : nodep->memberspList()) { iterateConst(itemp); }
            puts("}");
        }
        emitPacked();
    }
    void visit(AstMemberDType* nodep) override {
        VL_RESTORER(m_arrayPost);
        if (m_arrayPost) return;
        iterateConst(nodep->subDTypep());
        puts(" ");
        puts(nodep->verilogIdent());
        m_arrayPost = true;
        iterateConstNull(nodep->subDTypep());  // "[$]", "[N]" on the member
        if (AstNode* const valuep = nodep->valuep()) {
            puts(" = ");
            emitInitValue(valuep, nodep->subDTypep());
        }
        puts(";\n");
    }
    void visit(AstQueueDType* nodep) override {
        if (!m_arrayPost) {
            iterateConst(nodep->subDTypep());
        } else {
            VL_RESTORER(m_arrayPost);
            m_arrayPost = false;
            puts("[$");
            if (nodep->boundp()) {
                puts(":");
                iterateConst(nodep->boundp());
            }
            puts("]");
            m_arrayPost = true;
            iterateConst(nodep->subDTypep());  // For post's key
        }
    }
    void visit(AstNodeFTaskRef* nodep) override {
        // A PLI system call keeps its '$' name. A keyword is the construct it denotes ('new', or a
        // built-in method such as 'unique'), so vpiName() is used, which does not escape keywords.
        const string name = nodep->pli() ? nodep->prettyName() : AstNode::vpiName(nodep->name());
        if (nodep->dotted() != "") {
            putfs(nodep, AstNode::verilogIdent(nodep->dotted()));
            puts(".");
            puts(name);
        } else {
            putfs(nodep, name);
        }
        puts("(");
        iterateAndNextConstNull(nodep->argsp());
        puts(")");
        iterateConstNull(nodep->withp());
    }
    void visit(AstSchemaRef* nodep) override {
        putfs(nodep, nodep->verilogIdent());
        if (!VN_IS(nodep->schemap(), Property)) {
            puts("(");
            iterateAndNextConstNull(nodep->argsp());
            puts(")");
        }
    }
    void visit(AstNodeCCall* nodep) override {
        puts(nodep->funcp()->name());
        puts("(");
        iterateAndNextConstNull(nodep->argsp());
        puts(")");
    }
    void visit(AstArg* nodep) override {
        if (!nodep->name().empty()) {
            puts("." + nodep->verilogIdent() + "(");
            iterateAndNextConstNull(nodep->exprp());
            puts(")");
            return;
        }
        iterateAndNextConstNull(nodep->exprp());
    }
    void visit(AstWith* nodep) override {
        putfs(nodep, " with (");
        iterateConstNull(nodep->exprp());
        puts(") ");
    }
    void visit(AstLambdaArgRef* nodep) override { putfs(nodep, nodep->verilogIdent()); }
    void visit(AstPrintTimeScale* nodep) override {
        puts(nodep->verilogKwd());
        puts(";\n");
    }
    void visit(AstPropSpec* nodep) override {
        if (!VN_IS(nodep->propp(), SchemaRef)) {
            // Same dumping as in AstSenTree
            putfs(nodep, "@(");
            for (AstNode* const expp : VNList<AstNode>{nodep->sensesp()}) {
                iterateConst(expp);
                if (expp->nextp()) putqs(expp->nextp(), " or ");
            }
            puts(")");
        }
        if (nodep->disablep()) {
            puts(" disable iff ");
            iterateConst(nodep->disablep());
        }

        puts(" ");
        if (nodep->propStrength() != VPropStrength::DEFAULT) {
            puts(nodep->propStrength().ascii());
            puts("(");
        }
        iterateConstNull(nodep->propp());
        if (nodep->propStrength() != VPropStrength::DEFAULT) puts(")");
        puts("\n");
    }
    void visit(AstPExpr* nodep) override { iterateConst(nodep->bodyp()); }
    void visit(AstAbortOn* nodep) override {
        puts(nodep->kind().ascii());
        puts(" (");
        iterateConst(nodep->condp());
        puts(") ");
        iterateConst(nodep->propp());
    }
    void visit(AstSClocked* nodep) override {
        puts("@(");
        iterateConst(nodep->sensesp());
        puts(") ");
        iterateConst(nodep->exprp());
        puts("\n");
    }
    void visit(AstEventually* nodep) override {
        puts(nodep->verilogKwd());
        if (nodep->loBoundp()) {
            puts(" [");
            iterateConst(nodep->loBoundp());
            puts(":");
            iterateConst(nodep->hiBoundp());
            puts("]");
        }
        putbs(" ");
        iterateConst(nodep->exprp());
    }
    void visit(AstPropAlways* nodep) override {
        puts(nodep->isStrong() ? "s_always" : "always");
        if (!VN_IS(nodep->loBoundp(), Unbounded) || !VN_IS(nodep->hiBoundp(), Unbounded)) {
            puts(" [");
            iterateConst(nodep->loBoundp());
            puts(":");
            iterateConst(nodep->hiBoundp());
            puts("]");
        }
        puts(" ");
        iterateConst(nodep->propp());
    }
    void visit(AstSExpr* nodep) override {
        iterateConstNull(nodep->preExprp());
        {
            VL_RESTORER(m_suppressSemi);
            m_suppressSemi = true;
            iterateConst(nodep->delayp());
        }
        iterateConst(nodep->exprp());
    }
    // Terminals
    void visit(AstVarRef* nodep) override {
        if (const AstVarScope* const vscp = nodep->varScopep()) {
            // The compilation-unit package has the encoded name of a user '\$unit'
            putfs(nodep, vscp->scopep()->modp()->isDollarUnit()
                             ? "$unit." + vscp->varp()->verilogIdent()
                             : vscp->verilogIdent());
            return;
        }
        const AstVar* const varp = nodep->varp();
        UASSERT_OBJ(varp, nodep, "AstVarRef not linked");
        if (!nodep->selfPointer().isEmpty()) puts("this.");
        putfs(nodep, varp->verilogIdent());
    }
    void visit(AstVarXRef* nodep) override {
        putfs(nodep, AstNode::verilogIdent(nodep->dotted()));
        puts(".");
        if (nodep->varp()) {
            puts(nodep->varp()->verilogIdent());
        } else {
            puts(nodep->verilogIdent());
        }
    }
    void visit(AstConst* nodep) override {
        const V3Number& num = nodep->num();
        // Emit strings as actual strings, not as numbers
        if (num.isString() || num.isFromString()) {
            putsQuoted(num.toString());
            return;
        }
        putfs(nodep, num.ascii(m_prefixed, true));
    }
    void visit(AstUnbounded* nodep) override { emitVerilogFormat(nodep, nodep->emitVerilog()); }

    // Just iterate
    void visit(AstTopScope* nodep) override { iterateChildrenConst(nodep); }
    void visit(AstScope* nodep) override { iterateChildrenConst(nodep); }
    void visit(AstVar* nodep) override {
        if (m_activeClassp && nodep->isGParam()) return;
        if (nodep->isIO() || nodep->varType() == VVarType::WIRE || nodep->isTristate()) {
            putfs(nodep, nodep->verilogKwd());
            puts(" ");
        }

        if (nodep->isHideLocal()) {
            puts("local ");
        } else if (nodep->isHideProtected()) {
            puts("protected ");
        }
        if (isConstDecl(nodep) && !nodep->isParam()) puts("const ");
        if (m_activeClassp && nodep->lifetime().isStatic() && !nodep->isParam()) puts("static ");
        if (nodep->rand().isRand()) puts(nodep->rand().isRandC() ? "randc " : "rand ");
        if (nodep->isParam()) puts(nodep->isGParam() ? "parameter " : "localparam ");

        {
            VL_RESTORER(m_arrayPost);
            m_arrayPost = false;
            iterateConstNull(nodep->subDTypep());  // Dtype part before identifier
            puts(" ");
            puts(nodep->verilogIdent());
            m_arrayPost = true;
            iterateConstNull(nodep->subDTypep());  // Dtype part after identifier
        }
        if (nodep->valuep()) {
            puts(" = ");
            emitInitValue(nodep->valuep(), nodep->subDTypep());
        }
        puts(m_suppressVarSemi ? "\n" : ";\n");
    }
    void visit(AstActive* nodep) override {
        VL_RESTORER(m_sentreep);
        m_sentreep = nodep->sentreep();
        iterateAndNextConstNull(nodep->procsp());
    }
    void visit(AstDelay* nodep) override {
        puts("");  // this is for proper alignment
        if (nodep->isCycleDelay()) {
            puts("##");
        } else {
            puts("#");
        }
        VL_RESTORER(m_prefixed);
        m_prefixed = false;
        if (AstNodeExpr* const fallDelayp = nodep->fallDelay()) {
            puts("(");
            iterateConst(nodep->lhsp());
            puts(", ");
            iterateConst(fallDelayp);
            puts(")");
        } else {
            iterateConst(nodep->lhsp());
        }
        if (!m_suppressSemi) {
            puts(";\n");
        } else {
            puts(" ");
        }
        iterateAndNextConstNull(nodep->stmtsp());
    }
    void visit(AstWait* nodep) override {
        puts("wait(");
        iterateConst(nodep->condp());
        puts(")");
        if (nodep->stmtsp()) {
            puts(" ");
            iterateAndNextConstNull(nodep->stmtsp());
        } else {
            puts(";\n");
        }
    }
    void visit(AstCAwait* nodep) override {
        if (nodep->resultp()) {
            iterateConst(nodep->resultp());
            puts(" = ");
        }
        putfs(nodep, "co_await ");
        iterateConst(nodep->exprp());
        puts(";\n");
    }
    // Not escaping keywords keeps 'this' and 'super'
    void visit(AstParseRef* nodep) override { puts(AstNode::vpiName(nodep->name())); }
    void visit(AstVarScope*) override {}
    // The RTMD is not Verilog
    void visit(AstNodeRtmdItem*) override {}
    // NOPs
    void visit(AstPragma*) override {}
    void visit(AstStmtPragma*) override {}
    void visit(AstCell*) override {}  // Handled outside the Visit class
    // Default
    void visit(AstNode* nodep) override {
        puts("\n???? // "s + nodep->prettyTypeNameQ() + "\n");
        iterateChildrenConst(nodep);
        // Not v3fatalSrc so we keep processing
        if (!m_suppressUnknown) {
            nodep->v3error(
                "Internal: Unknown node type reached emitter: " << nodep->prettyTypeNameQ());
        }
    }
    void visit(AstParamTypeDType* nodep) override { puts(nodep->verilogIdent()); }
    void visit(AstBracketArrayDType* nodep) override {
        if (!m_arrayPost) {
            iterateConst(nodep->childDTypep());
            return;
        }
        puts("[");
        AstNode* const elementsp = nodep->elementsp();
        UASSERT_OBJ(elementsp, nodep, "BracketArrayDType without elements");
        VL_RESTORER(m_arrayPost);
        m_arrayPost = false;
        iterateConst(elementsp);
        puts("]");
        iterateConst(nodep->childDTypep());
    }
    void visit(AstClassOrPackageRef* nodep) override {
        puts(nodep->verilogIdent());
        if (nodep->paramsp()) {
            puts(" #(");
            iterateAndCommaConstNull(nodep->paramsp());
            puts(")");
        }
    }
    void visit(AstMethodCall* nodep) override {
        iterateConst(nodep->fromp());
        puts("." + AstNode::vpiName(nodep->name()) + "(");  // Keeps built-in keyword methods
        iterateAndCommaConstNull(nodep->argsp());
        puts(")");
        if (nodep->withp()) iterateConst(nodep->withp());
    }
    void visit(AstCast* nodep) override {
        puts("(");
        UASSERT_OBJ(nodep->childDTypep(), nodep, "AstCast without child dtype");
        emitDType(nodep->childDTypep());
        puts("'(");
        iterateConst(nodep->fromp());
        puts("))");
    }
    void visit(AstRToIRoundS* nodep) override {
        puts(cvtToStr(nodep->width()) + "'(");
        iterateConst(nodep->lhsp());
        puts(")");
    }
    void visit(AstPin* nodep) override {
        UASSERT_OBJ(nodep->exprp(), nodep, "Pin without expression");
        UASSERT_OBJ(!nodep->name().empty(), nodep, "Pin not named by V3LinkCells");
        puts("." + nodep->verilogIdent() + "(");
        iterateConst(nodep->exprp());
        puts(")");
    }
    void visit(AstConstraint* nodep) override {
        if (nodep->isKwdPure()) puts("pure ");
        if (nodep->isStatic()) puts("static ");
        puts("constraint ");
        if (!nodep->isKwdPure()) {
            const VBaseOverride ovr = nodep->baseOverride();
            if (ovr.isInitial()) {
                puts(":initial ");
            } else if (ovr.isExtends()) {
                puts(":extends ");
            }
            if (ovr.isFinal()) puts(":final ");
        }
        puts(nodep->verilogIdent());
        if (!nodep->itemsp()) {
            puts(";\n");
            return;
        }
        puts(" {\n");
        iterateAndNextConstNull(nodep->itemsp());
        puts("}\n");
    }
    void visit(AstTypedefFwd* nodep) override {
        string qualifier = "typedef ";
        if (nodep->fwdType() != VFwdType::NONE) {
            qualifier += string{nodep->fwdType().ascii()} + " ";
        }
        puts(qualifier + nodep->prettyName() + ";\n");
    }

public:
    explicit EmitVBaseVisitorConst(bool suppressUnknown)
        : m_suppressUnknown{suppressUnknown} {}
    ~EmitVBaseVisitorConst() override = default;
};

//######################################################################
// Emit to an output file

class EmitVFileVisitor final : public EmitVBaseVisitorConst {
    // STATE
    V3OutVFile& m_of;  // The output file
    // METHODS
    void putsNoTracking(const string& str) override { m_of.putsNoTracking(str); }
    void puts(const string& str) override { m_of.puts(str); }
    void putbs(const string& str) override { m_of.putbs(str); }
    void putfs(AstNode*, const string& str) override { putbs(str); }
    void putqs(AstNode*, const string& str) override { putbs(str); }

public:
    EmitVFileVisitor(AstNode* nodep, V3OutVFile& of, bool suppressUnknown)
        : EmitVBaseVisitorConst{suppressUnknown}
        , m_of{of} {
        iterateConst(nodep);
    }
    ~EmitVFileVisitor() override = default;
};

//######################################################################
// Emit to a stream (perhaps stringstream)

class EmitVStreamVisitor final : public EmitVBaseVisitorConst {
    // STATE
    V3OutStream m_os;  // The output stream formatter
    const bool m_tracking;  // Use line tracking
    // METHODS
    void putsNoTracking(const string& str) override { m_os.putsNoTracking(str); }
    void puts(const string& str) override {
        m_tracking ? m_os.puts(str) : m_os.putsNoTracking(str);
    }
    void putbs(const string& str) override {
        m_tracking ? m_os.putbs(str) : m_os.putsNoTracking(str);
    }
    void putfs(AstNode*, const string& str) override { putbs(str); }
    void putqs(AstNode*, const string& str) override { putbs(str); }

public:
    EmitVStreamVisitor(const AstNode* nodep, std::ostream& os, bool tracking, bool suppressUnknown)
        : EmitVBaseVisitorConst{suppressUnknown}
        , m_os{os, V3OutFormatter::LA_VERILOG}
        , m_tracking{tracking} {
        iterateConst(const_cast<AstNode*>(nodep));
    }
    ~EmitVStreamVisitor() override = default;
};

//######################################################################
// EmitV class functions

void V3EmitV::verilogForTree(const AstNode* nodep, std::ostream& os) {
    { EmitVStreamVisitor{nodep, os, /* tracking: */ false, false}; }
}

void V3EmitV::debugVerilogForTree(const AstNode* nodep, std::ostream& os) {
    { EmitVStreamVisitor{nodep, os, /* tracking: */ true, true}; }
}

std::string V3EmitV::debugVerilogForTree(const AstNode* nodep) {
    std::stringstream ss;
    debugVerilogForTree(nodep, ss);
    return ss.str();
}

void V3EmitV::emitvFiles() {
    UINFO(2, __FUNCTION__ << ":");
    for (AstNodeFile* const filep : v3Global.rootp()->filespList()) {
        AstVFile* const vfilep = VN_CAST(filep, VFile);
        if (vfilep && vfilep->tblockp()) {
            V3OutVFile of{vfilep->name()};
            of.puts("// DESCRIPTION: Verilator generated Verilog\n");
            EmitVFileVisitor{vfilep->tblockp(), of, false};
        }
    }
}

void V3EmitV::debugEmitV(const string& filename) {
    UINFO(2, __FUNCTION__ << ":");
    V3OutVFile of{filename};
    EmitVFileVisitor{v3Global.rootp(), of, true};
}
