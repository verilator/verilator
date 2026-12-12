// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Parse syntax tree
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

#define YYDEBUG 1  // Nicer errors

#define VL_MT_DISABLED_CODE_UNIT 1

#include "V3Ast.h"  // This must be before V3ParseBison.cpp, as we don't want #defines to conflict

VL_DEFINE_DEBUG_FUNCTIONS;

//======================================================================
// The guts come from bison output

#include "V3ParseBison.c"

//======================================================================
// V3ParseImp functions requiring bison state

int V3ParseImp::bisonParse() {
    // Use --debugi-bison 9 to enable this
    if (PARSEP->debugBison() >= 9) yydebug = 1;
    return yyparse();
}

const char* V3ParseImp::tokenName(int token) {
#if YYDEBUG || YYERROR_VERBOSE
    static const char** nameTablep = nullptr;
    if (!nameTablep) {
        int size;
        for (size = 0; yytname[size]; ++size) {}
        nameTablep = new const char*[size];
        // Workaround bug in bison's which have '!' in yytname but not token values
        int iout = 0;
        for (int i = 0; yytname[i]; ++i) {
            if (yytname[i][0] == '\'') continue;
            nameTablep[iout++] = yytname[i];
        }
    }
    if (token >= 255) {
        return nameTablep[token - 255];
    } else {
        static char s_ch[2];
        s_ch[0] = token;
        s_ch[1] = '\0';
        return s_ch;
    }
#else
    return "";
#endif
}

void V3ParseImp::candidatePli(VSpellCheck* spellerp) {
#if !YYERROR_VERBOSE
#error "Need lex token names"
#endif
    for (int i = 0; yytname[i]; ++i) {
        if (yytname[i][0] != '\"') continue;
        if (yytname[i][1] != '$') continue;
        spellerp->pushCandidate(string{yytname[i]}.substr(1, strlen(yytname[i]) - 2));
    }
}

void V3ParseImp::parserClear() {
    // Clear up any dynamic memory V3Parser required
    VARDTYPE(nullptr);
    GRAMMARP->setNetDelay(nullptr);
    GRAMMARP->setScopedSigAttr(nullptr);
}

//======================================================================
// V3ParseGrammar functions requiring bison state

AstArg* V3ParseGrammar::argWrapList(AstNodeExpr* nodep) {
    // Convert list of expressions to list of arguments
    AstArg* outp = nullptr;
    while (nodep) {
        AstNodeExpr* const nextp = VN_AS(nodep->nextp(), NodeExpr);
        if (nextp) nextp->unlinkFrBackWithNext();
        outp = AstNode::addNext(outp, new AstArg{nodep->fileline(), "", nodep});
        nodep = nextp;
    }
    return outp;
}

AstAssignW* V3ParseGrammar::createSupplyExpr(FileLine* fileline, const string& name, int value) {
    AstAssignW* assignp = new AstAssignW{fileline, new AstParseRef{fileline, name},
                                         value ? new AstConst{fileline, AstConst::All1{}}
                                               : new AstConst{fileline, AstConst::All0{}}};
    AstStrengthSpec* strengthSpecp
        = new AstStrengthSpec{fileline, VStrength::SUPPLY, VStrength::SUPPLY};
    assignp->strengthSpecp(strengthSpecp);
    return assignp;
}

AstRange* V3ParseGrammar::scrubRangeMulti(AstNodeRange* nrangep) {
    // Remove any UnsizedRange's from list; preserves multi-dim chain via nextp().
    for (AstNodeRange* const nodep : VNList<AstNodeRange>{nrangep}) {
        if (!VN_IS(nodep, Range)) {
            nodep->v3error(
                "Unsupported or syntax error: Unsized range in instance or other declaration");
            nodep->unlinkFrBack();
            VL_DO_DANGLING(nodep->deleteTree(), nodep);
        }
    }
    return VN_CAST(nrangep, Range);
}
AstRange* V3ParseGrammar::scrubRange(AstNodeRange* nrangep) {
    AstRange* const rangep = scrubRangeMulti(nrangep);
    if (rangep && rangep->nextp()) {
        // Gate primitives only support a single dimension
        rangep->nextp()->v3warn(E_UNSUPPORTED, "Unsupported: Multidimensional gate instances.");
        rangep->nextp()->unlinkFrBackWithNext()->deleteTree();
    }
    return rangep;
}

AstNodePreSel* V3ParseGrammar::scrubSel(AstNodeExpr* fromp, AstNodePreSel* selp) VL_MT_DISABLED {
    // SEL(PARSELVALUE, ...) -> SEL(fromp, ...)
    AstNodePreSel* subSelp = selp;
    while (true) {
        if (VN_IS(subSelp->fromp(), ParseHolder)) break;
        if (AstNodePreSel* const lowerSelp = VN_CAST(subSelp->fromp(), NodePreSel)) {
            subSelp = lowerSelp;
            continue;
        }
        subSelp->v3fatalSrc("Couldn't find where to insert expression into select");
    }
    AstNode* subSelFromp = subSelp->fromp();
    subSelFromp->replaceWith(fromp);
    VL_DO_DANGLING(subSelFromp->deleteTree(), subSelFromp);
    return selp;
}

AstWithParse* V3ParseGrammar::scrubWithParse(AstNodeExpr* funcrefp,
                                             AstWithParse* withParsep) VL_MT_DISABLED {
    // WITHPARSE(PARSEHOLDER, ...) -> WITHPARSE(funcrefp, ...)
    AstNode* holderp = withParsep->funcrefp();
    holderp->replaceWith(funcrefp);
    VL_DO_DANGLING(holderp->deleteTree(), holderp);
    return withParsep;
}

AstNodeDType* V3ParseGrammar::createArray(AstNodeDType* basep, AstNodeRange* nrangep,
                                          bool isPacked) {
    // Split RANGE0-RANGE1-RANGE2
    // into ARRAYDTYPE0(ARRAYDTYPE1(ARRAYDTYPE2(BASICTYPE3), RANGE), RANGE)
    AstNodeDType* arrayp = basep;
    if (nrangep) {  // Maybe no range - return unmodified base type
        while (nrangep->nextp()) nrangep = VN_AS(nrangep->nextp(), NodeRange);
        while (nrangep) {
            AstNodeRange* const prevp = VN_AS(nrangep->backp(), NodeRange);
            if (prevp) nrangep->unlinkFrBack();
            AstRange* const rangep = VN_CAST(nrangep, Range);
            if (rangep && isPacked) {
                arrayp
                    = new AstPackArrayDType{rangep->fileline(), VFlagChildDType{}, arrayp, rangep};
            } else if (rangep
                       && (VN_IS(rangep->leftp(), Unbounded)
                           || VN_IS(rangep->rightp(), Unbounded))) {
                arrayp = new AstQueueDType{nrangep->fileline(), VFlagChildDType{}, arrayp,
                                           rangep->rightp()->cloneTree(true)};
                VL_DO_DANGLING(nrangep->deleteTree(), nrangep);
            } else if (rangep) {
                arrayp = new AstUnpackArrayDType{rangep->fileline(), VFlagChildDType{}, arrayp,
                                                 rangep};
            } else if (VN_IS(nrangep, UnsizedRange)) {
                arrayp = new AstDynArrayDType{nrangep->fileline(), VFlagChildDType{}, arrayp};
                VL_DO_DANGLING(nrangep->deleteTree(), nrangep);
            } else if (VN_IS(nrangep, BracketRange)) {
                const AstBracketRange* const arangep = VN_AS(nrangep, BracketRange);
                AstNode* const keyp = arangep->elementsp()->unlinkFrBack();
                arrayp = new AstBracketArrayDType{nrangep->fileline(), VFlagChildDType{}, arrayp,
                                                  keyp};
                VL_DO_DANGLING(nrangep->deleteTree(), nrangep);
            } else if (VN_IS(nrangep, WildcardRange)) {
                arrayp = new AstWildcardArrayDType{nrangep->fileline(), VFlagChildDType{}, arrayp};
                VL_DO_DANGLING(nrangep->deleteTree(), nrangep);
            } else {
                UASSERT_OBJ(0, nrangep, "Expected range or unsized range");
            }
            nrangep = prevp;
        }
    }
    return arrayp;
}

AstVar* V3ParseGrammar::createVariable(FileLine* fileline, const string& name,
                                       AstNodeRange* arrayp, AstAttrOf* attrsp) {
    UINFO(5, "  creVar " << name << "  decl=" << GRAMMARP->m_varDecl << "  io="
                         << GRAMMARP->m_varIO << "  dt=" << (GRAMMARP->m_varDTypep ? "set" : ""));
    if (GRAMMARP->m_varIO == VDirection::NONE  // In non-ANSI port list
        && GRAMMARP->m_varDecl == VVarType::PORT) {
        // Just a port list with variable name (not v2k format); AstPort already created
        if (arrayp) VL_DO_DANGLING(arrayp->deleteTree(), arrayp);
        if (attrsp) {
            // TODO: Merge attributes across list? Or warn attribute is ignored
            VL_DO_DANGLING(attrsp->deleteTree(), attrsp);
        }
        return nullptr;
    }

    AstNodeDType* const dtypep = [&]() -> AstNodeDType* {
        if (GRAMMARP->m_varDecl == VVarType::WREAL) {
            // dtypep might not be null, might be implicit LOGIC before we knew better
            return new AstBasicDType{fileline, VBasicDTypeKwd::DOUBLE};
        }
        if (GRAMMARP->m_varDTypep) {
            // May make new variables with same type, so clone
            return GRAMMARP->m_varDTypep->cloneTree(false);
        }
        // Created implicitly
        if (m_insideProperty) {
            if (m_typedPropertyPort) {
                fileline->v3warn(E_UNSUPPORTED, "Untyped property port following a typed port");
            }
            return new AstBasicDType{fileline, VBasicDTypeKwd::UNTYPED};
        }
        return new AstBasicDType{fileline, LOGIC_IMPLICIT};
    }();

    // UINFO(0,"CREVAR "<<fileline->ascii()<<" decl="<<GRAMMARP->m_varDecl.ascii()<<"
    // io="<<GRAMMARP->m_varIO.ascii()<<endl);
    VVarType type = GRAMMARP->m_varDecl;
    if (type == VVarType::UNKNOWN) {  // e.g. "output" non-ANSI standalone direction (vs "reg")
        if (GRAMMARP->m_varIO.isAny()) {
            type = GRAMMARP->m_varIO.isRef() ? VVarType::VAR : VVarType::PORT;
        } else {
            fileline->v3fatalSrc("Unknown signal type declared: " << type.ascii());
        }
    }
    if (type == VVarType::GENVAR) {
        // Should be impossible as the grammar blocks this, but...
        if (arrayp) fileline->v3error("Genvars may not be arrayed: " << name);  // LCOV_EXCL_LINE
    }

    // Split RANGE0-RANGE1-RANGE2 into
    // ARRAYDTYPE0(ARRAYDTYPE1(ARRAYDTYPE2(BASICTYPE3), RANGE), RANGE)
    AstNodeDType* const arrayDTypep = createArray(dtypep, arrayp, false);

    AstVar* const nodep = new AstVar{fileline, type, name, VFlagChildDType(), arrayDTypep};
    nodep->addAttrsp(attrsp);
    nodep->ansi(m_pinAnsi);
    nodep->declTyped(m_varDeclTyped);
    nodep->lifetime(m_varLifetime);
    if (m_netDelayp) nodep->delayp(m_netDelayp->cloneTree(false));
    if (GRAMMARP->m_varDecl != VVarType::UNKNOWN) nodep->combineType(GRAMMARP->m_varDecl);
    if (GRAMMARP->m_varIO != VDirection::NONE) {
        nodep->declDirection(GRAMMARP->m_varIO);
        nodep->direction(GRAMMARP->m_varIO);
    }

    if (GRAMMARP->m_varDecl == VVarType::SUPPLY0) {
        AstAssignW* const ap = V3ParseGrammar::createSupplyExpr(fileline, nodep->name(), 0);
        AstNode::addNext<AstNode, AstNode>(nodep, new AstAlways{ap});
    }
    if (GRAMMARP->m_varDecl == VVarType::SUPPLY1) {
        AstAssignW* const ap = V3ParseGrammar::createSupplyExpr(fileline, nodep->name(), 1);
        AstNode::addNext<AstNode, AstNode>(nodep, new AstAlways{ap});
    }
    if (VN_IS(dtypep, ParseTypeDType)) {
        // Parser needs to know what is a type
        AstNode* const newp = new AstTypedefFwd{fileline, name, VFwdType::NONE};
        AstNode::addNext<AstNode, AstNode>(nodep, newp);
    }
    // Don't set dtypep in the ranging;
    // We need to autosize parameters and integers separately
    //
    // Propagate from current module tracing state
    if (nodep->isGenVar()) {
        nodep->trace(false);
    } else if (nodep->isParam() && !v3Global.opt.traceParams()) {
        nodep->trace(false);
    } else {
        nodep->trace(allTracingOn(nodep->fileline()));
    }
    if (nodep->varType().isVPIAccessible()) nodep->addAttrsp(GRAMMARP->cloneScopedSigAttr());

    // Remember the last variable created, so we can attach attributes to it in later parsing
    GRAMMARP->m_varAttrp = nodep;
    PARSEP->tagNodep(GRAMMARP->m_varAttrp);
    return nodep;
}

void V3ParseGrammar::addMember(FileLine* fileline, const string& name, AstNodeRange* arrayp,
                               AstNode* valuep) {
    // Members are appended as parsed, so the index is the number of members so far
    const int index = m_memParentp->nMembers();
    // May make new members with same type, so clone
    AstNodeDType* const dtypep
        = createArray(m_memDTypep ? m_memDTypep->cloneTree(true) : nullptr, arrayp, false);
    AstMemberDType* const memberp = new AstMemberDType{
        fileline, m_memParentp, index, name, VFlagChildDType{}, dtypep, valuep};
    memberp->rand(m_memRand);
    PARSEP->tagNodep(memberp);
    m_memParentp->addMembersp(memberp);
}

string V3ParseGrammar::unquoteString(FileLine* fileline, const std::string& text) {
    string errMsg;
    string res = VString::unquoteSVString(text, errMsg);
    if (!errMsg.empty()) fileline->v3error(errMsg.c_str());
    return res;
}

AstNode* V3ParseGrammar::createPortDecl(AstPort* portp, AstNodeRange* rangep, AstAttrOf* attrsp,
                                        AstNodeExpr* valuep) {
    const bool isAnsi = (m_varIO != VDirection::NONE || m_varDecl != VVarType::PORT);
    portp->ansi(isAnsi);
    if (isAnsi) {
        AstVar* const vp = createVariable(portp->fileline(), portp->name(), rangep, attrsp);
        if (valuep) vp->valuep(valuep);
        AstNode::addNext<AstNode, AstNode>(portp, vp);
        return portp;
    }

    // Non-ANSI port or port_reference (e.g. a, b[3:0], b[3+:2])
    if (valuep) portp->valuep(valuep);
    if (rangep) {
        AstNodeExpr* exprp = new AstParseRef{portp->fileline(), portp->name()};
        AstNodeRange* invalidRangep = nullptr;
        for (AstNodeRange *rp = rangep, *nextp; rp; rp = nextp) {
            nextp = VN_CAST(rp->nextp(), NodeRange);
            if (nextp) nextp->unlinkFrBackWithNext();
            if (AstRange* const rrp = VN_CAST(rp, Range)) {
                exprp = new AstSelExtract{rrp->fileline(), exprp, rrp->leftp()->unlinkFrBack(),
                                          rrp->rightp()->unlinkFrBack()};
            } else if (VN_IS(rp, BracketRange)
                       && VN_IS(VN_AS(rp, BracketRange)->elementsp(), NodeExpr)) {
                AstBracketRange* const brp = VN_AS(rp, BracketRange);
                if (AstNodePreSel* const preselp = VN_CAST(brp->elementsp(), SelPlus)) {
                    preselp->unlinkFrBack();
                    exprp = scrubSel(exprp, preselp);
                } else if (AstNodePreSel* const preselp = VN_CAST(brp->elementsp(), SelMinus)) {
                    preselp->unlinkFrBack();
                    exprp = scrubSel(exprp, preselp);
                } else {
                    exprp = new AstSelBit{brp->fileline(), exprp,
                                          VN_AS(brp->elementsp(), NodeExpr)->unlinkFrBack()};
                }
            } else {
                invalidRangep = AstNode::addNext(invalidRangep, rp);
                continue;
            }
            VL_DO_DANGLING(rp->deleteTree(), rp);
        }
        if (invalidRangep) {
            portp->childDTypep(
                createArray(new AstBasicDType{invalidRangep->fileline(), LOGIC_IMPLICIT},
                            invalidRangep, false));
            VL_DO_DANGLING(exprp->deleteTree(), exprp);
            if (attrsp) VL_DO_DANGLING(attrsp->deleteTree(), attrsp);
        } else {
            if (attrsp) portp->addAttrsp(attrsp);
            portp->exprp(exprp);
            portp->name("");
            portp->unnamed(true);
        }
    } else if (attrsp) {
        VL_DO_DANGLING(attrsp->deleteTree(), attrsp);
    }
    return portp;
}

AstNode* V3ParseGrammar::createExplicitPort(AstPort* portp, AstNodeExpr* exprp,
                                            AstNodeDType* dtypep, bool isVarDecl, bool declTyped,
                                            AstAttrOf* attrsp, AstNodeExpr* valuep) {
    if (isVarDecl) m_varDecl = VVarType::VAR;
    if (dtypep) {
        setDType(dtypep);
        m_varDeclTyped = declTyped;
    } else {
        setDType(nullptr);
        m_varDeclTyped = false;
    }
    const bool isAnsi = (dtypep != nullptr || isVarDecl || m_varIO != VDirection::NONE
                         || m_varDecl != VVarType::PORT);
    portp->explicitPort(true);
    portp->exprp(exprp);
    if (attrsp) portp->addAttrsp(attrsp);
    if (valuep) portp->valuep(valuep);

    if (isAnsi) {
        if (m_varIO == VDirection::NONE) m_varIO = VDirection::INPUT;
        portp->ansi(true);
        portp->direction(m_varIO);
        portp->varType(m_varDecl == VVarType::UNKNOWN ? VVarType{VVarType::PORT} : m_varDecl);
        if (dtypep) portp->childDTypep(dtypep->cloneTree(false));
    } else {
        portp->ansi(false);
    }
    PARSEP->tagNodep(portp);
    return portp;
}

AstNode* V3ParseGrammar::createAnsiPort(AstNode* portNodep, AstNodeDType* dtypep,
                                        AstNodeRange* arrayp, AstAttrOf* attrsp,
                                        AstNodeExpr* valuep) {
    setDType(dtypep);
    m_varDeclTyped = true;
    if (m_varIO == VDirection::NONE) m_varIO = VDirection::INPUT;
    if (AstPort* const portp = VN_CAST(portNodep, Port)) portp->ansi(true);
    AstVar* const vp = createVariable(portNodep->fileline(), portNodep->name(), arrayp, attrsp);
    if (valuep) vp->valuep(valuep);
    portNodep->addNext(vp);
    return portNodep;
}

int V3ParseGrammar::s_typeImpNum = 0;
