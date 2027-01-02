// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Parse module/signal name references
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
// LinkParse TRANSFORMATIONS:
//      Top-down traversal
//          Move some attributes around
//*************************************************************************

// Complex, explicit, and unnamed module port expressions are lowered to a "port proxy":
// a synthesized boundary AstVar (__Vport*) bridged to the internal signal(s) via continuous
// assign or AstAlias while leaving internal signal names untouched.

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3LinkParse.h"

#include "V3Control.h"
#include "V3Stats.h"

#include <set>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Link state, as a visitor of each AstNode

class LinkParseVisitor final : public VNVisitor {
    // NODE STATE
    // Cleared on netlist
    //  AstNode::user1()        -> bool.  True if processed
    //  AstNode::user2()        -> bool.  True if fileline recomputed
    const VNUser1InUse m_inuser1;
    const VNUser2InUse m_inuser2;

    // TYPES
    using ImplTypedefMap = std::map<std::string, AstTypedef*>;

    // STATE - across all visitors
    std::unordered_set<FileLine*> m_filelines;  // Filelines that have been seen

    // STATE - for current visit position (use VL_RESTORER)
    // If set, move AstVar->valuep() initial values to this module
    ImplTypedefMap m_implTypedef;  // Created typedefs for each <container,name>
    AstNode* m_implAbovep = nullptr;  // Innermost node to put created typedefs in or after
    AstVar* m_varp = nullptr;  // Variable we're under
    AstNodeModule* m_valueModp = nullptr;  // Module to move initial values into
    AstNodeModule* m_modp = nullptr;  // Current module
    bool m_inInterface = false;  // True when inside interface declaration
    bool m_inWaitCond = false;  // True when inside wait condition
    AstNodeProcedure* m_procedurep = nullptr;  // Current procedure
    AstNodeFTask* m_ftaskp = nullptr;  // Current task
    AstRSProd* m_rsProdp = nullptr;  // Current randsequence production
    AstNodeSchema* m_schemap = nullptr;  // Current let, sequence or property
    AstNodeBlock* m_blockp = nullptr;  // Current AstNodeBlock
    AstNodeStmt* m_blockAddAutomaticStmtp = nullptr;  // Initial statements to add to block
    AstNodeStmt* m_blockAddStaticStmtp = nullptr;  // Initial statements to add to block
    AstNodeDType* m_dtypep = nullptr;  // Current data type
    AstNodeExpr* m_defaultInSkewp = nullptr;  // Current default input skew
    AstNodeExpr* m_defaultOutSkewp = nullptr;  // Current default output skew
    AstCoverpoint* m_coverpointp = nullptr;  // Current coverpoint
    AstCoverCross* m_crossp = nullptr;  // Current cross
    std::map<string, const AstCoverpoint*> m_coverpoints;  // Current covergroup's, by name
    int m_anonUdpId = 0;  // Counter for anonymous UDP instances
    int m_coverpointNum = 0;  // Counter for unnamed coverpoints within current covergroup
    int m_genblkAbove = 0;  // Begin block number of if/case/for above
    int m_genblkNum = 0;  // Begin block number, 0=none seen
    int m_beginDepth = 0;  // How many begin blocks above current node within current AstNodeModule
    int m_randSequenceNum = 0;  // RandSequence uniqify number
    VLifetime m_lifetime = VLifetime::STATIC_IMPLICIT;  // Propagating lifetime
    bool m_lifetimeAllowed = false;  // True to allow lifetime settings
    bool m_hasTimingControl = false;  // If current task has timing control
    bool m_moduleWithGenericIface = false;  // If current module contains generic interface
    std::set<AstVar*> m_portDups;  // Non-ANSI port datatype duplicating input/output decls

    // STATE - Statistic tracking
    VDouble0 m_statModules;  // Number of modules seen

    // METHODS
    void cleanFileline(AstNode* nodep) {
        if (nodep->user2SetOnce()) return;  // Process once
        // We make all filelines unique per AstNode.  This allows us to
        // later turn off messages on a fileline when an issue is found
        // so that messages on replicated blocks occur only once,
        // without suppressing other token's messages as a side effect.
        // We could have verilog.l create a new one on every token,
        // but that's a lot more structures than only doing AST nodes.
        // TODO: Many places copy the filename when suppressing warnings,
        // perhaps audit to make consistent and this is no longer needed
        if (m_filelines.find(nodep->fileline()) != m_filelines.end()) {
            nodep->fileline(new FileLine{nodep->fileline()});
        }
        m_filelines.insert(nodep->fileline());
        if (VN_IS(nodep, NodeStmt)) checkEndRunOn(nodep);
    }

    void checkEndRunOn(AstNode* nodep) {
        // Statement run on after an 'end' that starts its line, with the
        // following line indented deeper, as if the statement were
        // e.g. the body of an 'else' that is missing
        FileLine* const flp = nodep->fileline();
        const std::string prefix = flp->sourcePrefix(flp->firstColumn());
        const std::string::size_type prefixPos = prefix.find_first_not_of(" \t");
        // Intionally doesn't match end with tab, as unsure what is intent
        if (prefixPos == std::string::npos
            || prefix.compare(prefixPos, std::strlen("end "), "end ") != 0)
            return;
        // Statement starts after "end[ \t]+"
        if (prefix.find_first_not_of(" \t", prefixPos + std::strlen("end")) != std::string::npos)
            return;
        const std::string prefixIndent = prefix.substr(0, prefixPos);
        const std::string nextSource = flp->sourceNextLine();
        const std::string::size_type nextPos = nextSource.find_first_not_of(" \t\n");
        if (nextPos == std::string::npos) return;  // Blank line
        const std::string nextIndent = nextSource.substr(0, nextPos);
        if (nextIndent.size() <= prefixIndent.size()
            || nextIndent.compare(0, prefixPos, prefixIndent) != 0)
            return;
        nodep->v3warn(MISINDENT, "Misleading indentation, was 'end' intended to be 'end else'?\n"
                                     << nodep->warnContextPrimary());
    }

    string nameFromTypedef(AstNode* nodep) {
        // Try to find a name for a typedef'ed enum/struct
        if (const AstTypedef* const typedefp = VN_CAST(nodep->backp(), Typedef)) {
            // Create a name for the enum, to aid debug and tracing
            // This name is not guaranteed to be globally unique (due to later parameterization)
            string above;
            if (m_modp && VN_IS(m_modp, Package)) {
                above = m_modp->name() + "::";
            } else if (m_modp) {
                above = m_modp->name() + ".";
            }
            return above + typedefp->name();
        }
        return "";
    }

    void visitIterateNodeDType(AstNodeDType* nodep) {
        if (nodep->user1SetOnce()) return;  // Process only once.
        cleanFileline(nodep);
        VL_RESTORER(m_dtypep);
        m_dtypep = nodep;
        iterateChildren(nodep);
    }
    // Warn if a packed dimension is a C-style '[size]', which the grammar accepts
    static void warnPackedSize(const AstRange* rangep) {
        if (rangep && rangep->fromBracket()) {
            rangep->v3warn(
                NONSTD, "Non-standard C-style packed dimension '[size]' (IEEE 1800-2023 7.4.1)\n"
                            << rangep->warnMore() << "... Suggest use equivalent '[0:size-1]'");
        }
    }

    bool nestedIfBegin(AstGenBlock* nodep) {  // Point at begin inside the GenIf/GenCaseItem
        // IEEE says directly nested item is not a new block
        // The genblk name will get attached to the if true/false LOWER begin block(s)
        //    1: GENIF
        // -> 1:3: GENBLOCK [IMPLIED]  // nodep passed to this function
        //    1:3:1: GENIF
        //    1:3:1:2: GENBLOCK genblk1 [IMPLIED]
        // Likewise for a generate case item holding only a generate if
        //    1: GENCASEITEM
        // -> 1:2: GENBLOCK [IMPLIED]  // nodep passed to this function
        //    1:2:1: GENIF
        const AstNode* const backp = nodep->backp();
        return (nodep->implied()  // User didn't provide begin/end
                && ((VN_IS(backp, GenIf) && VN_CAST(backp, GenIf)->elsesp() == nodep)
                    || VN_IS(backp, GenCaseItem))
                && !nodep->nextp()  // No other statements under upper genif else/case item
                && (VN_IS(nodep->itemsp(), GenIf))  // Begin has if underneath
                && !nodep->itemsp()->nextp());  // Has only one item
    }

    void checkIndent(AstNode* nodep, AstNode* childp) {
        // Try very hard to avoid false positives
        AstNode* nextp = nodep->nextp();
        if (!childp) return;
        if (!nextp && VN_IS(nodep, Loop)) {
            // Compare with what follows the begin ending with the loop, or with the next fork item
            AstNode* abovep = nodep->backp();
            if (VN_IS(abovep, Begin)) {
                nextp = abovep->nextp();
                abovep = abovep->backp();
            }
            if (!nextp && VN_IS(abovep, ForkItem)) nextp = abovep->nextp();
        }
        if (!nextp) return;
        if (VN_IS(childp, Begin) || VN_IS(childp, GenBlock)) return;
        FileLine* const nodeFlp = nodep->fileline();
        FileLine* const childFlp = childp->fileline();
        FileLine* const nextFlp = nextp->fileline();
        // UINFO(0, "checkInd " << nodeFlp->firstColumn() << " " << nodep);
        // UINFO(0, "  child  " << childFlp->firstColumn() << " " << childp);
        // UINFO(0, " next    " << nextFlp->firstColumn() << " " << nextp);
        // Same filename, later line numbers (no macro magic going on)
        if (nodeFlp->filenameno() != childFlp->filenameno()) return;
        if (nodeFlp->filenameno() != nextFlp->filenameno()) return;
        if (nodeFlp->lastLineno() >= childFlp->firstLineno()) return;
        if (childFlp->lastLineno() >= nextFlp->firstLineno()) return;
        // This block has indent 'a'
        // Child block has indent 'b' where indent('b') > indent('a')
        // Next block has indent 'b'
        // (note similar code below)
        if (!(nodeFlp->firstColumn() < childFlp->firstColumn()
              && nextFlp->firstColumn() >= childFlp->firstColumn()))
            return;
        // Might be a tab difference in spaces up to the node prefix, if so
        // just ignore this warning
        // Note it's correct we look at nodep's column in all of these
        const std::string nodePrefix = nodeFlp->sourcePrefix(nodeFlp->firstColumn());
        const std::string childPrefix = childFlp->sourcePrefix(nodeFlp->firstColumn());
        const std::string nextPrefix = nextFlp->sourcePrefix(nodeFlp->firstColumn());
        if (childPrefix != nodePrefix) return;
        if (nextPrefix != childPrefix) return;
        // Some file lines start after the indentation, so make another check
        // using actual file contents
        const std::string nodeSource = nodeFlp->source();
        const std::string childSource = childFlp->source();
        const std::string nextSource = nextFlp->source();
        if (!(VString::leadingWhitespaceCount(nodeSource)
                  < VString::leadingWhitespaceCount(childSource)
              && VString::leadingWhitespaceCount(nextSource)
                     >= VString::leadingWhitespaceCount(childSource)))
            return;
        nextp->v3warn(MISINDENT,
                      "Misleading indentation\n"
                          << nextp->warnContextPrimary() << '\n'
                          << nodep->warnOther()
                          << "... Expected indentation matching this earlier statement's line:\n"
                          << nodep->warnContextSecondary());
    }

    void collectPorts(AstNode* nodeListp) {
        // V3LinkDot hasn't run yet, so have VAR for pre-IEEE 'input' and
        // separate var for pre-IEEE 'integer'.
        std::unordered_map<std::string, AstVar*> portNames;
        for (AstNode* const nodep : VNList<AstNode>{nodeListp}) {
            if (AstVar* const varp = VN_CAST(nodep, Var)) {
                if (varp->isIO() && !varp->isFuncReturn()) portNames.emplace(varp->name(), varp);
            }
        }
        for (AstNode* const nodep : VNList<AstNode>{nodeListp}) {
            if (AstVar* const varp = VN_CAST(nodep, Var)) {
                if (varp->isIO()) continue;
                const auto it = portNames.find(varp->name());
                if (it == portNames.end()) continue;
                AstVar* const iop = it->second;
                UINFO(9, "Non-ANSI port dtype declaration " << varp);
                if (!iop->valuep() && varp->valuep())
                    iop->valuep(varp->valuep()->unlinkFrBackWithNext());
                m_portDups.emplace(varp);
            }
        }
    }

    struct PortLowerCtx final {
        class PortDirMask final {
            static constexpr unsigned BIT_IN = 1U;
            static constexpr unsigned BIT_OUT = 2U;
            static constexpr unsigned BIT_INOUT = 4U;
            static constexpr unsigned BIT_REF = 8U;
            unsigned m_mask = 0;  // Bitmask of seen port directions

        public:
            void add(const AstVar* varp) {
                if (varp->isRef() || varp->isConstRef()) {
                    m_mask |= BIT_REF;
                } else if (varp->isInout()) {
                    m_mask |= BIT_INOUT;
                } else if (varp->isWritable()) {
                    m_mask |= BIT_OUT;
                } else {
                    m_mask |= BIT_IN;
                }
            }
            int count() const {
                return ((m_mask & BIT_IN) ? 1 : 0) + ((m_mask & BIT_OUT) ? 1 : 0)
                       + ((m_mask & BIT_INOUT) ? 1 : 0) + ((m_mask & BIT_REF) ? 1 : 0);
            }
            bool isMixed() const { return count() > 1; }
            bool hasRef() const { return (m_mask & BIT_REF) != 0; }
            bool isInout() const { return m_mask == BIT_INOUT; }
            bool isOut() const { return m_mask == BIT_OUT; }
            bool isIn() const { return m_mask == BIT_IN; }
        };

        struct PortExprRef final {
            AstParseRef* m_refp;  // Parse reference inside port expression
            AstVar* m_varp;  // Resolved module variable, or nullptr if undeclared
        };
        // Suppresses USEBEFOREDECL on parse references inside a port-header expression.
        class LinkParsePortRefVisitor final : public VNVisitor {
            void visit(AstParseRef* refp) override {
                FileLine* const refFl = new FileLine{refp->fileline()};
                refFl->modifyWarnOff(V3ErrorCode::USEBEFOREDECL, true);
                refp->fileline(refFl);
            }
            void visit(AstNode* nodep) override { iterateChildren(nodep); }

        public:
            explicit LinkParsePortRefVisitor(AstNodeExpr* exprp) { iterate(exprp); }
        };

        LinkParseVisitor& m_visitor;  // Enclosing visitor for deferred node deletion
        const std::unordered_map<std::string, AstVar*>& m_vars;  // Module-level vars by name
        const std::unordered_map<std::string, AstVar*>&
            m_portDupVars;  // Non-ANSI port redeclaration vars by name
        const std::unordered_set<std::string>& m_params;  // Module parameter names
        std::vector<AstVar*> m_nansiWrappedVars;  // Non-ANSI IO vars wrapped by port proxies
        std::vector<AstNode*> m_deferredStmts;  // Bridge assigns/aliases appended after scan

        PortLowerCtx(LinkParseVisitor& visitor,
                     const std::unordered_map<std::string, AstVar*>& vars,
                     const std::unordered_map<std::string, AstVar*>& portDupVars,
                     const std::unordered_set<std::string>& params)
            : m_visitor{visitor}
            , m_vars{vars}
            , m_portDupVars{portDupVars}
            , m_params{params} {}

        static string portNameMsg(const AstPort* portp) {
            return portp->isUnnamed() ? "<unnamed>"s : portp->prettyNameQ();
        }
        AstVar* findVar(const std::string& name) const {
            const auto it = m_vars.find(name);
            return it != m_vars.end() ? it->second : nullptr;
        }
        VVarType resolveInoutNetType(const AstVar* varp) const {
            VVarType vt = varp->varType();
            if (vt.isPort()) {
                const auto it = m_portDupVars.find(varp->name());
                if (it != m_portDupVars.end()) {
                    vt = it->second->varType();
                } else if (varp->isDeclTyped()) {
                    vt = VVarType::VAR;
                }
            }
            return (vt.isPort() || vt == VVarType::TRIWIRE) ? VVarType{VVarType::WIRE} : vt;
        }
        void collectRefs(AstNode* nodep, std::vector<PortExprRef>& outRefs, bool checkErrors,
                         bool& hadError) const {
            if (AstParseRef* const refp = VN_CAST(nodep, ParseRef)) {
                AstVar* const varp = findVar(refp->name());
                if (checkErrors) {
                    if (!varp) {
                        refp->v3error("Input/output/inout declaration not found for port: "
                                      << refp->prettyNameQ());
                        hadError = true;
                    } else if (varp->isIfaceRef() && !varp->isIfaceParent()) {
                        refp->v3warn(E_UNSUPPORTED,
                                     "Unsupported: Interface port in non-ANSI port expression"
                                     " (IEEE 1800-2023 23.2.2.1): "
                                         << refp->prettyNameQ());
                        hadError = true;
                    } else if (!varp->isIO()) {
                        refp->v3error("Non-ANSI port expression references non-port signal"
                                      " (IEEE 1800-2023 23.2.2.1): "
                                      << refp->prettyNameQ());
                        hadError = true;
                    }
                }
                outRefs.push_back(PortExprRef{refp, varp});
                return;
            }
            if (const AstConcat* const concatp = VN_CAST(nodep, Concat)) {
                collectRefs(concatp->lhsp(), outRefs, checkErrors, hadError);
                collectRefs(concatp->rhsp(), outRefs, checkErrors, hadError);
            } else if (const AstReplicate* const repp = VN_CAST(nodep, Replicate)) {
                collectRefs(repp->srcp(), outRefs, checkErrors, hadError);
            } else if (const AstNodePreSel* const selp = VN_CAST(nodep, NodePreSel)) {
                collectRefs(selp->fromp(), outRefs, checkErrors, hadError);
            }
        }
        bool checkInoutNetTypes(AstPort* portp, const std::vector<PortExprRef>& refs,
                                VVarType& outNetType) const {
            bool hasNetType = false;
            outNetType = VVarType::WIRE;
            // Indexed loop avoids debug-iterator range-for closing-brace gcov artifact.
            for (size_t i = 0; i < refs.size(); ++i) {
                const PortExprRef& ref = refs[i];
                if (ref.m_varp) {
                    const VVarType netType = resolveInoutNetType(ref.m_varp);
                    if (!netType.isNet()) {
                        ref.m_refp->v3error("Inout port expression must reference a net"
                                            " (IEEE 1800-2023 23.3.3.2): "
                                            << ref.m_varp->prettyNameQ());
                        return false;
                    }
                    if (hasNetType && netType != outNetType) {
                        portp->v3warn(
                            E_UNSUPPORTED,
                            "Unsupported: Inout port expression mixing different net types"
                            " (IEEE 1800-2023 23.2.2): "
                                << portNameMsg(portp));
                        return false;
                    }
                    outNetType = netType;
                    hasNetType = true;
                }
            }
            return true;
        }
        bool resolveNonAnsi(AstPort* portp, AstNodeExpr* exprp, VDirection& dir,
                            VVarType& inoutNetType, std::vector<AstVar*>& wrappedVars) {
            std::vector<PortExprRef> refs;
            bool hadError = false;
            collectRefs(exprp, refs, true, hadError);
            if (hadError) return false;
            PortDirMask dirMask;
            for (const PortExprRef& ref : refs) {
                UASSERT_OBJ(ref.m_varp, ref.m_refp, "Missing var after collectRefs");
                UASSERT_OBJ(ref.m_varp->isIO(), ref.m_varp, "Non-IO var after collectRefs");
                dirMask.add(ref.m_varp);
            }
            if (dirMask.isMixed()) {
                portp->v3warn(E_UNSUPPORTED,
                              "Unsupported: Mixed-direction port expression"
                              " (IEEE 1800-2023 23.2.2.1): "
                                  << portNameMsg(portp));
                return false;
            }
            if (dirMask.hasRef()) {
                dir = refs.front().m_varp->direction();
            } else if (dirMask.isInout()) {
                dir = VDirection::INOUT;
                if (!checkInoutNetTypes(portp, refs, inoutNetType)) return false;
            } else if (dirMask.isOut()) {
                dir = VDirection::OUTPUT;
            } else if (dirMask.isIn()) {
                dir = VDirection::INPUT;
            } else {
                exprp->v3error("Non-ANSI port expression must reference a module port"
                               " (IEEE 1800-2023 23.2.2.1).");
                return false;
            }
            for (const PortExprRef& ref : refs) wrappedVars.push_back(ref.m_varp);
            return true;
        }
        void emitBridge(FileLine* fl, AstVar* proxyVarp, AstNodeExpr* exprp, VDirection dir) {
            if (dir == VDirection::REF) {
                AstParseRef* const refp = VN_CAST(exprp, ParseRef);
                if (!refp) {
                    if (VN_IS(exprp, NodePreSel) || VN_IS(exprp, Dot)) {
                        exprp->v3warn(
                            E_UNSUPPORTED,
                            "Unsupported: Ref port expression with select or member access.");
                    } else {
                        exprp->v3error("Ref port expression must be a variable reference"
                                       " (IEEE 1800-2023 23.2.2.3).");
                    }
                    VL_DO_DANGLING(m_visitor.pushDeletep(exprp), exprp);
                    return;
                }
                if (const AstVar* const targetVarp = findVar(refp->name())) {
                    if (targetVarp->isNet()) {
                        refp->v3error("Net cannot be connected to ref port"
                                      " (IEEE 1800-2023 23.2.2.3): "
                                      << refp->prettyNameQ());
                        VL_DO_DANGLING(m_visitor.pushDeletep(exprp), exprp);
                        return;
                    }
                }
                AstNodeExpr* const itemsp = new AstVarRef{fl, proxyVarp, VAccess::READWRITE};
                itemsp->addNext(exprp);
                m_deferredStmts.push_back(new AstAlias{fl, itemsp});
            } else if (dir == VDirection::INOUT) {
                AstNodeExpr* const itemsp = new AstVarRef{fl, proxyVarp, VAccess::READWRITE};
                itemsp->addNext(exprp);
                m_deferredStmts.push_back(new AstAlias{fl, itemsp});
            } else if (dir.isWritable()) {
                m_deferredStmts.push_back(new AstAlways{
                    new AstAssignW{fl, new AstVarRef{fl, proxyVarp, VAccess::WRITE}, exprp}});
            } else {
                m_deferredStmts.push_back(new AstAlways{
                    new AstAssignW{fl, exprp, new AstVarRef{fl, proxyVarp, VAccess::READ}}});
            }
        }
        static VVarType portProxyVarType(VDirection dir, VVarType inoutNetType) {
            if (dir == VDirection::INOUT) return inoutNetType;
            if (dir == VDirection::REF) return VVarType::VAR;
            return VVarType::PORT;
        }
        bool lowerPort(AstPort* portp) {
            FileLine* const fl = portp->fileline();
            AstNodeExpr* exprp = portp->exprp() ? portp->exprp()->unlinkFrBack() : nullptr;
            if (!exprp && !portp->isExplicit() && !portp->name().empty()) {
                exprp = new AstParseRef{fl, portp->name()};
            }
            if (!portp->isUnnamed() && m_params.count(portp->name())) {
                portp->v3error("Port name conflicts with parameter (IEEE 1800-2023 23.2.2): "
                               << portp->prettyNameQ());
                if (exprp) VL_DO_DANGLING(m_visitor.pushDeletep(exprp), exprp);
                return false;
            }
            // Keep internal names untouched; isolate proxy under a __Vport* name
            const string proxyName
                = portp->isUnnamed()
                      ? ("__Vport" + std::to_string(portp->pinNum()))
                      : ("__Vport" + std::to_string(portp->pinNum()) + "_" + portp->name());
            const auto makeProxy
                = [&](VDirection dir, VVarType vtype, AstNodeDType* dtp) -> AstVar* {
                AstVar* const proxyVarp = new AstVar{fl, vtype, proxyName, VFlagChildDType{}, dtp};
                if (!portp->isUnnamed()) proxyVarp->origName(portp->name());
                portp->name(proxyName);
                proxyVarp->direction(dir);
                proxyVarp->declDirection(dir);
                proxyVarp->ansi(portp->direction() != VDirection::NONE);
                proxyVarp->isPortProxy(true);
                proxyVarp->isPortProxyUnnamed(portp->isUnnamed());
                proxyVarp->trace(false);
                proxyVarp->pinNum(portp->pinNum());
                portp->addHereThisAsNext(proxyVarp);
                return proxyVarp;
            };
            VDirection dir = portp->direction();
            VVarType inoutNetType = VVarType::WIRE;
            std::vector<AstVar*> wrappedVars;
            if (exprp) {
                // Port-header expressions legally reference declarations in the module body
                LinkParsePortRefVisitor{exprp};
                if (dir == VDirection::NONE) {
                    if (!resolveNonAnsi(portp, exprp, dir, inoutNetType, wrappedVars)) {
                        VL_DO_DANGLING(m_visitor.pushDeletep(exprp), exprp);
                        return false;
                    }
                } else if (dir == VDirection::INOUT) {
                    std::vector<PortExprRef> refs;
                    bool hadError = false;
                    collectRefs(exprp, refs, false, hadError);
                    if (!checkInoutNetTypes(portp, refs, inoutNetType)) {
                        VL_DO_DANGLING(m_visitor.pushDeletep(exprp), exprp);
                        return false;
                    }
                }
            }
            if (dir == VDirection::CONSTREF) {
                portp->v3warn(E_UNSUPPORTED,
                              "Unsupported: const ref in explicit/complex port expression"
                              " (IEEE 1800-2023 13.5.2): "
                                  << portNameMsg(portp));
                if (exprp) VL_DO_DANGLING(m_visitor.pushDeletep(exprp), exprp);
                return false;
            }
            if (!exprp) {
                if (dir == VDirection::NONE) dir = VDirection::INPUT;
                makeProxy(dir, portProxyVarType(dir, inoutNetType),
                          new AstBasicDType{fl, VBasicDTypeKwd::LOGIC});
                return true;
            }
            for (AstVar* const varp : wrappedVars) m_nansiWrappedVars.push_back(varp);
            AstNodeDType* const dtp
                = new AstRefDType{fl, AstRefDType::FlagTypeOfExpr{}, exprp->cloneTree(false)};
            AstVar* const proxyVarp = makeProxy(dir, portProxyVarType(dir, inoutNetType), dtp);
            emitBridge(fl, proxyVarp, exprp, dir);
            return true;
        }
    };

    void lowerComplexPorts(AstNodeModule* modp) {
        bool hasExplicitOrUnnamed = false;
        for (AstNode* const stmtp : modp->stmtspList()) {
            const AstPort* const portp = VN_CAST(stmtp, Port);
            if (portp && (portp->isExplicit() || portp->isUnnamed())) {
                hasExplicitOrUnnamed = true;
                break;
            }
        }
        if (!hasExplicitOrUnnamed) return;

        bool hasAnsi = false;
        bool hasComplexNonAnsi = false;
        bool mixReported = false;
        const auto reportMix = [&](AstNode* errp) {
            if (!mixReported) {
                mixReported = true;
                errp->v3error("Mixing ANSI and non-ANSI port declarations in module "
                              "header (IEEE 1800-2023 23.2.2)");
            }
        };
        std::unordered_map<std::string, AstVar*> varsByName;
        std::unordered_set<std::string> dupIoNames;
        std::unordered_map<std::string, AstVar*> portDupVars;
        std::unordered_set<std::string> paramNames;
        for (AstNode* const stmtp : modp->stmtspList()) {
            if (AstPort* const portp = VN_CAST(stmtp, Port)) {
                if (portp->direction() != VDirection::NONE) {
                    if (hasComplexNonAnsi) reportMix(portp);
                    hasAnsi = true;
                } else if (portp->isExplicit() || portp->isUnnamed()) {
                    if (hasAnsi) reportMix(portp);
                    hasComplexNonAnsi = true;
                }
            } else if (AstVar* const varp = VN_CAST(stmtp, Var)) {
                if (varp->isIO() && varp->isAnsi()) {
                    if (hasComplexNonAnsi) reportMix(varp);
                    hasAnsi = true;
                }
                if (m_portDups.count(varp)) {
                    portDupVars.emplace(varp->name(), varp);
                    continue;
                }
                const auto emp = varsByName.emplace(varp->name(), varp);
                if (!emp.second && varp->isIO() && emp.first->second->isIO()) {
                    dupIoNames.emplace(varp->name());
                }
                if (varp->isGParam()) paramNames.emplace(varp->name());
            }
        }
        PortLowerCtx ctx{*this, varsByName, portDupVars, paramNames};
        std::unordered_map<AstVar*, int> targetCounts;
        for (AstNode* const stmtp : modp->stmtspList()) {
            const AstPort* const portp = VN_CAST(stmtp, Port);
            if (!portp || portp->direction() != VDirection::NONE) continue;
            if (portp->isExplicit() || portp->isUnnamed()) {
                if (portp->exprp()) {
                    std::vector<PortLowerCtx::PortExprRef> refs;
                    bool hadError = false;
                    ctx.collectRefs(portp->exprp(), refs, false, hadError);
                    for (const PortLowerCtx::PortExprRef& ref : refs) {
                        if (ref.m_varp) ++targetCounts[ref.m_varp];
                    }
                }
            } else if (AstVar* const varp = ctx.findVar(portp->name())) {
                if (!varp->isAnsi()) ++targetCounts[varp];
            }
        }
        std::unordered_map<std::string, AstPort*> seenPorts;
        std::vector<AstPort*> deletePorts;
        for (AstNode* const stmtp : modp->stmtspList()) {
            AstPort* const portp = VN_CAST(stmtp, Port);
            if (!portp) continue;
            const bool isExplicitOrUnnamed = portp->isExplicit() || portp->isUnnamed();
            AstVar* const bareVarp = isExplicitOrUnnamed ? nullptr : ctx.findVar(portp->name());
            // Also proxy a single named bare port when an explicit/unnamed port shares its signal
            // (e.g. `module m(w, .b(w))`); repeated bare ports are already marked unnamed in
            // V3LinkCells.
            const bool isSharedBare = bareVarp && bareVarp->isIO() && !bareVarp->isAnsi()
                                      && !dupIoNames.count(bareVarp->name())
                                      && targetCounts[bareVarp] > 1;
            AstPort* dupOrigp = nullptr;
            if (!portp->isUnnamed()) {
                const auto emp = seenPorts.emplace(portp->name(), portp);
                if (!emp.second && (isExplicitOrUnnamed || emp.first->second->isExplicit())) {
                    dupOrigp = emp.first->second;
                }
            }
            if (dupOrigp) {
                portp->v3error("Duplicate declaration of port: "
                               << portp->prettyNameQ() << '\n'
                               << portp->warnContextPrimary() << '\n'
                               << dupOrigp->warnOther() << "... Location of original declaration\n"
                               << dupOrigp->warnContextSecondary());
                deletePorts.push_back(portp);
            } else if ((isExplicitOrUnnamed || isSharedBare) && !ctx.lowerPort(portp)) {
                deletePorts.push_back(portp);
            }
        }
        for (AstPort* const portp : deletePorts) {
            VL_DO_DANGLING(pushDeletep(portp->unlinkFrBack()), portp);
        }
        for (AstVar* const varp : ctx.m_nansiWrappedVars) {
            if (!varp->isIO()) continue;
            if (varp->isInput()) varp->isPortWrappedInput(true);
            varp->direction(VDirection::NONE);
            varp->declDirection(VDirection::NONE);
            // Untyped non-ANSI ports default to nets (IEEE 1800-2023 23.2.2.3);
            // keep PORT and order any redeclaration after it so V3LinkDot merges into PORT.
            if (varp->varType().isPort()) {
                const auto it = portDupVars.find(varp->name());
                if (it != portDupVars.end()) {
                    varp->addNextHere(it->second->unlinkFrBack());
                } else {
                    varp->varType(varp->isDeclTyped() ? VVarType::VAR : VVarType::WIRE);
                }
            }
        }
        for (AstNode* const stmtp : ctx.m_deferredStmts) modp->addStmtsp(stmtp);
    }

    AstNodeStmt* getBlockAdds() {
        AstNodeStmt* addsp = nullptr;
        // Add a single AstInitial...Stmt as the statements within may
        // depend on each other, e.g. "var a=1; var b=a;" (but must be a constant expression)
        if (m_blockAddStaticStmtp)
            addsp = AstNode::addNext(addsp,
                                     new AstInitialStaticStmt{m_blockAddStaticStmtp->fileline(),
                                                              m_blockAddStaticStmtp});
        if (m_blockAddAutomaticStmtp)
            addsp = AstNode::addNext(
                addsp, new AstInitialAutomaticStmt{m_blockAddAutomaticStmtp->fileline(),
                                                   m_blockAddAutomaticStmtp});
        m_blockAddStaticStmtp = nullptr;
        m_blockAddAutomaticStmtp = nullptr;
        return addsp;
    }

    // VISITORS
    void visit(AstNodeFTask* nodep) override {
        if (nodep->user1SetOnce()) return;  // Process only once.
        // Mark class methods
        if (VN_IS(m_modp, Class)) nodep->classMethod(true);

        V3Control::applyFTask(m_modp, nodep);
        cleanFileline(nodep);
        VL_RESTORER(m_implAbovep);
        m_implAbovep = nodep;
        VL_RESTORER(m_ftaskp);
        m_ftaskp = nodep;
        VL_RESTORER(m_blockAddAutomaticStmtp);
        m_blockAddAutomaticStmtp = nullptr;
        VL_RESTORER(m_blockAddStaticStmtp);
        m_blockAddStaticStmtp = nullptr;
        VL_RESTORER(m_lifetime);
        VL_RESTORER(m_lifetimeAllowed);
        m_lifetimeAllowed = true;
        VL_RESTORER(m_hasTimingControl);
        m_hasTimingControl
            = nodep->exists([](const AstNode* const nodep) { return nodep->isTimingControl(); });
        if (!nodep->lifetime().isNone()) {
            m_lifetime = nodep->lifetime().makeImplicit();
        } else {
            if (nodep->classMethod()) {
                // Class methods are automatic by default
                m_lifetime = VLifetime::AUTOMATIC_IMPLICIT;
            } else if (nodep->dpiImport()) {
                // DPI-imported functions don't have lifetime specifiers
                m_lifetime = VLifetime::NONE;
            }
            nodep->lifetime(m_lifetime);
        }
        if (nodep->classMethod() && nodep->lifetime().isStatic()) {
            nodep->v3error("Class function/task cannot be static lifetime ('"
                           << nodep->verilogKwd() << " static') (IEEE 1800-2023 6.21)\n"
                           << nodep->warnMore() << "... May have intended 'static "
                           << nodep->verilogKwd() << "'");
        }

        VL_RESTORER_COPY(m_portDups);
        collectPorts(nodep->declsp());

        iterateChildren(nodep);

        // Variable initializations precede the statements
        nodep->prependStmtsp(getBlockAdds());
    }
    void visit(AstNodeSchema* nodep) override {
        cleanFileline(nodep);
        VL_RESTORER(m_schemap);
        m_schemap = nodep;
        iterateChildren(nodep);
    }
    void visit(AstNodeDType* nodep) override { visitIterateNodeDType(nodep); }
    void visit(AstParamTypeDType* nodep) override {
        VL_RESTORER(m_implAbovep);
        m_implAbovep = nodep;
        visitIterateNodeDType(nodep);
    }
    void visit(AstTypedef* nodep) override {
        cleanFileline(nodep);
        VL_RESTORER(m_implAbovep);
        m_implAbovep = nodep;
        iterateChildren(nodep);
    }
    void visit(AstPackArrayDType* nodep) override {
        warnPackedSize(nodep->rangep());
        visitIterateNodeDType(nodep);
    }
    void visit(AstConstraint* nodep) override {
        v3Global.useRandomizeMethods(true);
        iterateChildren(nodep);
    }
    void visit(AstConstraintForeach* nodep) override {
        if (nodep->isSoft()) {
            nodep->v3warn(NONSTD, "Non-standard soft foreach");
            nodep->foreach([](AstConstraintExpr* exprp) { exprp->isSoft(true); });
        }
    }
    void visit(AstEnumDType* nodep) override {
        if (nodep->name() == "") {
            nodep->name(nameFromTypedef(nodep));  // Might still remain ""
        }
        visitIterateNodeDType(nodep);
    }
    void visit(AstNodeUOrStructDType* nodep) override {
        if (nodep->name() == "") {
            nodep->name(nameFromTypedef(nodep));  // Might still remain ""
        }
        visitIterateNodeDType(nodep);
    }
    void visit(AstEnumItem* nodep) override {
        // Expand ranges
        cleanFileline(nodep);
        iterateChildren(nodep);
        if (nodep->rangep()) {
            if (VL_UNCOVERABLE(!VN_IS(nodep->rangep()->leftp(), Const)  // LCOV_EXCL_START
                               || !VN_IS(nodep->rangep()->rightp(), Const))) {
                // We check this rule in the parser, so shouldn't fire
                nodep->v3error("Enum ranges must be integral, per spec");
            }  // LCOV_EXCL_STOP
            uint32_t offset_from_init = 0;
            AstEnumItem* addp = nullptr;
            FileLine* const flp = nodep->fileline();
            for (const int i : nodep->rangep()->seqLeftToRight()) {
                const string name = nodep->name() + cvtToStr(i);
                AstNodeExpr* valuep = nullptr;
                if (nodep->valuep()) {
                    // V3Width looks for Adds with same fileline as the EnumItem
                    valuep
                        = new AstAdd{flp, nodep->valuep()->cloneTree(true),
                                     new AstConst{flp, AstConst::Unsized32{}, offset_from_init}};
                }
                addp = AstNode::addNext(addp, new AstEnumItem{flp, name, nullptr, valuep});
                ++offset_from_init;
            }
            nodep->replaceWith(addp);
            VL_DO_DANGLING(nodep->deleteTree(), nodep);
        }
    }

    void visit(AstVar* nodep) override {
        cleanFileline(nodep);
        UINFO(9, "VAR " << nodep);
        VL_RESTORER(m_implAbovep);
        m_implAbovep = nodep;
        const AstClass* const classp = VN_CAST(m_modp, Class);
        if (classp && classp->isCovergroup() && nodep->isClassMember() && !nodep->isFuncLocal()
            && (nodep->declDirection().isRef() || nodep->declDirection().isConstRef())) {
            nodep->covergroupRefMember(true);
        }
        if (nodep->embeddedCovergroup()) {
            AstRefDType* const refp = VN_AS(nodep->childDTypep(), RefDType);
            refp->name(AstClass::embeddedCovergroupTypeName(refp->name()));
        }
        if (nodep->valuep()) nodep->hasUserInit(true);
        // Lifetime is of variables (IEEE 1800-2023 6.21). Parameters and genvars are constants,
        // so static, also in classes and automatic functions.
        if (nodep->isParam() || nodep->isGenVar()) nodep->lifetime(VLifetime::STATIC_IMPLICIT);
        // IEEE 1800-2023 6.21: for loop variables are automatic. verilog.y is
        // responsible for marking those.
        if (nodep->valuep() && nodep->lifetime().isNone() && m_lifetime.isStatic()
            && !nodep->isIO()
            // In task, or a procedure but not Initial/Final as executed only once
            && ((m_ftaskp && !m_ftaskp->lifetime().isStaticExplicit()) || m_procedurep)) {
            if (VN_IS(m_modp, Module) && m_ftaskp) {
                m_ftaskp->v3warn(
                    IMPLICITSTATIC,
                    "Function/task's lifetime implicitly set to static;"
                    " variables made static (IEEE 1800-2023 6.21)\n"
                        << m_ftaskp->warnMore() << "... Suggest use '" << m_ftaskp->verilogKwd()
                        << " automatic' or '" << m_ftaskp->verilogKwd() << " static'\n"
                        << m_ftaskp->warnContextPrimary() << '\n'
                        << nodep->warnOther() << "... Location of implicit static variable\n"
                        << nodep->warnMore() << "... The initializer value will only be set once\n"
                        << nodep->warnContextSecondary());
            } else {
                nodep->v3warn(
                    IMPLICITSTATIC,
                    "Variable's lifetime implicitly set to static (IEEE 1800-2023 6.21)\n"
                        << nodep->warnMore() << "... The initializer value will only be set once\n"
                        << nodep->warnMore()
                        << "... Suggest use 'static' before variable declaration'");
            }
        }
        if (!m_lifetimeAllowed && nodep->lifetime().isAutomatic()) {
            nodep->v3error(
                "Module variables cannot have automatic lifetime (IEEE 1800-2023 6.21): "
                << nodep->prettyNameQ());
            nodep->lifetime(VLifetime::STATIC_IMPLICIT);
        }
        if (!nodep->direction().isAny()) {  // Not a port
            if (nodep->lifetime().isNone()) {
                if (m_lifetimeAllowed) {
                    nodep->lifetime(m_lifetime);
                } else {  // Module's always static per IEEE 1800-2023 6.21
                    nodep->lifetime(VLifetime::STATIC_IMPLICIT);
                }
            }
        } else if (m_ftaskp && !nodep->isFuncReturn()) {  // Return variables are created automatic
            // Variables in static tasks with timing control can be used after the task has ended
            // with use of join..fork_none, so they need to be static
            if (m_ftaskp->lifetime().isStatic() && m_hasTimingControl) {
                nodep->lifetime(VLifetime::STATIC_IMPLICIT);
            } else {
                nodep->lifetime(VLifetime::AUTOMATIC_IMPLICIT);
            }
        } else if (nodep->lifetime().isNone()) {
            // lifetime shouldn't be unknown, set static if none
            nodep->lifetime(VLifetime::STATIC_IMPLICIT);
        }

        if (nodep->isGParam() && !nodep->isAnsi()) {  // shadow some parameters into localparams
            if (m_beginDepth > 0
                || (m_beginDepth == 0
                    && (m_modp->hasParameterList() || VN_IS(m_modp, Class)
                        || VN_IS(m_modp, Package)))) {
                nodep->varType(VVarType::LPARAM);
            }
        }
        if (nodep->isGParam() && m_modp) m_modp->hasGParam(true);
        // An untyped parameter is of the type of its value (IEEE 1800-2023 6.20.2), which may
        // differ between specializations; recorded before V3Param gives it that type
        const AstBasicDType* const basicp = VN_CAST(nodep->childDTypep(), BasicDType);
        if (nodep->isGParam() && basicp && basicp->implicit()) nodep->untypedParam(true);

        if (nodep->isParam() && !nodep->valuep()
            && nodep->fileline()->language() < V3LangCode::L1800_2009) {
            nodep->v3warn(NEWERSTD,
                          "Parameter requires default value, or use IEEE 1800-2009 or later.");
        }

        // Mark parameters declared inside interfaces
        if (nodep->isParam() && m_inInterface) nodep->isIfaceParam(true);
        if (AstParseTypeDType* const ptypep = VN_CAST(nodep->subDTypep(), ParseTypeDType)) {
            // It's a parameter type. Use a different node type for this.
            AstNode* dtypep = nodep->valuep();
            if (dtypep) {
                dtypep->unlinkFrBack();
                // Transform right-associative Dot tree to left-associative
                // This handles typedef with arrayed interface on first component:
                //   typedef if0[0].x_if0.rq_t my_t;
                // Grammar produces: DOT(SELBIT, DOT(x_if0, rq_t))
                // We need:          DOT(DOT(SELBIT, x_if0), rq_t)
                if (AstNodeExpr* exprp = VN_CAST(dtypep, NodeExpr)) {
                    AstDot* dotp = VN_CAST(exprp, Dot);
                    while (dotp) {
                        AstDot* rhsDotp = VN_CAST(dotp->rhsp(), Dot);
                        if (!rhsDotp) break;
                        FileLine* const fl = dotp->fileline();
                        const bool colon = dotp->colon();
                        AstNodeExpr* const lhsp = VN_AS(dotp->lhsp()->unlinkFrBack(), NodeExpr);
                        AstNodeExpr* const rhsLhsp
                            = VN_AS(rhsDotp->lhsp()->unlinkFrBack(), NodeExpr);
                        AstNodeExpr* const rhsRhsp
                            = VN_AS(rhsDotp->rhsp()->unlinkFrBack(), NodeExpr);
                        FileLine* const rhsFl = rhsDotp->fileline();
                        const bool rhsColon = rhsDotp->colon();
                        AstDot* const newLhsp = new AstDot{fl, colon, lhsp, rhsLhsp};
                        exprp = new AstDot{rhsFl, rhsColon, newLhsp, rhsRhsp};
                        VL_DO_DANGLING(dotp->deleteTree(), dotp);
                        dotp = VN_CAST(exprp, Dot);
                    }
                    dtypep = exprp;
                }
            } else {
                dtypep = new AstVoidDType{nodep->fileline()};
            }

            AstNode* const newp = new AstParamTypeDType{
                nodep->fileline(), nodep->varType(),
                ptypep->fwdType(), nodep->name(),
                VFlagChildDType{}, new AstRequireDType{nodep->fileline(), dtypep}};
            nodep->replaceWith(newp);
            VL_DO_DANGLING(nodep->deleteTree(), nodep);
            return;
        }
        const AstNodeDType* const dtypep = nodep->childDTypep();
        m_moduleWithGenericIface |= dtypep && VN_IS(dtypep->elemDTypep(false), IfaceGenericDType);

        // Maybe this variable has a signal attribute
        V3Control::applyVarAttr(m_modp, m_ftaskp, nodep);

        // Function return and internal port proxy variables are not user visible
        if (v3Global.opt.anyPublicFlat() && nodep->varType().isVPIAccessible()
            && !nodep->isFuncReturn() && !nodep->isPortProxy()) {
            if (v3Global.opt.publicFlatRW()) {
                nodep->sigUserRWPublic(true);
            } else if (v3Global.opt.publicParams() && nodep->isParam()) {
                nodep->sigUserRWPublic(true);
            } else if (m_modp && v3Global.opt.publicDepth()) {
                if ((m_modp->depth() - 1) <= v3Global.opt.publicDepth()) {
                    nodep->sigUserRWPublic(true);
                } else if (VN_IS(m_modp, Package) && nodep->isParam()) {
                    nodep->sigUserRWPublic(true);
                }
            }
        }

        // We used modTrace before leveling, and we may now
        // want to turn it off now that we know the levelizations
        if (v3Global.opt.traceDepth() && m_modp
            && (m_modp->depth() - 1) > v3Global.opt.traceDepth()) {
            m_modp->modTrace(false);
            nodep->trace(false);
        }
        m_varp = nodep;

        iterateChildren(nodep);
        m_varp = nullptr;
        // temporaries under an always aren't expected to be blocking
        if (m_procedurep && VN_IS(m_procedurep, Always))
            nodep->fileline()->modifyWarnOff(V3ErrorCode::BLKSEQ, true);
        // Compute initial value
        if (nodep->valuep() || nodep->needsCReset()) {
            FileLine* const fl = nodep->valuep() ? nodep->valuep()->fileline() : nodep->fileline();
            auto createValuep = [&]() -> AstNodeExpr* {
                if (nodep->valuep()) {
                    return VN_AS(nodep->valuep()->unlinkFrBack(), NodeExpr);
                } else {
                    return new AstCReset{fl, nodep, false};
                }
            };
            // A variable can be in these positions related to having an initial value (or not):
            if (m_portDups.find(nodep) != m_portDups.end()) {
                // 0. Non-ANSI type declaration that is really a port, but we haven't resolved yet
                // Earlier moved any valuep() under the duplicate to the IO declaration
                UINFO(9, "VarInit case0 " << nodep);
            } else if (nodep->isParam() || nodep->isGenVar()
                       || (m_ftaskp && (nodep->isNonOutput() || nodep->isFuncReturn()))
                       || (m_rsProdp && nodep->isNonOutput()) || m_schemap) {
                // 1. Parameters, function inputs, randsequence production formal
                // ports (IEEE 1800-2023 18.17.7): default to use if not overridden.
                // Variables of a let, sequence or property keep it too.
                UINFO(9, "VarInit case1 " << nodep);
            } else if (!m_ftaskp && !VN_IS(m_modp, Class) && nodep->isNonOutput()
                       && !nodep->isInput()) {
                // 2. Module inout/ref/constref: const default to use
                UINFO(9, "VarInit case2 " << nodep);
                if (nodep->valuep()) {
                    nodep->v3warn(E_UNSUPPORTED,
                                  "Unsupported: Default value on module inout/ref/constref: "
                                      << nodep->prettyNameQ());
                    nodep->valuep()->unlinkFrBack()->deleteTree();
                }
            } else if (m_blockp || m_ftaskp) {
                // 3. Under blocks, it's an initial value to be under an assign
                UINFO(9, "VarInit case3 " << nodep);
                nodep->noCReset(true);
                FileLine* const newfl = new FileLine{fl};
                newfl->warnOff(V3ErrorCode::E_CONSTWRITTEN, true);
                AstAssign* const assp
                    = new AstAssign{newfl, new AstParseRef{newfl, nodep->name()}, createValuep()};
                if (nodep->lifetime().isAutomatic()) {
                    // May later make: new AstInitialAutomaticStmt{newfl, assp};
                    m_blockAddAutomaticStmtp = AstNode::addNext(m_blockAddAutomaticStmtp, assp);
                } else {
                    // May later make: new AstInitialStaticStmt{newfl, assp};
                    m_blockAddStaticStmtp = AstNode::addNext(m_blockAddStaticStmtp, assp);
                }
            } else if (m_valueModp) {
                // 4. Under modules/class, it's the time 0 initialziation value
                // Making an AstAssign (vs AstAssignW) to a wire is an error, suppress it
                UINFO(9, "VarInit case4 " << nodep);
                if (nodep->valuep()) {
                    nodep->noCReset(true);
                    FileLine* const newfl = new FileLine{fl};
                    newfl->warnOff(V3ErrorCode::PROCASSWIRE, true);
                    newfl->warnOff(V3ErrorCode::E_CONSTWRITTEN, true);
                    // Create a ParseRef to the wire. We cannot use the var as it may be deleted if
                    // it's a port (see t_var_set_link.v)
                    AstAssign* const assp = new AstAssign{
                        newfl, new AstParseRef{newfl, nodep->name()}, createValuep()};
                    AstNode* newInitp;
                    // Must make a unique InitialAutomatic/Static for each
                    // variable or otherwise V3Gate will assume ordering
                    // within, and not properly optimize.
                    if (nodep->lifetime().isAutomatic()) {
                        newInitp = new AstInitialAutomatic{newfl, assp};
                    } else {
                        newInitp = new AstInitialStatic{newfl, assp};
                    }
                    nodep->addNextHere(newInitp);
                }
            } else if (nodep->valuep()) {
                nodep->v3fatalSrc("Variable with initializer in unexpected position");
            }
        }
    }
    static bool isNegative(const AstConst* constp) {
        return constp->isSigned() && constp->num().bitIs1(constp->width() - 1);
    }
    void visit(AstRange* nodep) override {
        static constexpr uint64_t MAX_RANGE_ELEMENTS = 1 << 28;  // Same limit as V3Width
        // Literal bounds are checked here as V3Width sees only int-wrapped values; a literal
        // 32'hFFFF_FFFF reads there as -1, indistinguishable from a legitimate negative bound
        const AstConst* const leftp = VN_CAST(nodep->leftp(), Const);
        const AstConst* const rightp = VN_CAST(nodep->rightp(), Const);
        if (leftp && rightp && leftp->width() <= 64 && rightp->width() <= 64 && !isNegative(leftp)
            && !isNegative(rightp)) {
            const uint64_t left = leftp->toUQuad();
            const uint64_t right = rightp->toUQuad();
            const uint64_t span = std::max(left, right) - std::min(left, right);
            if (span >= MAX_RANGE_ELEMENTS) {
                nodep->v3error("Width of bit range is huge; vector of over 1 billion bits: 0x"
                               << std::hex << span + 1 << std::dec);
            }
        }
        iterateChildren(nodep);
    }
    void visit(AstConst* nodep) override {
        if (nodep->num().autoExtend() && nodep->fileline()->language() < V3LangCode::L1800_2005) {
            nodep->v3warn(NEWERSTD, "Unbased unsized literals require IEEE 1800-2005 or later.");
        }
    }

    void visit(AstAttrOf* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        if (nodep->attrType() == VAttrType::DT_PUBLIC) {
            AstTypedef* const typep = VN_AS(nodep->backp(), Typedef);
            UASSERT_OBJ(typep, nodep, "Attribute not attached to typedef");
            typep->attrPublic(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FORCEABLE) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->setForceable();
            v3Global.setHasForceableSignals();
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_PUBLIC) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->sigUserRWPublic(true);
            m_varp->sigModPublic(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_PUBLIC_FLAT) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->sigUserRWPublic(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_PUBLIC_FLAT_RD) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->sigUserRdPublic(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_PUBLIC_FLAT_RW) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->sigUserRWPublic(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_SFORMAT) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrSFormat(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_SPLIT_VAR) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            if (!VN_IS(m_modp, Module)) {
                m_varp->v3warn(
                    SPLITVAR,
                    m_varp->prettyNameQ()
                        << " has split_var metacomment, "
                           "but will not be split because it is not declared in a module.");
            } else {
                m_varp->attrSplitVar(true);
            }
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FSM_ARC_INCLUDE_COND) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrFsmArcInclCond(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FSM_ARC_INCLUDE_COND_AUTO) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrFsmArcInclCond(true);
            m_varp->attrFsmStateExpand(VFsmExpandType::AUTO);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FSM_ARC_INCLUDE_COND_AUTO_EXPAND) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrFsmArcInclCond(true);
            m_varp->attrFsmStateExpand(VFsmExpandType::AUTO_EXPAND);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FSM_ARC_INCLUDE_COND_FULL) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrFsmArcInclCond(true);
            m_varp->attrFsmStateExpand(VFsmExpandType::FULL);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FSM_STATE) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrFsmState(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FSM_STATE_AUTO) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrFsmState(true);
            m_varp->attrFsmStateExpand(VFsmExpandType::AUTO);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FSM_STATE_AUTO_EXPAND) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrFsmState(true);
            m_varp->attrFsmStateExpand(VFsmExpandType::AUTO_EXPAND);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_FSM_STATE_FULL) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrFsmState(true);
            m_varp->attrFsmStateExpand(VFsmExpandType::FULL);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_SC_BIGUINT) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrScBigUint(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (nodep->attrType() == VAttrType::VAR_SC_BV) {
            UASSERT_OBJ(m_varp, nodep, "Attribute not attached to variable");
            m_varp->attrScBv(true);
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        }
    }

    void visit(AstDefImplicitDType* nodep) override {
        cleanFileline(nodep);
        UINFO(8, "   DEFIMPLICIT " << nodep);
        // Must remember what names we've already created, and combine duplicates
        // so that for "var enum {...} a,b" a & b will share a common typedef.
        // Change to unique name space per module so that an addition of
        // a new type won't change every verilated module.
        AstTypedef* defp = nullptr;
        const ImplTypedefMap::iterator it = m_implTypedef.find(nodep->name());
        if (it != m_implTypedef.end()) {
            defp = it->second;
            UINFO(9, "Reused impltypedef " << nodep << "  -->  " << defp);
        } else {
            UASSERT_OBJ(m_implAbovep, nodep,
                        "Implicit enum/struct type created under unexpected node type");
            AstNodeDType* const dtypep = nodep->childDTypep();
            dtypep->unlinkFrBack();
            if (VN_IS(m_implAbovep, Typedef) || VN_IS(m_implAbovep, ParamTypeDType)) {
                // A typedef doesn't need us to make yet another level of typedefing
                // For typedefs just remove the AstRefDType level of abstraction
                nodep->replaceWith(dtypep);
                VL_DO_DANGLING(nodep->deleteTree(), nodep);
                return;
            } else {
                defp = new AstTypedef{nodep->fileline(), nodep->name(), nullptr, VFlagChildDType{},
                                      dtypep};
                m_implTypedef.emplace(defp->name(), defp);
                // Rename so that name doesn't change if a type is added/removed elsewhere
                // But the m_implTypedef is stil by old name so we can find it for next new lookups
                defp->name("__typeimpmod" + cvtToStr(m_implTypedef.size()));
                UINFO(9, "New impltypedef " << defp);
                if (AstNodeBlock* const blockp = VN_CAST(m_implAbovep, NodeBlock)) {
                    blockp->addDeclsp(defp);
                } else if (AstGenBlock* const genp = VN_CAST(m_implAbovep, GenBlock)) {
                    genp->addItemsp(defp);
                } else if (AstGenFor* const forp = VN_CAST(m_implAbovep, GenFor)) {
                    forp->addItemsp(defp);
                } else if (AstNodeModule* const modp = VN_CAST(m_implAbovep, NodeModule)) {
                    modp->addStmtsp(defp);
                } else if (AstNodeFTask* const ftaskp = VN_CAST(m_implAbovep, NodeFTask)) {
                    ftaskp->addDeclsp(defp);
                } else if (VN_AS(m_implAbovep, Var)->isFuncReturn()) {
                    // The type a function returns is needed outside of the function
                    m_ftaskp->addNextHere(defp);
                } else {
                    // Right after the variable that needed it
                    m_implAbovep->addNextHere(defp);
                }
                iterate(defp);  // As may be in a list that was already iterated
            }
        }
        nodep->replaceWith(new AstRefDType{nodep->fileline(), defp->name()});
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }

    void visit(AstDelay* nodep) override {
        cleanFileline(nodep);
        UASSERT_OBJ(m_modp, nodep, "Delay not under module");
        nodep->timeunit(m_modp->timeunit());
        nodep->timeprecision(m_modp->timeprecision());
        iterateChildren(nodep);
    }

    void visit(AstForeach* nodep) override {
        // FOREACH(array, loopvars, body)
        UINFO(9, "FOREACH " << nodep);
        cleanFileline(nodep);
        // Separate iteration vars from base from variable
        // Input:
        //      v--- arrayp
        //   1. DOT(DOT(first, second), ASTSELLOOPVARS(third, var0..var1))
        // Separated:
        //   bracketp = ASTSELLOOPVARS(...)
        //   arrayp = DOT(DOT(first, second), third)
        //   firstVarp = var0..var1
        // Other examples
        //   2. ASTSELBIT(first, var0))
        //   3. ASTSELLOOPVARS(first, var0..var1))
        //   4. DOT(DOT(first, second), ASTSELBIT(third, var0))
        AstForeachHeader* const headerp = nodep->headerp();
        if (!headerp->elementsp()) {
            nodep->v3error("Foreach missing bracketed loop variable is no-operation"
                           " (IEEE 1800-2023 12.7.3)");
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
            return;
        }
        iterateChildren(nodep);
    }
    void visit(AstRepeat* nodep) override {
        cleanFileline(nodep);
        checkIndent(nodep, nodep->stmtsp());
        iterateChildren(nodep);
    }
    void visit(AstLoop* nodep) override {
        cleanFileline(nodep);
        if (VN_IS(nodep->stmtsp(), LoopTest)) {
            checkIndent(nodep, nodep->stmtsp()->nextp());
        } else {
            checkIndent(nodep, nodep->stmtsp());
        }
        iterateChildren(nodep);
    }
    void visit(AstWait* nodep) override {
        cleanFileline(nodep);
        {
            VL_RESTORER(m_inWaitCond);
            m_inWaitCond = true;
            iterate(nodep->condp());
        }
        iterateAndNextNull(nodep->stmtsp());
        if (nodep->condp()->isZero()) {
            // Special case "wait(0)" we won't throw WAITCONST as user wrote
            // it that way with presumed intent - UVM does this.
            FileLine* const newfl = nodep->fileline();
            newfl->warnOff(V3ErrorCode::WAITCONST, true);
            nodep->fileline(newfl);
        }
    }
    void visit(AstNodeAssign* nodep) override {
        cleanFileline(nodep);
        if (!m_inWaitCond) {
            iterateChildren(nodep);
            return;
        }
        nodep->v3error("Assignment operator not allowed in a wait statement condition "
                       "(IEEE 1800-2023 11.3.6)\n"
                       << nodep->warnMore()
                       << "... Suggest move the assignment out of the wait condition");
        AstConst* const newp = new AstConst{nodep->fileline(), AstConst::BitFalse{}};
        nodep->replaceWith(new AstStmtExpr{nodep->fileline(), newp});
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstNodeUniop* nodep) override {
        cleanFileline(nodep);
        if (!m_inWaitCond
            || !(VN_IS(nodep, PostInc) || VN_IS(nodep, PostDec) || VN_IS(nodep, PreInc)
                 || VN_IS(nodep, PreDec))) {
            iterateChildren(nodep);
            return;
        }
        nodep->v3error(
            "Pre/post increment/decrement operator not allowed in a wait statement condition "
            "(IEEE 1800-2023 11.3.6)\n"
            << nodep->warnMore()
            << "... Suggest move the increment or decrement out of the wait condition");
        nodep->replaceWith(new AstConst{nodep->fileline(), AstConst::BitFalse{}});
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstNodeModule* nodep) override {
        ++m_statModules;
        if (VN_IS(nodep, Class) && VN_CAST(nodep, Class)->isInterfaceClass()
            && VN_IS(m_modp, Class) && VN_CAST(m_modp, Class)->isInterfaceClass()) {
            nodep->v3error("Interface class shall not be nested within another interface class."
                           " (IEEE 1800-2023 8.26)");
        }

        VL_RESTORER(m_implAbovep);
        m_implAbovep = nodep;
        VL_RESTORER(m_modp);
        VL_RESTORER(m_inInterface);
        VL_RESTORER(m_anonUdpId);
        VL_RESTORER(m_genblkAbove);
        VL_RESTORER(m_genblkNum);
        VL_RESTORER(m_beginDepth);
        VL_RESTORER(m_lifetime);
        VL_RESTORER(m_lifetimeAllowed);
        VL_RESTORER(m_moduleWithGenericIface);
        VL_RESTORER(m_randSequenceNum);
        VL_RESTORER(m_valueModp);
        VL_RESTORER_CLEAR(m_implTypedef);

        // Module: Create sim table for entire module and iterate
        cleanFileline(nodep);
        // Classes inherit from upper package
        if (m_modp && nodep->timeunit().isNone()) {
            nodep->timeunit(m_modp->timeunit());
            nodep->timeprecision(m_modp->timeprecision());
        }
        m_modp = nodep;
        if (VN_IS(nodep, Iface)) m_inInterface = true;  // Start or stay within interface
        m_anonUdpId = 0;
        m_genblkAbove = 0;
        m_genblkNum = 0;
        m_beginDepth = 0;
        m_valueModp = nodep;
        m_lifetime = nodep->lifetime().makeImplicit();
        m_lifetimeAllowed = VN_IS(nodep, Class);
        m_moduleWithGenericIface = false;
        m_randSequenceNum = 0;

        if (m_lifetime.isNone()) {
            m_lifetime
                = VN_IS(nodep, Class) ? VLifetime::AUTOMATIC_IMPLICIT : VLifetime::STATIC_IMPLICIT;
        }
        if (nodep->name() == "TOP") {
            // May mess up scope resolution and cause infinite loop
            nodep->v3warn(E_UNSUPPORTED, "Module cannot be named 'TOP' as conflicts with "
                                         "Verilator top-level internals");
        }

        VL_RESTORER_COPY(m_portDups);
        collectPorts(nodep->stmtsp());
        lowerComplexPorts(nodep);

        iterateChildren(nodep);
        if (AstModule* const modp = VN_CAST(nodep, Module)) {
            modp->hasGenericIface(m_moduleWithGenericIface);
        }
    }
    void visitIterateNoValueMod(AstNode* nodep) {
        // Iterate a node which any Var within shouldn't create an InitialAutomatic procedure
        cleanFileline(nodep);
        VL_RESTORER(m_valueModp);
        m_valueModp = nullptr;
        iterateChildren(nodep);
    }
    void visit(AstNodeProcedure* nodep) override {
        VL_RESTORER(m_lifetimeAllowed);
        m_lifetimeAllowed = true;
        VL_RESTORER(m_procedurep);
        m_procedurep = nodep;
        visitIterateNoValueMod(nodep);
    }
    void visit(AstInitial* nodep) override {
        const AstModule* const modp = VN_CAST(m_modp, Module);
        nodep->inReactive(modp && modp->isProgram());
        visit(static_cast<AstNodeProcedure*>(nodep));
    }
    void visit(AstCover* nodep) override { visitIterateNoValueMod(nodep); }
    void visit(AstRestrict* nodep) override { visitIterateNoValueMod(nodep); }
    void visit(AstPropSpec* nodep) override {
        cleanFileline(nodep);
        AstSClocked* const clockedp = VN_CAST(nodep->propp(), SClocked);
        if (clockedp && !nodep->sensesp()) {
            nodep->addSensesp(clockedp->sensesp()->unlinkFrBackWithNext());
            clockedp->replaceWith(clockedp->exprp()->unlinkFrBack());
            VL_DO_DANGLING(pushDeletep(clockedp), clockedp);
        }
        iterateChildren(nodep);
    }

    void visit(AstGenBlock* nodep) override {
        V3Control::applyCoverageBlock(m_modp, nodep);
        cleanFileline(nodep);
        VL_RESTORER(m_implAbovep);
        if (!nodep->genforp()) m_implAbovep = nodep;  // Else see visit(AstGenFor*)
        VL_RESTORER(m_beginDepth);
        ++m_beginDepth;
        const AstNode* const backp = nodep->backp();
        // IEEE says directly nested item is not a new block
        // The genblk name will get attached to the if true/false LOWER begin block(s)
        const bool nestedIf = nestedIfBegin(nodep);
        // It's not FOR(BEGIN(...)) but we earlier changed it to BEGIN(FOR(...))
        int assignGenBlkNum = -1;
        if (AstGenFor* const forp = nodep->genforp()) {
            ++m_genblkNum;
            if (nodep->name() == "") assignGenBlkNum = m_genblkNum;
            // Each generate block of the loop has an implicit localparam with the name and type
            // of the loop index (IEEE 1800-2023 27.4), V3UnrollGen gives it the index value
            const AstNode* const indexp = VN_AS(forp->initsp(), Assign)->lhsp();
            FileLine* const flp = new FileLine{indexp->fileline()};
            flp->warnOff(V3ErrorCode::NEWERSTD, true);  // No value until unrolled
            flp->warnOff(V3ErrorCode::UNUSEDPARAM, true);
            AstVar* const paramp
                = new AstVar{flp, VVarType::LPARAM, indexp->name(), VFlagChildDType{},
                             new AstBasicDType{flp, VBasicDTypeKwd::INTEGER}};
            paramp->declTyped(true);
            forp->prependItemsp(paramp);
        } else if (nodep->name() == "" && (VN_IS(backp, GenCaseItem) || VN_IS(backp, GenIf))
                   && !nestedIf) {
            assignGenBlkNum = m_genblkAbove;
            // A generate block even without begin-end, so a hierarchy level (IEEE 1800-2023 27.5)
            nodep->implied(false);
        }
        if (assignGenBlkNum != -1) {
            nodep->name("genblk" + cvtToStr(assignGenBlkNum));
            if (nodep->itemsp()) {
                nodep->v3warn(GENUNNAMED,
                              "Unnamed generate block "
                                  << nodep->prettyNameQ() << " (IEEE 1800-2023 27.6)\n"
                                  << nodep->warnMore()
                                  << "... Suggest assign a label with 'begin : gen_<label_name>'");
            }
        }

        if (nodep->name() != "") {
            VL_RESTORER(m_genblkAbove);
            VL_RESTORER(m_genblkNum);
            m_genblkAbove = 0;
            m_genblkNum = 0;
            iterateChildren(nodep);
        } else {
            iterateChildren(nodep);
        }
    }
    void visit(AstGenFor* nodep) override {
        cleanFileline(nodep);
        // The loop control is evaluated outside of the generate blocks the loop creates
        iterateAndNextNull(nodep->initsp());
        iterateAndNextNull(nodep->condp());
        iterateAndNextNull(nodep->incsp());
        // Types in the body may depend on the loop index, so are needed in each iteration
        VL_RESTORER(m_implAbovep);
        m_implAbovep = nodep;
        iterateAndNextNull(nodep->itemsp());
    }
    void visit(AstGenCase* nodep) override {
        ++m_genblkNum;
        cleanFileline(nodep);
        VL_RESTORER(m_genblkAbove);
        VL_RESTORER(m_genblkNum);
        m_genblkAbove = m_genblkNum;
        m_genblkNum = 0;
        iterateChildren(nodep);
    }
    void visit(AstGenIf* nodep) override {
        cleanFileline(nodep);
        checkIndent(nodep, nodep->elsesp() ? nodep->elsesp() : nodep->thensp());
        const bool nestedIf = (VN_IS(nodep->backp(), GenBlock)
                               && nestedIfBegin(VN_CAST(nodep->backp(), GenBlock)));
        if (nestedIf) {
            iterateChildren(nodep);
        } else {
            ++m_genblkNum;
            VL_RESTORER(m_genblkAbove);
            VL_RESTORER(m_genblkNum);
            m_genblkAbove = m_genblkNum;
            m_genblkNum = 0;
            iterateChildren(nodep);
        }
    }
    void visit(AstCell* nodep) override {
        if (nodep->origName().empty()) {
            if (!VN_IS(nodep->modp(), Primitive)) {  // Module/Program/Iface
                nodep->modNameFileline()->v3error("Instance of " << nodep->modp()->verilogKwd()
                                                                 << " must be named");
            }
            // UDPs can have empty instance names. Assigning unique names for them to prevent any
            // conflicts
            const string newName = "$unnamedudp" + cvtToStr(++m_anonUdpId);
            nodep->name(newName);
            nodep->origName(newName);
        }
        iterateChildren(nodep);
    }
    void visit(AstRSProd* nodep) override {
        VL_RESTORER(m_rsProdp);
        m_rsProdp = nodep;
        iterateChildren(nodep);
    }
    void visit(AstNodeBlock* nodep) override {
        VL_RESTORER(m_implAbovep);
        m_implAbovep = nodep;
        VL_RESTORER(m_blockAddAutomaticStmtp);
        m_blockAddAutomaticStmtp = nullptr;
        VL_RESTORER(m_blockAddStaticStmtp);
        m_blockAddStaticStmtp = nullptr;
        {
            VL_RESTORER(m_blockp);
            m_blockp = nodep;
            iterateAndNextNull(nodep->declsp());
        }

        if (AstBegin* const beginp = VN_CAST(nodep, Begin)) {
            V3Control::applyCoverageBlock(m_modp, beginp);
        }
        cleanFileline(nodep);
        iterateAndNextNull(nodep->stmtsp());
        if (AstFork* const forkp = VN_CAST(nodep, Fork)) iterateAndNextNull(forkp->forksp());
        // Add statements created by AstVar vistor; can't do as-go because iteration
        // would then get confused, additionally we did already iterate the contents
        nodep->prependStmtsp(getBlockAdds());
    }
    void visit(AstCase* nodep) override {
        V3Control::applyCase(nodep);
        // Check for unsupported case matches (for tagged union)
        if (nodep->caseMatches()) {
            nodep->v3warn(E_UNSUPPORTED, "Unsupported: case matches (for tagged union)");
        }
        cleanFileline(nodep);
        iterateChildren(nodep);
    }
    void visit(AstCaseItem* nodep) override {
        // Move default caseItems to the bottom of the list
        // That saves us from having to search each case list twice, for non-defaults and defaults
        iterateChildren(nodep);
        if (!nodep->user2() && nodep->isDefault() && nodep->nextp()) {
            nodep->user2(true);
            AstNode* const nextp = nodep->nextp();
            nodep->unlinkFrBack();
            nextp->addNext(nodep);
        }
    }
    void visit(AstDot* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        if (VN_IS(nodep->lhsp(), ParseRef) && nodep->lhsp()->name() == "super"
            && VN_IS(nodep->rhsp(), New)) {
            if (!m_ftaskp || m_ftaskp->name() != "new") {
                nodep->rhsp()->v3error(
                    "'super.new' only allowed in a class constructor (IEEE 1800-2023 8.15)");
                return;
            }
            // Look for other statements until hit function start
            AstNode* scanp = nodep;
            // Skip over the New's statement
            for (; scanp && !VN_IS(scanp, StmtExpr); scanp = scanp->backp()) {}
            if (VN_IS(scanp, StmtExpr)) {  // Ignore warning if something not understood
                scanp = scanp->backp();
                for (; scanp; scanp = scanp->backp()) {
                    if (VN_IS(scanp, NodeStmt) || VN_IS(scanp, NodeModule)
                        || VN_IS(scanp, NodeFTask))
                        break;
                }
                if (!VN_IS(scanp, NodeFTask)) {
                    nodep->rhsp()->v3error(
                        "'super.new' not first statement in new function (IEEE 1800-2023 8.15)\n"
                        << nodep->rhsp()->warnContextPrimary() << scanp->warnOther()
                        << "... Location of earlier statement\n"
                        << scanp->warnContextSecondary());
                }
            }
        }
    }
    void visit(AstIf* nodep) override {
        cleanFileline(nodep);
        checkIndent(nodep, nodep->elsesp() ? nodep->elsesp() : nodep->thensp());
        iterateChildren(nodep);
    }
    void visit(AstPrintTimeScale* nodep) override {
        // Inlining may change hierarchy, so just save timescale where needed
        cleanFileline(nodep);
        iterateChildren(nodep);
        nodep->name(m_modp->name());
        nodep->timeunit(m_modp->timeunit());
    }
    void visit(AstRandSequence* nodep) override {
        cleanFileline(nodep);
        nodep->name("__Vrs" + std::to_string(m_randSequenceNum++));
        iterateChildren(nodep);
    }
    void visit(AstSFormatF* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        nodep->timeunit(m_modp->timeunit());
    }
    void visit(AstSScanF* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        nodep->timeunit(m_modp->timeunit());
    }
    void visit(AstTime* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        nodep->timeunit(m_modp->timeunit());
    }
    void visit(AstTimeD* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        nodep->timeunit(m_modp->timeunit());
    }
    void visit(AstTimeImport* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        nodep->timeunit(m_modp->timeunit());
    }
    void visit(AstTimeUnit* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        nodep->timeunit(m_modp->timeunit());
    }
    void visit(AstEventControl* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        AstAlways* const alwaysp = VN_CAST(nodep->backp(), Always);
        if (alwaysp
            && (alwaysp->keyword() == VAlwaysKwd::ALWAYS_COMB
                || alwaysp->keyword() == VAlwaysKwd::ALWAYS_LATCH)) {
            const bool isLatch = alwaysp->keyword() == VAlwaysKwd::ALWAYS_LATCH;
            alwaysp->v3error("Event control statements not legal under "
                             << alwaysp->keyword().ascii() << " (IEEE 1800-2023 "
                             << (isLatch ? "9.2.2.3" : "9.2.2.2.2") << ")\n"
                             << alwaysp->warnMore() << "... Suggest use a normal 'always'");
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        } else if (alwaysp && !alwaysp->sentreep()) {
            // If the event control is at the top, move the sentree to the always
            if (AstSenTree* const sentreep = nodep->sentreep()) {
                sentreep->unlinkFrBackWithNext();
                alwaysp->sentreep(sentreep);
            }
            if (nodep->stmtsp()) alwaysp->addStmtsp(nodep->stmtsp()->unlinkFrBackWithNext());
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        }
    }
    void visit(AstClocking* nodep) override {
        cleanFileline(nodep);
        VL_RESTORER(m_defaultInSkewp);
        VL_RESTORER(m_defaultOutSkewp);
        // Find default input and output skews
        for (AstNode* const itemp : nodep->itemspList()) {
            if (AstClockingItem* citemp = VN_CAST(itemp, ClockingItem)) {
                if (citemp->exprp() || citemp->assignp()) continue;
                if (citemp->skewp()) {
                    if (citemp->direction() == VDirection::INPUT) {
                        // Disallow default redefinition; note some simulators allow this
                        if (m_defaultInSkewp) {
                            citemp->skewp()->v3error("Multiple default input skews not allowed");
                        }
                        m_defaultInSkewp = citemp->skewp();
                    } else if (citemp->direction() == VDirection::OUTPUT) {
                        // Disallow default redefinition; note some simulators allow this
                        if (m_defaultOutSkewp) {
                            citemp->skewp()->v3error("Multiple default output skews not allowed");
                        }
                        m_defaultOutSkewp = citemp->skewp();
                    } else {
                        citemp->v3fatalSrc("Incorrect direction");
                    }
                }
                VL_DO_DANGLING2(pushDeletep(citemp->unlinkFrBack()), citemp, itemp);
            }
        }
        iterateChildren(nodep);
    }
    void visit(AstClockingItem* nodep) override {
        cleanFileline(nodep);
        if (nodep->direction() == VDirection::OUTPUT) {
            if (!nodep->skewp()) {
                if (m_defaultOutSkewp) {
                    nodep->skewp(m_defaultOutSkewp->cloneTree(false));
                } else {
                    // Default is 0 (IEEE 1800-2023 14.3)
                    nodep->skewp(new AstConst{nodep->fileline(), 0});
                }
            }
        } else if (nodep->direction() == VDirection::INPUT) {
            if (!nodep->skewp()) {
                if (m_defaultInSkewp) {
                    nodep->skewp(m_defaultInSkewp->cloneTree(false));
                } else {
                    // Default is 1step (IEEE 1800-2023 14.3)
                    nodep->skewp(new AstConst{nodep->fileline(), AstConst::OneStep{}});
                }
            }
        }
        iterateChildren(nodep);
    }
    void visit(AstPackageImport* nodep) override {
        cleanFileline(nodep);
        if (m_modp && !m_ftaskp && VN_IS(m_modp, Class)) {
            nodep->v3error("Import statement directly within a class scope is illegal");
        }
        iterateChildren(nodep);
    }

    // Tagged union features - flag as unsupported early
    void visit(AstTaggedExpr* nodep) override {
        nodep->v3warn(E_UNSUPPORTED, "Unsupported: tagged union");
        cleanFileline(nodep);
        iterateChildren(nodep);
    }
    void visit(AstTaggedPattern* nodep) override {
        nodep->v3warn(E_UNSUPPORTED, "Unsupported: tagged pattern");
        cleanFileline(nodep);
        iterateChildren(nodep);
    }
    void visit(AstPatternVar* nodep) override {
        nodep->v3warn(E_UNSUPPORTED, "Unsupported: pattern variable");
        cleanFileline(nodep);
        iterateChildren(nodep);
    }
    void visit(AstPatternStar* nodep) override {
        nodep->v3warn(E_UNSUPPORTED, "Unsupported: pattern wildcard");
        cleanFileline(nodep);
        iterateChildren(nodep);
    }
    void visit(AstMatches* nodep) override {
        nodep->v3warn(E_UNSUPPORTED, "Unsupported: matches operator");
        cleanFileline(nodep);
        iterateChildren(nodep);
    }
    void visit(AstBasicDType* nodep) override {
        // Check for void type used in tagged unions
        if (nodep->keyword() == VBasicDTypeKwd::CVOID) {
            nodep->v3warn(E_UNSUPPORTED, "Unsupported: void (for tagged unions)");
        }
        warnPackedSize(nodep->rangep());
        cleanFileline(nodep);
        iterateChildren(nodep);
    }

    // Add to funcp, for each arg in argsp, a parameter plus a "this.<member> = <param>"
    // assignment before its statements.  The parameter is a clone of the covergroup member and
    // so shares its name; 'this.' on the LHS targets the member, otherwise the same-named local
    // parameter shadows it and the assignment self-assigns the parameter, leaving the member
    // unwritten.
    static void addArgMemberCopies(AstFunc* funcp, AstNode* argsp, bool readOnlyRefs) {
        AstNodeStmt* copiesp = nullptr;
        for (AstNode* const argp : VNList<AstNode>{argsp}) {
            AstVar* const origVarp = VN_AS(argp, Var);
            AstVar* const paramp = origVarp->cloneTree(false);
            FileLine* const fl = new FileLine{paramp->fileline()};
            fl->warnOff(V3ErrorCode::VARHIDDEN, true);
            paramp->fileline(fl);
            paramp->funcLocal(true);
            paramp->direction(origVarp->direction());
            if (readOnlyRefs && origVarp->isRef()) paramp->direction(VDirection::CONSTREF);
            funcp->addDeclsp(paramp);
            AstNodeExpr* const lhsp = new AstDot{
                origVarp->fileline(), false, new AstParseRef{origVarp->fileline(), "this"},
                new AstParseRef{origVarp->fileline(), origVarp->name()}};
            AstNodeExpr* const rhsp = new AstParseRef{paramp->fileline(), paramp->name()};
            copiesp = AstNode::addNext(copiesp, new AstAssign{origVarp->fileline(), lhsp, rhsp});
        }
        funcp->prependStmtsp(copiesp);
    }

    // Create boilerplate covergroup methods on the given AstClass.
    // argsp/sampleArgsp are the raw arg lists still owned by the caller; they are iterated
    // (cloned) but not deleted here.
    static void createCovergroupMethods(AstClass* nodep, AstFunc* newFuncp, AstNode* argsp,
                                        AstNode* sampleArgsp) {
        // Hidden static to take unspecified reference argument results
        AstVar* const defaultVarp
            = new AstVar{nodep->fileline(), VVarType::MEMBER, "__Vint", nodep->findIntDType()};
        defaultVarp->lifetime(VLifetime::STATIC_EXPLICIT);
        nodep->addMembersp(defaultVarp);

        // Handle constructor arguments - add function parameters and assignments
        if (argsp) {
            UASSERT_OBJ(newFuncp, nodep,
                        "Covergroup class must have a 'new' constructor function");
            // The arg assignments run before the coverage body
            addArgMemberCopies(newFuncp, argsp, true);
        }

        // IEEE: option / type_option members allow external access (cg_inst.option.X)
        // and require std:: types; std:: is kept because importIfInStd() is called
        // at parse time for every covergroup declaration.
        {
            AstVar* const varp
                = new AstVar{nodep->fileline(), VVarType::MEMBER, "option", VFlagChildDType{},
                             new AstRefDType{nodep->fileline(), "vl_covergroup_options_t",
                                             new AstClassOrPackageRef{nodep->fileline(), "std",
                                                                      nullptr, nullptr},
                                             nullptr}};
            nodep->addMembersp(varp);
        }
        {
            // IEEE 1800-2023 19.10: type_option is a static member, shared by all instances
            AstVar* const varp
                = new AstVar{nodep->fileline(), VVarType::MEMBER, "type_option", VFlagChildDType{},
                             new AstRefDType{nodep->fileline(), "vl_covergroup_type_options_t",
                                             new AstClassOrPackageRef{nodep->fileline(), "std",
                                                                      nullptr, nullptr},
                                             nullptr}};
            varp->lifetime(VLifetime::STATIC_EXPLICIT);
            nodep->addMembersp(varp);
        }

        // IEEE: function void sample([arguments])
        {
            AstFunc* const funcp = new AstFunc{nodep->fileline(), "sample"};
            addArgMemberCopies(funcp, sampleArgsp, false);
            funcp->classMethod(true);
            funcp->keepAlive(true);  // TODO create AstFuncRef and hold until findMethod("sample")
            nodep->addMembersp(funcp);
        }

        // IEEE: function void start(), void stop()
        for (const string& name : {"start"s, "stop"s}) {
            AstFunc* const funcp = new AstFunc{nodep->fileline(), name};
            funcp->classMethod(true);
            nodep->addMembersp(funcp);
        }

        // IEEE: static function real get_coverage(optional ref int, optional ref int)
        // IEEE: function real get_inst_coverage(optional ref int, optional ref int)
        for (const string& name : {"get_coverage"s, "get_inst_coverage"s}) {
            AstFunc* const funcp = new AstFunc{nodep->fileline(), name, nodep->findDoubleDType()};
            funcp->fileline()->warnOff(V3ErrorCode::NORETURN, true);
            funcp->isStatic(name == "get_coverage");
            funcp->classMethod(true);
            nodep->addMembersp(funcp);
            for (const string& varname : {"covered_bins"s, "total_bins"s}) {
                AstVar* const varp = new AstVar{nodep->fileline(), VVarType::MEMBER, varname,
                                                nodep->findStringDType()};
                varp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
                varp->funcLocal(true);
                varp->direction(VDirection::INPUT);
                varp->valuep(new AstVarRef{nodep->fileline(), defaultVarp, VAccess::READ});
                funcp->addDeclsp(varp);
            }
        }

        // IEEE: function void set_inst_name(string)
        {
            AstFunc* const funcp = new AstFunc{nodep->fileline(), "set_inst_name"};
            funcp->classMethod(true);
            nodep->addMembersp(funcp);
            AstVar* const varp = new AstVar{nodep->fileline(), VVarType::MEMBER, "name",
                                            nodep->findStringDType()};
            varp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
            varp->funcLocal(true);
            varp->direction(VDirection::INPUT);
            funcp->addDeclsp(varp);
        }
    }

    bool dropDeprecatedCoverageOption(AstCgOptionAssign* const nodep) {
        if (!(nodep->optType() == VCoverOptionType::CROSS_AUTO_BIN_MAX)) return false;
        cleanFileline(nodep);
        nodep->v3warn(NONSTD, "Coverage option 'option."
                                  << nodep->optType().ascii()
                                  << "' is deprecated and ignored; it was removed from the "
                                     "IEEE LRM because it was poorly defined.");
        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
        return true;
    }

    void visit(AstCgOptionAssign* nodep) override {
        if (dropDeprecatedCoverageOption(nodep)) return;
        cleanFileline(nodep);
        iterateChildren(nodep);
    }

    void visit(AstCovergroup* nodep) override {
        // AstCovergroup can only appear inside a module/class/package; never at root level.
        UASSERT_OBJ(m_modp, nodep, "AstCovergroup not under module");
        // If we're already inside a covergroup class, this is the sentinel AstCovergroup
        // node carrying the clocking event for V3Covergroup - don't re-transform it.
        if (VN_IS(m_modp, Class) && VN_AS(m_modp, Class)->isCovergroup()) return;

        // Transform raw parse-time AstCovergroup into a fully-formed AstClass
        cleanFileline(nodep);
        // Embedded, so of an anonymous type, the instance variable having the covergroup's name
        if (VN_IS(m_modp, Class)) nodep->name(AstClass::embeddedCovergroupTypeName(nodep->name()));

        const string libname = m_modp->libname();
        AstClass* const cgClassp = new AstClass{nodep->fileline(), nodep->name(), libname};
        cgClassp->fileline()->warnOff(V3ErrorCode::UNUSEDSIGNAL, true);
        cgClassp->fileline()->warnOff(V3ErrorCode::UNDRIVEN, true);
        cgClassp->isCovergroup(true);
        cgClassp->covergroupEnclosingClassp(VN_CAST(m_modp, Class));
        v3Global.useCovergroup(true);

        // Clocking event: unlink before deleteTree, attach as AstCovergroup child on class
        if (AstSenTree* const eventp = nodep->eventp()) {
            eventp->unlinkFrBack();
            AstCovergroup* const cgNodep = new AstCovergroup{
                nodep->fileline(), nodep->name(), nullptr, nullptr, nullptr, eventp};
            cgClassp->addMembersp(cgNodep);
        }

        // Convert constructor args to member variables
        for (AstNode* const argp : nodep->argspList()) {
            AstVar* const origVarp = VN_AS(argp, Var);
            if (origVarp->direction() == VDirection::OUTPUT
                || origVarp->direction() == VDirection::INOUT) {
                origVarp->v3error("Covergroup formal arguments cannot be output or inout"
                                  " (IEEE 1800-2023 19.3)");
                origVarp->direction(VDirection::INPUT);
            }
            if ((origVarp->isRef() || origVarp->isConstRef()) && origVarp->valuep()) {
                origVarp->v3warn(E_UNSUPPORTED,
                                 "Unsupported: default value on ref or const ref covergroup "
                                 "formal argument");
            }
            AstVar* const memberp = origVarp->cloneTree(false);
            memberp->varType(VVarType::MEMBER);
            memberp->funcLocal(false);
            memberp->direction(VDirection::NONE);
            if (origVarp->isRef() || origVarp->isConstRef()) memberp->noReset(true);
            cgClassp->addMembersp(memberp);
        }

        // Convert sample args to member variables
        for (AstNode* const argp : nodep->sampleArgspList()) {
            AstVar* const origVarp = VN_AS(argp, Var);
            if (!origVarp->isInput()) {
                origVarp->v3error("Covergroup sample formal argument must have input direction "
                                  "(IEEE 1800-2023 19.8.1).");
                origVarp->direction(VDirection::INPUT);
            }
            AstVar* const memberp = origVarp->cloneTree(false);
            memberp->varType(VVarType::MEMBER);
            memberp->funcLocal(false);
            memberp->direction(VDirection::NONE);
            cgClassp->addMembersp(memberp);
        }

        // Create the constructor
        AstFunc* const newFuncp = new AstFunc{nodep->fileline(), "new"};
        newFuncp->fileline()->warnOff(V3ErrorCode::NORETURN, true);
        newFuncp->classMethod(true);
        newFuncp->isConstructor(true);
        newFuncp->dtypep(cgClassp->dtypep());
        cgClassp->addMembersp(newFuncp);

        // Add all boilerplate covergroup methods (reads argsp/sampleArgsp from nodep)
        createCovergroupMethods(cgClassp, newFuncp, nodep->argsp(), nodep->sampleArgsp());

        // Detach membersp (coverage body) and use as declarations of the constructor, after its
        // arguments
        if (AstNode* const bodyp = nodep->membersp()) {
            bodyp->unlinkFrBackWithNext();
            newFuncp->addDeclsp(bodyp);
        }

        // Replace AstCovergroup with AstClass and process the new class normally.
        // Reset the unnamed-coverpoint counter so synthesized names are stable and
        // independent of unrelated covergroups elsewhere in the file.
        VL_RESTORER(m_coverpointNum);
        VL_RESTORER_CLEAR(m_coverpoints);
        m_coverpointNum = 0;
        for (const AstNode* const declp : newFuncp->declspList()) {
            if (const AstCoverpoint* const pointp = VN_CAST(declp, Coverpoint)) {
                m_coverpoints.emplace(coverpointName(pointp), pointp);
            }
        }
        nodep->replaceWith(cgClassp);
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
        iterate(cgClassp);
    }

    // The name of a coverpoint, before visit(AstCoverpoint) names an unlabeled one: its label,
    // else that of its single variable (IEEE 1800-2023 19.5), else empty
    static string coverpointName(const AstCoverpoint* nodep) {
        if (!nodep->name().empty()) return nodep->name();
        // A single-identifier coverpoint expression is the only form that parses to an
        // AstParseRef with a usable name here; a dotted/scoped/select/concatenation/call
        // expression is either a different node (so the cast yields null) or a name-less
        // AstParseRef (e.g. a member-select).
        const AstParseRef* const refp = VN_CAST(nodep->exprp(), ParseRef);
        return refp ? refp->name() : "";
    }

    AstVar* createCoverItemOption(AstNodeFuncCovItem* itemp, const string& typeName) {
        AstClass* const cgClassp = VN_AS(m_modp, Class);
        AstVar* const optionp = new AstVar{
            cgClassp->fileline(), VVarType::MEMBER, "__Vcg_" + itemp->name() + "__option",
            VFlagChildDType{},
            new AstRefDType{itemp->fileline(), typeName,
                            new AstClassOrPackageRef{itemp->fileline(), "std", nullptr, nullptr},
                            nullptr}};
        optionp->isInternal(true);
        cgClassp->addMembersp(optionp);
        itemp->optionVarp(optionp);
        return optionp;
    }

    // The coverpoint of the current covergroup a cross item names, or null
    const AstCoverpoint* findCoverpoint(const AstCoverpointRef* refp) const {
        if (refp->exprp()) return nullptr;  // A hierarchical reference, unsupported
        const auto it = m_coverpoints.find(refp->name());
        return it == m_coverpoints.end() ? nullptr : it->second;
    }

    void visit(AstCoverpoint* nodep) override {
        cleanFileline(nodep);
        // Give every coverpoint a guaranteed-unique, deterministic name so all downstream
        // consumers (generated bin-variable names, the cross coverpoint map, hierarchical
        // report names) see a consistent identifier.  Unlabeled coverpoints arrive from the
        // grammar with an empty name; left empty, two of them in one covergroup collide on
        // the generated "__Vcov__<bin>" variable name (e.g. duplicate "__Vcov__auto_0").
        if (nodep->name().empty()) {
            // Compound expression (member/part select, concatenation, ...): synthesize
            // a unique name.  Leading "__V" keeps it out of the user namespace.
            const string name = coverpointName(nodep);
            nodep->name(name.empty() ? "__Vcoverpoint" + cvtToStr(m_coverpointNum++) : name);
        }
        createCoverItemOption(nodep, "vl_coverpoint_options_t");
        // Re-sort the parse-time mixed bins list (AstCoverBin + AstCgOptionAssign)
        // into the typed binsp and optionsp slots.  The grammar attaches both node types
        // to binsp (op2) as a raw List[AstNode]; now that they are properly parented we
        // can iterate and split them without any temporary-parent tricks.
        for (AstNode* const itemp : nodep->binspList()) {
            if (AstCgOptionAssign* const optp = VN_CAST(itemp, CgOptionAssign)) {
                if (dropDeprecatedCoverageOption(optp)) continue;
                optp->unlinkFrBack();
                if (optp->optType() == VCoverOptionType::AT_LEAST
                    || optp->optType() == VCoverOptionType::AUTO_BIN_MAX
                    || optp->optType() == VCoverOptionType::WEIGHT) {
                    nodep->addOptionsp(new AstCoverOption{optp->fileline(), optp->typeOption(),
                                                          optp->optType(),
                                                          optp->valuep()->cloneTree(false)});
                } else {
                    optp->v3warn(COVERIGN,
                                 "Ignoring unsupported coverage option: " + optp->prettyNameQ());
                }
                VL_DO_DANGLING(optp->deleteTree(), optp);
            }
        }
        VL_RESTORER(m_coverpointp);
        m_coverpointp = nodep;
        iterateChildren(nodep);
    }

    void visit(AstCoverBin* nodep) override {
        cleanFileline(nodep);
        // Outside a coverpoint, as of a bare '{ bins ... }' item, there is nothing to bin
        if (!m_coverpointp) {
            if (VN_IS(nodep->rangesp(), CoverWith)) {
                // A 'with' filter's candidates are of its coverpoint's type
                nodep->rangesp()->v3warn(COVERIGN, "Unsupported: 'with' in cover bin outside a "
                                                   "coverpoint; bin "
                                                       << nodep->prettyNameQ() << " ignored");
            }
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
            return;
        }
        iterateChildren(nodep);
    }

    void visit(AstCoverWith* nodep) override {
        cleanFileline(nodep);
        UASSERT_OBJ(m_coverpointp, nodep, "Bin 'with' filter outside a coverpoint");
        if (const AstCoverpointRef* const refp = VN_CAST(nodep->subp(), CoverpointRef)) {
            if (refp->name() != m_coverpointp->name()) {
                refp->v3error("A bin 'with' filter may name only its own coverpoint "
                              << m_coverpointp->prettyNameQ() << ", not " << refp->prettyNameQ()
                              << " (IEEE 1800-2023 19.5.1.1)");
            }
        }
        // The candidate value, of the coverpoint's type, which a filter need not read.  The
        // standard names it, so it hides another 'item' in the filter without a warning.
        FileLine* const fl = nodep->fileline();
        FileLine* const flNoWarn = new FileLine{fl};
        flNoWarn->modifyWarnOff(V3ErrorCode::UNUSEDSIGNAL, true);
        flNoWarn->modifyWarnOff(V3ErrorCode::VARHIDDEN, true);
        AstVar* const varp = new AstVar{flNoWarn, VVarType::VAR, "item", VFlagChildDType{},
                                        new AstRefDType{fl, AstRefDType::FlagTypeOfExpr{},
                                                        m_coverpointp->exprp()->cloneTree(false)}};
        varp->funcLocal(true);
        varp->noReset(true);
        varp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
        nodep->itemp(varp);
        iterateChildren(nodep);
    }

    void visit(AstCoverBinsof* nodep) override {
        cleanFileline(nodep);
        AstCoverpointRef* const refp = nodep->pointp();
        const AstParseRef* pointp = VN_CAST(refp->exprp(), ParseRef);
        const AstParseRef* binp = nullptr;
        const AstDot* const dotp = VN_CAST(refp->exprp(), Dot);
        if (dotp) {
            pointp = VN_CAST(dotp->lhsp(), ParseRef);
            binp = VN_CAST(dotp->rhsp(), ParseRef);
        }
        if (!pointp || (dotp && !binp)) {
            nodep->v3warn(COVERIGN, "Unsupported: 'binsof' in coverage select expression");
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
            return;
        }
        // These names belong to the coverage namespace, not the sampled variables.
        if (binp) nodep->name(binp->name());
        refp->replaceWith(new AstCoverpointRef{pointp->fileline(), pointp->name()});
        VL_DO_DANGLING(pushDeletep(refp), refp);
        iterateChildren(nodep);
    }

    void visit(AstCoverCrossBin* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        if (!nodep->selectp()) {
            nodep->v3warn(COVERIGN, "Unsupported: explicit coverage cross bins");
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
        }
    }

    void visit(AstCoverCrossSelect* nodep) override {
        cleanFileline(nodep);
        iterateChildren(nodep);
        if (!nodep->lhsp()
            || !nodep->rhsp()) {  // Due to earlier Unsupported errors dropping only one operand
                                  // would silently change the selected set.
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
        }
    }

    void visit(AstCoverCross* nodep) override {
        cleanFileline(nodep);
        createCoverItemOption(nodep, "vl_cross_options_t");
        // Move options out of the mixed parse-time body, leaving only cross bins.
        for (AstNode* const itemp : nodep->binspList()) {
            if (VN_IS(itemp, CoverCrossBin)) continue;
            AstCgOptionAssign* const optp = VN_AS(itemp, CgOptionAssign);
            if (dropDeprecatedCoverageOption(optp)) continue;
            itemp->unlinkFrBack();
            const VCoverOptionType optType = optp->optType();
            if (!(optType == VCoverOptionType::AT_LEAST || optType == VCoverOptionType::WEIGHT)) {
                optp->v3warn(COVERIGN,
                             "Ignoring unsupported coverage cross option: " + optp->prettyNameQ());
            }
            // Always preserve the option node so V3Coverage can track its source line
            // for coverage annotation, even when the option itself is unsupported.
            nodep->addOptionsp(new AstCoverOption{optp->fileline(), optp->typeOption(), optType,
                                                  optp->valuep()->cloneTree(false)});
            VL_DO_DANGLING(optp->deleteTree(), optp);
        }
        VL_RESTORER(m_crossp);
        m_crossp = nodep;
        iterateChildren(nodep);
    }

    void visit(AstCoverCrossWith* nodep) override {
        cleanFileline(nodep);
        UASSERT_OBJ(m_crossp, nodep, "Cross bin 'with' filter outside a cross");
        if (nodep->selectp()) {
            // The candidate value of each cross item, of its coverpoint's type (IEEE 1800-2023
            // 19.6.1.3).  The standard names them, so they hide others in the filter without a
            // warning.  A cross of an item that is not a coverpoint is unsupported (V3Covergroup).
            FileLine* const fl = nodep->fileline();
            FileLine* const flNoWarn = new FileLine{fl};
            flNoWarn->modifyWarnOff(V3ErrorCode::UNUSEDSIGNAL, true);
            flNoWarn->modifyWarnOff(V3ErrorCode::VARHIDDEN, true);
            std::set<string> names;
            for (const AstNode* const itemp : m_crossp->itemspList()) {
                const AstCoverpointRef* const refp = VN_AS(itemp, CoverpointRef);
                const AstCoverpoint* const pointp = findCoverpoint(refp);
                if (!pointp || !names.insert(refp->name()).second) continue;
                AstVar* const varp
                    = new AstVar{flNoWarn, VVarType::VAR, refp->name(), VFlagChildDType{},
                                 new AstRefDType{fl, AstRefDType::FlagTypeOfExpr{},
                                                 pointp->exprp()->cloneTree(false)}};
                varp->funcLocal(true);
                varp->noReset(true);
                varp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
                nodep->addVarsp(varp);
            }
        }
        iterateChildren(nodep);
        // A filter of an unsupported selection, which was dropped, is dropped in turn
        if (!nodep->selectp()) VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
    }

    void visit(AstSystemCSection* nodep) override {
        if (nodep->user1SetOnce()) return;  // Process only once.
        cleanFileline(nodep);
        m_modp->addScSectionsp(nodep->unlinkFrBack());
    }

    void visit(AstNode* nodep) override {
        // Default: Just iterate
        cleanFileline(nodep);
        iterateChildren(nodep);
    }

public:
    // CONSTRUCTORS
    explicit LinkParseVisitor(AstNetlist* rootp) { iterate(rootp); }
    ~LinkParseVisitor() override {
        V3Stats::addStatSum(V3Stats::STAT_SOURCE_MODULES, m_statModules);
    }
};

//######################################################################
// Link class functions

void V3LinkParse::linkParse(AstNetlist* rootp) {
    UINFO(4, __FUNCTION__ << ": ");
    { LinkParseVisitor{rootp}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("linkparse", 0, dumpTreeEitherLevel() >= 6);
}
