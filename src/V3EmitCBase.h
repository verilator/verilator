// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Emit C++ for tree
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

#ifndef VERILATOR_V3EMITCBASE_H_
#define VERILATOR_V3EMITCBASE_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3File.h"
#include "V3VNUserAllocator.h"

#include <cmath>
#include <cstdarg>

//######################################################################
// Set user4p in all CFunc, Var, and coverage declarations to point to the
// containing AstNodeModule, and number the explicitly constructed members

class EmitCParentModule final {
public:
    struct MemberData final {
        size_t index = 0;  // Index of an explicitly constructed member
        size_t count = 0;  // Number of explicitly constructed members in a module
    };

private:
    // NODE STATE
    //   AstCFunc::user4p()          AstNodeModule* Parent module pointer
    //   AstVar::user4p()            AstNodeModule* Parent module pointer
    //   AstNodeCoverDecl::user4p()  AstNodeModule* Parent module pointer
    //   AstVar::user3u()            MemberData* with serial member index
    //   AstNodeModule::user3u()     MemberData* with serial member count
    const VNUser4InUse user4InUse;
    const VNUser3InUse user3InUse;
    VNUser3Allocator<AstNode, MemberData> m_members;  // Immutable after serial setup

public:
    EmitCParentModule();
    VL_UNCOPYABLE(EmitCParentModule);

    static const MemberData& data(const AstNode* nodep) VL_MT_STABLE {
        const MemberData* const datap = nodep->user3u().to<const MemberData*>();
        UASSERT_OBJ(datap, nodep, "Missing member grouping data.");
        return *datap;
    }

    static const AstNodeModule* get(const AstNode* nodep) VL_MT_STABLE {
        return VN_AS(nodep->user4p(), NodeModule);
    }
};

//######################################################################
// EmitC-related utility functions

class EmitCUtil final {
public:
    static string voidSelfAssign(const AstNodeModule* modp) {
        const string className = prefixNameProtect(modp);
        return className + "* const __restrict vlSelf VL_ATTR_UNUSED = static_cast<" + className
               + "*>(voidSelf);\n";
    }
    static string pchClassName() VL_MT_STABLE { return v3Global.opt.prefix() + "__pch"; }
    static string symClassName() VL_MT_STABLE {
        return v3Global.opt.prefix() + "_" + VIdProtect::protect("_Syms");
    }
    static string symClassNamePrecompiled(const string& libPrefix) VL_MT_STABLE {
        return libPrefix + "_" + VIdProtect::protect("_Syms");
    }
    static string symClassVar() { return symClassName() + "* __restrict vlSymsp"; }
    // Member of our syms pointing to the syms of the linked library with the given prefix
    static string libSymsVarName(const string& libPrefix) {
        return "__Vm_lib" + libPrefix + "Symsp";
    }
    static string symClassAssign() {
        return symClassName() + "* const __restrict vlSymsp VL_ATTR_UNUSED = vlSelf->vlSymsp;\n";
    }
    static string topClassName() VL_MT_SAFE {  // Return name of top wrapper module
        return v3Global.opt.prefix();
    }
    static string libSchedParams() {
        string out;
        if (v3Global.rootp()->delaySchedulerp()) out += ", VlDelayScheduler& dlySched";
        if (v3Global.rootp()->dynamicTriggerSchedulerp()) {
            out += ", VlDynamicTriggerScheduler& dynSched";
        }
        return out;
    }
    static string libSchedArgs() {
        string out;
        if (v3Global.rootp()->delaySchedulerp()) out += ", dlySched";
        if (v3Global.rootp()->dynamicTriggerSchedulerp()) out += ", dynSched";
        return out;
    }
    // Split a pretty path below the model into the name it is below, as an index into the
    // run-time names (0 for the model, e.g. in a package, else AstNetlist::l2Names() index plus
    // one), and the rest of the path
    static std::pair<size_t, std::string> splitTopPath(const std::string& path) {
        const std::vector<std::string>& tops = v3Global.rootp()->l2Names();
        for (size_t i = 0; i < tops.size(); ++i) {
            if (path == tops[i]) return {i + 1, ""};
            if (VString::startsWith(path, tops[i] + ".")) {
                return {i + 1, path.substr(tops[i].size() + 1)};
            }
        }
        return {0, path};
    }
    static std::string topNamesVar(bool protect) {
        return protect && v3Global.opt.protectIds() ? "__Vm_topNamesProt" : "__Vm_topNames";
    }
    static std::string topNameExpr(size_t index, bool protect) {
        return "vlSymsp->" + topNamesVar(protect) + "[" + std::to_string(index) + "].c_str()";
    }
    // Expression for the run-time name of the given path below the model
    static std::string instNameExpr(const std::string& path, bool protect) {
        const std::pair<size_t, std::string> top = splitTopPath(path);
        const std::string topName = topNameExpr(top.first, protect);
        if (top.second.empty()) return topName;
        return "Verilated::catName(" + topName + ", \""
               + V3OutFormatter::quoteNameControls(VIdProtect::protectWordsIf(top.second, protect))
               + "\")";
    }
    // Return name of the VlExecGraph describing an AstExecGraph
    static string execGraphName(const AstExecGraph* nodep) {
        return topClassName() + "__ExecGraph__" + nodep->nameProtect();
    }
    // Name of a constant pool variable
    static std::string constPoolName(const AstVar* varp) {
        UASSERT_OBJ(varp->constPoolEntry(), varp, "Not a constant pool variable");
        return topClassName() + "__ConstPool__" + varp->nameProtect();
    }
    // Names of the run time model descriptor tables, which are also the names of their files
    static std::string rtmdDataTypeTableName() { return topClassName() + "__RtmdDataTypeTable"; }
    static std::string rtmdGlobalTableName() { return topClassName() + "__RtmdGlobalTable"; }
    static std::string rtmdVarTypeTableName() { return topClassName() + "__RtmdVarTypeTable"; }
    static std::string rtmdHierTableName() { return topClassName() + "__RtmdHierTable"; }
    static std::string rtmdActSetTableName() { return topClassName() + "__RtmdActSetTable"; }
    // Return C++ class name for a module/class object
    static string prefixNameProtect(const AstNode* nodep) VL_MT_STABLE;
};

//######################################################################
// Nesting of member variables in structs of at most --comp-limit-members members,
// to avoid C++ compilers parsing large class bodies in quadratic time

class EmitCMemberGroups final {
    const size_t m_lim;  // Members per innermost struct, or 0 if not nesting
    size_t m_l3s = 1;  // Number of outermost structs, 1 if there is no struct at this level
    size_t m_l2s = 1;  // Number of middle structs in each outermost struct, likewise
    size_t m_l1s = 1;  // Number of innermost structs in each middle struct, likewise

public:
    explicit EmitCMemberGroups(const size_t nMembers);
    size_t lim() const { return m_lim; }
    size_t l3s() const { return m_l3s; }
    size_t l2s() const { return m_l2s; }
    size_t l1s() const { return m_l1s; }
    // Return access prefix of member 'idx' when the structs are named '__Vg<index>'
    std::string namedPath(size_t idx) const;
};

//######################################################################
// Base Visitor class -- holds output file pointer

class EmitCBaseVisitorConst VL_NOT_FINAL : public VNVisitorConst {
public:
    // TYPES
    // Rendered text statements, each with its cost, for splitting them into sub-functions
    class TextStmts final {
    public:
        struct Stmt final {
            std::string m_text;  // Statement text
            size_t m_cost;  // Cost of statement, for splitting
        };

    private:
        std::vector<Stmt> m_stmts;  // Statements

    public:
        // Add a statement
        void add(const std::string& stmt) {
            const size_t cost = stmt.empty() || VString::startsWith(stmt, "//")
                                    ? 0  // Blanks and comments are free
                                    : AstNode::INSTR_COUNT_CTOR_DTOR;
            m_stmts.push_back({stmt, cost});
        }
        size_t size() const { return m_stmts.size(); }
        const Stmt& operator[](size_t i) const { return m_stmts[i]; }
        std::vector<Stmt>::const_iterator begin() const { return m_stmts.begin(); }
        std::vector<Stmt>::const_iterator end() const { return m_stmts.end(); }
    };

private:
    // STATE
    V3OutCFile* m_ofp = nullptr;  // File handle to emit to
    AstCFile* m_cfilep = nullptr;  // Current AstCFile being emitted
    std::vector<AstCFile*> m_newCfileps;  // AstCFiles created
    size_t m_splitSize = 0;  // Complexity of this file
    const size_t m_splitLimit = v3Global.opt.outputSplit()
                                    ? static_cast<size_t>(v3Global.opt.outputSplit())
                                    : std::numeric_limits<size_t>::max();

    // METHODS

    // Create new AstCFile and open it for writing
    void openNewOutputFile(const std::string& baseName, bool slow, bool support, bool source,
                           const char* const descriptionp) {
        std::string fileName = v3Global.opt.makeDir() + "/" + baseName;
        if (source) {
            if (slow) fileName += "__Slow";
            fileName += ".cpp";
        } else {
            fileName += ".h";
        }
        AstCFile* const cfilep = new AstCFile{v3Global.rootp()->fileline(), fileName};
        cfilep->slow(slow);
        cfilep->source(source);
        cfilep->support(support);
        m_newCfileps.emplace_back(cfilep);
        openOutputFile(cfilep, descriptionp);
    }

    // Reduce 'stmts' to a single statement, via a balanced tree of loose sub-functions
    // 'void <prefix>__<n>(<params>)' of at most 'maxCost' each (see emitSplitCtorDtor).
    // Returns the declaration of the root sub-function, or empty if nothing was split.
    std::string emitSplitTextStmts(TextStmts& stmts, const std::string& prefix,
                                   const std::string& params, const std::string& args,
                                   size_t maxCost, bool support, const char* descriptionp,
                                   const std::function<void()>& emitHeader);

public:
    // Create new source AstCFile and open it for writing
    void openNewOutputSourceFile(const std::string& baseName, bool slow, bool support,
                                 const char* descriptionp) {
        V3Stats::addStatSum(V3Stats::STAT_CPP_FILES, 1);
        openNewOutputFile(baseName, slow, support, true, descriptionp);
    }

    // Create new header AstCFile and open it for writing
    void openNewOutputHeaderFile(const std::string& baseName, const char* descriptionp) {
        openNewOutputFile(baseName, false, false, false, descriptionp);
    }

    // Open exisitng AstCFile for writing
    void openOutputFile(AstCFile* cfilep, const char* descriptionp) {
        UASSERT(!m_ofp, "Output file is already open");
        m_cfilep = cfilep;
        m_splitSize = 0;
        if (v3Global.opt.lintOnly()) {
            // Unfortunately we have some lint checks in EmitCImp, so we can't
            // just skip processing. TODO: Move them to an earlier stage.
            m_ofp = new V3OutCFile{VL_DEV_NULL};
            return;
        }
        m_ofp = new V3OutCFile{cfilep->name()};
        putsHeader();
        // Emit description
        m_ofp->putsNoTracking("// DESCR" /* keep this comment */ "IPTION: Verilator output: ");
        m_ofp->putsNoTracking(descriptionp);
        m_ofp->putsNoTracking("\n");
    }

    // Close current output file. Sets ofp() and outFileNodep() to nullptr.
    void closeOutputFile() {
        UASSERT(m_ofp, "No currently open output file");
        VL_DO_CLEAR(delete m_ofp, m_ofp = nullptr);
        m_cfilep->complexityScore(m_splitSize);
        m_cfilep = nullptr;
    }

    std::vector<AstCFile*> getAndClearCfileps() {
        UASSERT(!m_ofp, "Output file is open");
        return std::move(m_newCfileps);
    }

    void splitSizeInc(size_t count) { m_splitSize += count; }
    void splitSizeInc(const AstNode* nodep) {
        splitSizeInc(static_cast<size_t>(nodep->nodeCount()));
    }
    bool splitNeeded() const { return m_splitSize >= m_splitLimit; }

    // If the given constructor/destructor statements, plus 'baseCost', exceed the
    // --output-split-cfuncs limit, split them into loose sub-functions
    // 'void <prefix>__ctor__<n>(<params>)' and 'void <prefix>__dtor__<n>(<params>)', called
    // with '<args>'. Each is emitted into its own file, starting with 'emitHeader'. The
    // statements are then each replaced with a single call to the root sub-function. Returns
    // the declarations of the root ctor/dtor sub-functions, or empty strings if not split.
    std::pair<std::string, std::string>
    emitSplitCtorDtor(TextStmts& ctorStmts, TextStmts& dtorStmts, size_t baseCost,
                      const std::string& prefix, const std::string& params,
                      const std::string& args, bool support, const char* descriptionp,
                      const std::function<void()>& emitHeader);

    // Returns pointer to current output file object.
    V3OutCFile* ofp() const VL_MT_SAFE { return m_ofp; }

    void puts(const string& str) { ofp()->puts(str); }
    void putns(const AstNode* nodep, const string& str) { ofp()->putns(nodep, str); }
    void putOffsetofPragmaPush() {
        // offsetof on the non-standard-layout generated classes works but warns, so suppress it
        puts("\n#if defined(__GNUC__)\n");
        puts("# pragma GCC diagnostic push\n");
        puts("# pragma GCC diagnostic ignored \"-Winvalid-offsetof\"\n");
        puts("#endif\n");
    }
    void putOffsetofPragmaPop() {
        puts("\n#if defined(__GNUC__)\n");
        puts("# pragma GCC diagnostic pop\n");
        puts("#endif\n");
    }
    void putsHeader() { ofp()->putsHeader(); }
    void putbs(const string& str) { ofp()->putbs(str); }
    void putnbs(const AstNode* nodep, const string& str) { ofp()->putnbs(nodep, str); }
    void putsDecoration(const AstNode* nodep, const string& str) {
        if (v3Global.opt.decoration()) putns(nodep, str);
    }
    void putsQuoted(const string& str) { ofp()->putsQuoted(str); }
    void ensureNewLine() { ofp()->ensureNewLine(); }
    bool optSystemC() { return v3Global.opt.systemC(); }
    static string protect(const string& name) VL_MT_SAFE { return VIdProtect::protect(name); }
    static string funcNameProtect(const AstCFunc* nodep, const AstNodeModule* modp = nullptr);
    // Whether this member lives in 'union { struct { HERE } __Vnontrivs; }'
    static bool isUnionMember(const AstVar* varp) VL_MT_STABLE {
        const AstNodeModule* const modp = EmitCParentModule::get(varp);
        if (!modp) return false;
        if (VN_IS(modp, Class)) return false;  // Classes use real constructors
        if (modp->isConstPool()) return false;  // Constant pool has special handling
        return !varp->isTriviallyConstructible();
    }
    static bool isSharedScheduler(const AstVar* varp) VL_MT_STABLE {
        // Only relevant when precompiling a library
        if (!v3Global.opt.precompiledCreate()) return false;
        const AstBasicDType* const basicp = varp->basicp();
        return basicp && (basicp->isDelayScheduler() || basicp->isDynamicTriggerScheduler());
    }
    static bool isExplicitlyConstructed(const AstVar* varp) VL_MT_STABLE {
        // Only this model's own members are constructed here
        return varp->isModelState() && isUnionMember(varp);
    }
    // Name to access a module member as
    static std::string varName(const AstVar* varp) VL_MT_STABLE {
        const std::string name = varp->nameProtect();
        // local scope, shared reference
        if (isSharedScheduler(varp)) return name;
        // Primary IOs live 'union { struct { HERE } __VprimaryPorts; }'
        if (varp->isPrimaryIO()) return "__VprimaryPorts." + name;
        // A precompiled module's layout is never grouped, so the path is name alone
        if (varp->isPrecompiled() && isUnionMember(varp)) return "__Vnontrivs." + name;
        if (isExplicitlyConstructed(varp)) {
            const EmitCMemberGroups groups{
                EmitCParentModule::data(EmitCParentModule::get(varp)).count};
            return "__Vnontrivs." + groups.namedPath(EmitCParentModule::data(varp).index) + name;
        }
        return name;
    }
    // Name of the instance member for the given scope
    static std::string instName(const AstScope* scopep) {
        return "vlInst." + VIdProtect::protectIf(scopep->nameDotless(), scopep->protect());
    }
    // Argument list; if 'cpp', C++ rather than a C header
    string cFuncArgs(const AstCFunc* nodep, bool cpp = true);
    // The closure type of 'portp', if it is the closure argument of a function (see V3Delayed)
    static const AstStructDType* closureDTypep(const AstVar* portp) {
        const AstStructDType* const dtypep = VN_CAST(portp->dtypep()->skipRefp(), StructDType);
        return dtypep && dtypep->isClosure() ? dtypep : nullptr;
    }
    void emitCFuncHeader(const AstCFunc* funcp, const AstNodeModule* modp, bool withScope);
    void emitCFuncDecl(const AstCFunc* funcp, const AstNodeModule* modp, bool cLinkage = false);
    void emitVarDecl(const AstVar* nodep, bool asRef = false);
    void emitVarAccessors(const AstVar* nodep);
    template <typename T_Callable>
    static void forModCUse(const AstNodeModule* modp, VUseType useType, T_Callable action) {
        for (const AstNode* const itemp : modp->stmtspList()) {
            if (const AstCUse* const usep = VN_CAST(itemp, CUse)) {
                if (usep->useType().containsAny(useType)) {
                    const bool headerRequiresFullType
                        = usep->useType().containsAny(VUseType::INT_INCLUDE);
                    const bool implRequestedFullType
                        = usep->useType().containsAny(VUseType::IMP_INCLUDE)
                          && useType.containsAny(VUseType::IMP_INCLUDE);
                    // Header already included the file, so implementation doesn't have to
                    if (headerRequiresFullType && implRequestedFullType) continue;
                    if (headerRequiresFullType || implRequestedFullType) {
                        action("#include \"" + EmitCUtil::prefixNameProtect(usep) + ".h\"\n");
                        continue;  // Forward declaration is not necessary
                    }
                    if (usep->useType().containsAny(VUseType::INT_FWD_CLASS)) {
                        action("class " + EmitCUtil::prefixNameProtect(usep) + ";\n");
                    }
                }
            }
        }
    }
    void emitModCUse(const AstNodeModule* modp, VUseType useType);
    void emitSystemCSection(const AstNodeModule* modp, VSystemCSectionType type);
    static std::pair<string, FileLine*> scSection(const AstNodeModule* modp,
                                                  VSystemCSectionType type);

    // CONSTRUCTORS
    EmitCBaseVisitorConst() = default;
    ~EmitCBaseVisitorConst() override {
        UASSERT(!m_ofp, "Did not close output file");
        // Add files cerated to the netlist (unless retrieved before destruction)
        for (AstCFile* const cfilep : m_newCfileps) v3Global.rootp()->addFilesp(cfilep);
    }
};

#endif  // guard
