// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Emit C++ for model entry point class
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

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3EmitC.h"
#include "V3EmitCFunc.h"
#include "V3UniqueNames.h"

#include <algorithm>
#include <functional>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

class EmitCModel final : public EmitCFunc {
    // TYPES
    using CFuncVector = std::vector<const AstCFunc*>;

    // MEMBERS
    V3UniqueNames m_uniqueNames;  // For generating unique file names

    // METHODS

    // Name of the linked library's counterpart of one of our root's entry points
    static string libRootFuncName(const V3LinkInfo& link, const AstCFunc* funcp) {
        return link.libPrefix() + "_" + AstNode::encodeName("$root") + "__" + funcp->name();
    }

    CFuncVector findFuncps(std::function<bool(const AstCFunc*)> cb) {
        CFuncVector funcps;
        for (AstNode* const nodep : m_modp->stmtspList()) {
            if (const AstCFunc* const funcp = VN_CAST(nodep, CFunc)) {
                if (cb(funcp)) funcps.push_back(funcp);
            }
        }
        stable_sort(funcps.begin(), funcps.end(),
                    [](const AstNode* ap, const AstNode* bp) { return ap->name() < bp->name(); });
        return funcps;
    }

    // Whether 'funcp' is a DPI function with arguments of unpacked structures
    static bool isDpiPassingStructs(const AstCFunc* funcp) {
        if (!funcp->dpiImportPrototype() && !funcp->dpiExportDispatcher()) return false;
        for (const AstVar* const varp : funcp->argspList()) {
            if (varp->dtypep()->containsUnpackedStruct()) return true;
        }
        return false;
    }

    void putSectionDelimiter(const string& name) {
        puts("\n");
        puts("//============================================================\n");
        puts("// " + name + "\n");
    }

    void emitHeader(AstNodeModule* modp) {
        openNewOutputHeaderFile(EmitCUtil::topClassName(), "Primary model header");
        puts("//\n");
        puts("// This header should be included by all source files instantiating the design.\n");
        puts("// The class here is then constructed to instantiate the design.\n");
        puts("// See the Verilator manual for examples.\n");

        ofp()->putsGuard();

        // Include files
        puts("\n");
        ofp()->putsIntTopInclude();

        puts("#include \"verilated.h\"\n");
        if (v3Global.opt.systemC()) puts("#include \"verilated_sc.h\"\n");
        if (v3Global.opt.mtasks()) puts("#include \"verilated_threads.h\"\n");
        if (v3Global.opt.savable()) puts("#include \"verilated_save.h\"\n");
        if (v3Global.opt.coverage()) puts("#include \"verilated_cov.h\"\n");
        if (v3Global.opt.coverage() || v3Global.useCovergroup())
            puts("#include \"verilated_covergroup.h\"\n");
        if (v3Global.dpi()) puts("#include \"svdpi.h\"\n");
        // The model needs the C structures DPI functions pass, which the DPI header declares
        if (!findFuncps(isDpiPassingStructs).empty()) {
            puts("#include \"" + EmitCUtil::topClassName() + "__Dpi.h\"\n");
        }

        // Declare foreign instances up front to make C++ happy
        puts("\n");
        puts("class " + EmitCUtil::symClassName() + ";\n");
        puts("class " + EmitCUtil::prefixNameProtect(modp) + ";\n");  // For rootp pointer only
        emitModCUse(modp, VUseType::INT_FWD_CLASS);  // Note: This is needed for cell forwarding

        puts("\n");

        puts("// This class is the main interface to the Verilated model\n");
        putns(modp, "class alignas(VL_CACHE_LINE_BYTES) " + EmitCUtil::topClassName()
                        + " VL_NOT_FINAL : ");
        if (optSystemC()) {
            // SC_MODULE, but with multiple-inheritance of VerilatedModel
            puts("public ::sc_core::sc_module, ");
        }
        puts("public VerilatedModel {\n");
        // The symbol table references the model's evaluation state
        puts("friend class " + EmitCUtil::symClassName() + ";\n");

        ofp()->resetPrivate();
        ofp()->putsPrivate(true);  // private:

        puts("// Symbol table holding complete model state (owned by this class)\n");
        puts(EmitCUtil::symClassName() + "* const vlSymsp;\n");
        puts("// Evaluation loop\n");
        puts("VerilatedEvalLoop m_evalLoop;\n");  // Evaluation loop

        puts("\n");
        ofp()->putsPrivate(false);  // public:

        puts("\n// CONSTEXPR CAPABILITIES\n");
        puts("// Verilated with --trace?\n");
        puts("static constexpr bool traceCapable = "s
             + (v3Global.opt.trace() ? "true;\n"s : "false;\n"s));

        // User accessible IO
        puts("\n// PORTS\n"
             "// The application code writes and reads these signals to\n"
             "// propagate new values into/out from the Verilated model.\n");
        for (const AstNode* const nodep : modp->stmtspList()) {
            if (const AstVar* const varp = VN_CAST(nodep, Var)) {
                if (varp->isPrimaryIO()) {  //
                    emitVarDecl(varp, /* asRef: */ true);
                }
            }
        }
        if (v3Global.opt.emitAccessors()) {
            puts("\n// ACCESSORS\n"
                 "// The application code should use these methods to\n"
                 "// propagate new values into/out from the Verilated model\n"
                 "// instead of using signal variables directly.\n");
            for (const AstNode* const nodep : modp->stmtspList()) {
                if (const AstVar* const varp = VN_CAST(nodep, Var)) {
                    if (varp->isPrimaryIO()) emitVarAccessors(varp);
                }
            }
        }

        // Cells instantiated by the top level (for access to /* verilator public */)
        puts("\n// CELLS\n"
             "// Public to allow access to /* verilator public */ items.\n"
             "// Otherwise the application code can consider these internals.\n");
        for (AstNode* const nodep : modp->stmtspList()) {
            if (const AstCell* const cellp = VN_CAST(nodep, Cell)) {
                if (cellp->modp()->isConstPool()) continue;  // Special emit rules
                putns(cellp, EmitCUtil::prefixNameProtect(cellp->modp()) + "* const "
                                 + cellp->nameProtect() + ";\n");
            }
        }

        // root instance pointer (for access to internals, including public_flat items).
        puts("\n// Root instance pointer to allow access to model internals,\n"
             "// including inlined /* verilator public_flat_* */ items.\n");
        puts(EmitCUtil::prefixNameProtect(modp) + "* const rootp;\n");

        puts("\n");
        ofp()->putsPrivate(false);  // public:
        puts("// CONSTRUCTORS\n");
        if (optSystemC()) {
            puts("SC_CTOR(" + EmitCUtil::topClassName() + ");\n");
            puts("virtual ~" + EmitCUtil::topClassName() + "();\n");
        } else {
            puts("/// Construct the model; called by application code\n");
            puts("/// If contextp is null, then the model will use the default global "
                 "context\n");
            puts("/// If name is \"\", then makes a wrapper with a\n");
            puts("/// single model invisible with respect to DPI scope names.\n");
            puts("explicit " + EmitCUtil::topClassName() + "(VerilatedContext* contextp,"
                 + " const char* name = \"TOP\");\n");
            puts("explicit " + EmitCUtil::topClassName() + "(const char* name = \"TOP\");\n");
            puts("/// Destroy the model; called (often implicitly) by application code\n");
            puts("virtual ~" + EmitCUtil::topClassName() + "();\n");
        }
        ofp()->putsPrivate(true);
        puts("VL_UNCOPYABLE(" + EmitCUtil::topClassName() + ");  ///< Copying not allowed\n");
        if (!optSystemC()) {
            puts("\n");
            puts("protected:\n");
            ofp()->resetPrivate();
            puts(EmitCUtil::topClassName()
                 + "(VerilatedContext* contextp, const char* name, bool isRoot);\n");
        }

        puts("\n");
        ofp()->putsPrivate(false);  // public:
        puts("// API METHODS\n");
        const string callEvalEndStep
            = (v3Global.needTraceDumper() && !optSystemC()) ? "eval_end_step(); " : "";
        if (optSystemC()) {
            ofp()->putsPrivate(true);  ///< eval() is invoked by our sensitive() calls.
        }
        if (!optSystemC()) {
            puts("/// Evaluate the model.  Application must call when inputs change.\n");
        }
        if (optSystemC() && v3Global.usesTiming()) {
            puts("void eval();\n");
        } else {
            puts("void eval() { eval_step(); " + callEvalEndStep + "}\n");
        }
        if (!optSystemC()) {
            puts("/// Evaluate when calling multiple units/models per time step.\n");
        }
        puts("void eval_step();\n");
        if (!optSystemC()) {
            puts("/// Evaluate at end of a timestep for tracing, when using eval_step().\n");
            puts("/// Application must call after all eval() and before time changes.\n");
            puts("void eval_end_step()");
            if (callEvalEndStep == "") {
                puts(" {}\n");
            } else {
                puts(";\n");
            }
        }
        if (!optSystemC()) {
            puts("/// Simulation complete, run final blocks.  Application "
                 "must call on completion.\n");
        }
        ofp()->putsPrivate(false);  // public:
        puts("void final();\n");

        puts("/// Are there scheduled events to handle?\n");
        puts("bool eventsPending();\n");
        puts("/// Returns time at next time slot. Aborts if !eventsPending()\n");
        puts("uint64_t nextTimeSlot();\n");

        if (v3Global.opt.trace() || !optSystemC()) {
            puts("/// Trace signals in the model; called by application code\n");
            // Backward-compatible usage of calling trace() on the model - now part of context
            puts("void trace(VerilatedTraceBaseC* tfp, int levels, int options = 0) {"
                 " contextp()->trace(tfp, levels, options); }\n");
        }
        if (v3Global.opt.trace() && optSystemC()) {
            puts("/// SC tracing; avoid overloaded virtual function lint warning\n");
            puts("void trace(sc_core::sc_trace_file* tfp) const override { "
                 "::sc_core::sc_module::trace(tfp); }\n");
        }

        if (!optSystemC()) {
            puts("/// Retrieve name of this model instance (as passed to constructor).\n");
            puts("const char* name() const;\n");
        }

        // Emit DPI export dispatcher declarations
        {
            const CFuncVector funcps
                = findFuncps([](const AstCFunc* nodep) { return nodep->dpiExportDispatcher(); });
            if (!funcps.empty()) {
                puts("\n/// DPI Export functions\n");
                for (const AstCFunc* funcp : funcps) emitCFuncDecl(funcp, modp);
            }
        }

        if (v3Global.opt.savable()) {
            puts("\n");
            puts("// Serialization functions\n");
            puts("friend VerilatedSerialize& operator<<(VerilatedSerialize& os, "  //
                 + EmitCUtil::topClassName() + "& rhs);\n");
            puts("friend VerilatedDeserialize& operator>>(VerilatedDeserialize& os, "
                 + EmitCUtil::topClassName() + "& rhs);\n");
        }

        puts("\n// Abstract methods from VerilatedModel\n");
        puts("const char* hierName() const override final;\n");
        puts("const char* modelName() const override final;\n");
        puts("unsigned threads() const override final;\n");
        puts("/// Prepare for cloning the model at the process level (e.g. fork in Linux)\n");
        puts("/// Release necessary resources. Called before cloning.\n");
        puts("void prepareClone() const;\n");
        puts("/// Re-init after cloning the model at the process level (e.g. fork in Linux)\n");
        puts("/// Re-allocate necessary resources. Called after cloning.\n");
        puts("void atClone() const;\n");

        ofp()->putsPrivate(true);  // private:
        puts("\n// Internal functions - the model's evaluation entry points\n");
        puts("void evalBegin() override final;\n");
        puts("void evalEnd() override final;\n");
        for (int i = 0; i < VEval::_ENUM_END; ++i) {
            const VEval eval{i};
            // Only the iterated regions report whether they did any work
            puts(eval.isIterated() ? "bool "s : "void "s);
            puts(eval.evalMethod() + (eval.firstIteration() ? "(bool firstIteration)"s : "()"s));
            puts(" override final;\n");
        }
        for (int i = 0; i < VEval::_ENUM_END; ++i) {
            const VEval eval{i};
            if (!eval.hasTriggers()) continue;
            puts("void " + eval.dumpTriggersMethod() + "() override final;\n");
        }

        puts("};\n");

        ofp()->putsEndGuard();

        closeOutputFile();
    }

    void emitConstructorImplementation(AstNodeModule* modp) {
        const AstVar* const activityp = v3Global.rootp()->activityp();

        if (v3Global.opt.rtmd()) {
            puts("\n");
            if (activityp) {
                puts("extern const VlRtmdActSetRow* const " + EmitCUtil::rtmdActSetTableName()
                     + "[];\n");
            }
            puts("extern const VlRtmdDataTypeRow* const " + EmitCUtil::rtmdDataTypeTableName()
                 + "[];\n");
            puts("extern const VlRtmdGlobalSymRow* const " + EmitCUtil::rtmdGlobalTableName()
                 + "[];\n");
            puts("extern const VlRtmdHierRow* const " + EmitCUtil::rtmdHierTableName() + "[];\n");
            puts("extern const VlRtmdVarTypeRow* const " + EmitCUtil::rtmdVarTypeTableName()
                 + "[];\n");
            puts("\n");
        }

        putSectionDelimiter("Constructors");

        puts("\n");
        const std::string ctorName = EmitCUtil::topClassName() + "::" + EmitCUtil::topClassName();
        if (optSystemC()) {
            putns(modp, ctorName);
            puts("(sc_core::sc_module_name /* unused */)\n");
            puts("    : VerilatedModel{*Verilated::threadContextp()}\n");
            puts("    , vlSymsp{new " + EmitCUtil::symClassName()
                 + "(contextp(), this, name(), true)}\n");
        } else {
            putns(modp, ctorName + "(VerilatedContext* _vcontextp__, const char* _vcname__)\n");
            puts("    : " + EmitCUtil::topClassName() + "{_vcontextp__, _vcname__, true} {}\n\n");

            putns(modp, ctorName);
            puts("(VerilatedContext* _vcontextp__, const char* _vcname__, "
                 "bool _vcisRoot__)\n");
            puts("    : VerilatedModel{*_vcontextp__}\n");
            puts("    , vlSymsp{new " + EmitCUtil::symClassName()
                 + "(contextp(), this, _vcname__, _vcisRoot__)}\n");
        }
        puts("    , m_evalLoop{*this, /*convergeLimit:*/ "s
             + cvtToStr(v3Global.opt.convergeLimit()) + "}\n");

        // Set up IO references
        for (const AstNode* const nodep : modp->stmtspList()) {
            if (const AstVar* const varp = VN_CAST(nodep, Var)) {
                if (varp->isPrimaryIO()) {
                    const string protName = varp->nameProtect();
                    puts("    , ");
                    putns(varp, protName + "{vlSymsp->vlInst.TOP." + varName(varp) + "}\n");
                }
            }
        }

        // Setup cell pointers
        for (AstNode* const nodep : modp->stmtspList()) {
            if (const AstCell* const cellp = VN_CAST(nodep, Cell)) {
                if (cellp->modp()->isConstPool()) continue;  // Special emit rules
                const string protName = cellp->nameProtect();
                puts("    , ");
                putns(cellp, protName + "{vlSymsp->vlInst.TOP." + protName + "}\n");
            }
        }

        // Setup rootp root instance pointer,
        puts("    , rootp{&(vlSymsp->vlInst.TOP)}\n");

        puts("{\n");

        if (v3Global.opt.rtmd()) {
            puts("// Initialize RTMD\n");
            puts("VlRtmd* const rtmdp = new VlRtmd;\n");
            puts("rtmdp->m_modelp = this;\n");
            puts("rtmdp->m_symsp = vlSymsp;\n");
            if (activityp) {
                puts("rtmdp->m_activityFlagsp = vlSymsp->vlInst.TOP." + varName(activityp)
                     + ".data();\n");
                // A single chunk, as it is not split
                puts("rtmdp->m_actSetsTabp = " + EmitCUtil::rtmdActSetTableName() + "[0];\n");
            }
            puts("rtmdp->m_opt.m_trace = "s + (v3Global.opt.trace() ? "true" : "false") + ";\n");
            puts("rtmdp->m_opt.m_traceParallel = "s
                 + (v3Global.opt.useTraceParallel() ? "true" : "false") + ";\n");
            puts("rtmdp->m_opt.m_traceStructs = "s
                 + (v3Global.opt.traceStructs() ? "true" : "false") + ";\n");
            puts("rtmdp->m_opt.m_traceUnderscore = "s
                 + (v3Global.opt.traceUnderscore() ? "true" : "false") + ";\n");
            puts("rtmdp->m_opt.m_traceMaxArray = " + std::to_string(v3Global.opt.traceMaxArray())
                 + ";\n");
            puts("rtmdp->m_opt.m_traceMaxWidth = " + std::to_string(v3Global.opt.traceMaxWidth())
                 + ";\n");
            puts("rtmdp->m_chunkShift = " + std::to_string(v3Global.opt.outputSplitRtmdLog2())
                 + ";\n");
            puts("rtmdp->m_dataTypesTabpp = " + EmitCUtil::rtmdDataTypeTableName() + ";\n");
            puts("rtmdp->m_globalSymsTabpp = " + EmitCUtil::rtmdGlobalTableName() + ";\n");
            puts("rtmdp->m_hierTabpp = " + EmitCUtil::rtmdHierTableName() + ";\n");
            puts("rtmdp->m_varTypesTabpp = " + EmitCUtil::rtmdVarTypeTableName() + ";\n");
            puts("m_rtmdp = rtmdp;\n");
        }

        puts("// Register model with the context\n");
        puts("contextp()->addModel(this);\n");
        if (v3Global.hasProgramInitial()) puts("contextp()->programPendingAdd();\n");
        if (v3Global.opt.profExec()) {
            putsDecoration(nullptr, "// Profile the evaluation loop's region loops\n");
            const bool topLevel = !v3Global.opt.hierChild() && v3Global.opt.libCreate().empty();
            puts("m_evalLoop.profiler(vlSymsp->__Vm_executionProfilerp, /*topLevel:*/ "s
                 + (topLevel ? "true" : "false") + ");\n");
        }

        if (optSystemC()) {
            // Create sensitivity list for when to evaluate the model.
            putsDecoration(nullptr, "// Sensitivities on all clocks and combinational inputs\n");
            puts("SC_METHOD(eval);\n");
            if (v3Global.usesTiming()) {
                putsDecoration(nullptr, "// Notified by pending time delays/DPI exports\n");
                puts("sensitive << vlSymsp->__Vm_wakeEvent;\n");
            }
            for (AstNode* const nodep : modp->stmtspList()) {
                if (const AstVar* const varp = VN_CAST(nodep, Var)) {
                    if (varp->isNonOutput() && (varp->isScSensitive() || varp->isPrimaryClock())) {
                        int vects = 0;
                        // This isn't very robust and may need cleanup for other data types
                        for (AstUnpackArrayDType* arrayp
                             = VN_CAST(varp->dtypeSkipRefp(), UnpackArrayDType);
                             arrayp;
                             arrayp = VN_CAST(arrayp->subDTypep()->skipRefp(), UnpackArrayDType)) {
                            const int vecnum = vects++;
                            UASSERT_OBJ(arrayp->hi() >= arrayp->lo(), varp,
                                        "Should have swapped msb & lsb earlier.");
                            const string ivar = "__Vi"s + cvtToStr(vecnum);
                            putns(varp, "for (int __Vi" + cvtToStr(vecnum) + " = "
                                            + cvtToStr(arrayp->lo()));
                            puts("; " + ivar + " <= " + cvtToStr(arrayp->hi()));
                            puts("; ++" + ivar + ") {\n");
                        }
                        putns(varp, "sensitive << " + varp->nameProtect());
                        for (int v = 0; v < vects; ++v) puts("[__Vi" + cvtToStr(v) + "]");
                        puts(";\n");
                        for (int v = 0; v < vects; ++v) puts("}\n");
                    }
                }
            }
            puts("\n");
        }

        puts("}\n");

        if (!optSystemC()) {
            puts("\n");
            puts(EmitCUtil::topClassName() + "::" + EmitCUtil::topClassName()
                 + "(const char* _vcname__)\n");
            puts("    : " + EmitCUtil::topClassName()
                 + "(Verilated::threadContextp(), _vcname__)\n{\n}\n");
        }
    }

    void emitDestructorImplementation() {
        putSectionDelimiter("Destructor");

        puts("\n");
        puts(EmitCUtil::topClassName() + "::~" + EmitCUtil::topClassName() + "() {\n");
        if (v3Global.hasProgramInitial()) {
            puts("if (!m_didInit) contextp()->programPendingRelease();\n");
        }
        puts("delete vlSymsp;\n");
        puts("}\n");
    }

    void emitStandardMethods1(AstNodeModule* modp) {
        UASSERT_OBJ(modp->isTop(), modp, "Attempting to emitWrapEval for non-top class");

        const string topModNameProtected = EmitCUtil::prefixNameProtect(modp);
        const string selfDecl = "(" + topModNameProtected + "* vlSelf)";

        putSectionDelimiter("Evaluation function");

        // Forward declarations
        puts("\n");
        puts("#ifdef VL_DEBUG\n");
        puts("void " + topModNameProtected + "__" + protect("_eval_debug_assertions") + selfDecl
             + ";\n");
        puts("#endif  // VL_DEBUG\n");
        AstNetlist* const netlistp = v3Global.rootp();
        for (int i = 0; i < VEval::_ENUM_END; ++i) {
            emitCFuncDecl(netlistp->evalFuncp(VEval{i}), modp);
        }
        for (int i = 0; i < VEval::_ENUM_END; ++i) {
            const VEval eval{i};
            if (eval.hasTriggers()) emitCFuncDecl(netlistp->dumpTriggersFuncp(eval), modp);
        }

        if (v3Global.opt.linksWithPrecompiled()) {
            puts("\n// Evaluation entry points of linked libraries\n");
            for (const auto& link : v3Global.opt.links()) {
                for (int i = 0; i < VEval::_ENUM_END; ++i) {
                    const VEval eval{i};
                    const AstCFunc* const funcp = netlistp->evalFuncp(eval);
                    if (funcp->slow()) puts("VL_ATTR_COLD ");
                    puts(eval.isIterated() ? "bool " : "void ");
                    puts(libRootFuncName(link, funcp) + "(" + link.libPrefix() + "_"
                         + AstNode::encodeName("$root") + "* vlSelf");
                    if (eval.firstIteration()) puts(", CData firstIteration");
                    puts(");\n");
                    if (eval.hasTriggers()) {
                        puts("VL_ATTR_COLD void "
                             + libRootFuncName(link, netlistp->dumpTriggersFuncp(eval)) + "("
                             + link.libPrefix() + "_" + AstNode::encodeName("$root")
                             + "* vlSelf);\n");
                    }
                }
            }
        }

        if (optSystemC() && v3Global.usesTiming()) {
            // ::eval
            puts("\nvoid " + EmitCUtil::topClassName() + "::eval() {\n");
            puts("eval_step();\n");
            puts("if (eventsPending()) {\n");
            puts("sc_core::sc_time dt = sc_core::sc_time::from_value(nextTimeSlot() - "
                 "contextp()->time());\n");
            puts("vlSymsp->__Vm_wakeEvent.notify(dt);\n");
            puts("}\n");
            puts("}\n");
        }

        // ::eval_step - the run-time library drives the whole time step
        puts("\nvoid " + EmitCUtil::topClassName() + "::eval_step() {\n");
        puts("VL_DEBUG_IF(VL_DBG_MSGF(\"+++++TOP Evaluate " + EmitCUtil::topClassName()
             + "::eval_step\\n\"); );\n");
        puts("m_evalLoop.eval();\n");
        puts("}\n");

        // ::evalBegin - prepare the model for a time step
        puts("\nvoid " + EmitCUtil::topClassName() + "::evalBegin() {\n");
        puts("#ifdef VL_DEBUG\n");
        putsDecoration(nullptr, "// Debug assertions\n");
        puts(topModNameProtected + "__" + protect("_eval_debug_assertions")
             + "(&(vlSymsp->vlInst.TOP));\n");
        puts("#endif  // VL_DEBUG\n");

        if (const AstVar* const varp = v3Global.rootp()->activityp()) {
            const std::string flags = "vlSymsp->vlInst.TOP." + varName(varp);
            // Clear the activity flags if traced since the last evaluation
            puts("if (m_didDump) {\n");
            puts("m_didDump = false;\n");
            puts(flags + ".fill(0);\n");
            puts("}\n");
            // Unconditional activity flag saying something evaluated
            puts(flags + "[0] = 1;\n");  // Always index 0
        }

        if (v3Global.hasEvents()) puts("vlSymsp->clearTriggeredEvents();\n");
        if (v3Global.hasClasses()) puts("vlSymsp->__Vm_deleter.deleteAll();\n");

        puts("}\n");

        // ::evalEnd - the time step is complete
        puts("\nvoid " + EmitCUtil::topClassName() + "::evalEnd() {\n");
        putsDecoration(nullptr, "// Evaluate cleanup\n");
        puts("Verilated::endOfEval(vlSymsp->__Vm_evalMsgQp);\n");
        if (AstVar* const delaySchedp = v3Global.rootp()->delaySchedulerp()) {
            puts("vlSymsp->vlInst.TOP.");
            puts(varName(delaySchedp));
            puts(".cleanupForevered();\n");
        }

        puts("}\n");

        // Evaluation entry points
        for (int i = 0; i < VEval::_ENUM_END; ++i) {
            const VEval eval{i};
            AstCFunc* const funcp = v3Global.rootp()->evalFuncp(eval);
            puts(eval.isIterated() ? "\nbool " : "\nvoid ");
            puts(EmitCUtil::topClassName() + "::" + eval.evalMethod() + "(");
            if (eval.firstIteration()) puts("bool firstIteration");
            puts(") {\n");
            if (v3Global.opt.linksWithPrecompiled()) {
                if (eval.isIterated()) puts("bool __Vchanged = false;\n");
                // A linked library's root owns its own static trigger schedulers and trigger
                // state by value, so its evaluation has to run alongside ours or coroutines
                // suspended on its triggers are never resumed. It goes first, as its packages
                // are compiled before our code.
                for (const auto& link : v3Global.opt.links()) {
                    if (eval.isIterated()) puts("__Vchanged |= ");
                    puts(libRootFuncName(link, funcp) + "(&(vlSymsp->"
                         + EmitCUtil::libSymsVarName(link.libPrefix()) + "->vlInst.TOP)");
                    if (eval.firstIteration()) puts(", firstIteration");
                    puts(");\n");
                }
                if (eval.isIterated()) puts("__Vchanged |= ");
                puts(funcNameProtect(funcp, m_modp) + "(&(vlSymsp->vlInst.TOP)");
                if (eval.firstIteration()) puts(", firstIteration");
                puts(");\n");
                if (eval.isIterated()) puts("return __Vchanged;\n");
            } else {
                if (eval.isIterated()) puts("return ");
                puts(funcNameProtect(funcp, m_modp) + "(&(vlSymsp->vlInst.TOP)");
                if (eval.firstIteration()) puts(", firstIteration");
                puts(");\n");
            }
            if (eval == VEval::INITIAL && v3Global.hasProgramInitial()) {
                puts("contextp()->programPendingEnd();\n");
            }
            puts("}\n");
        }

        // The trigger dump of each region
        for (int i = 0; i < VEval::_ENUM_END; ++i) {
            const VEval eval{i};
            if (!eval.hasTriggers()) continue;
            puts("\nVL_ATTR_COLD void " + EmitCUtil::topClassName()
                 + "::" + eval.dumpTriggersMethod() + "() {\n");
            // Linked libraries' regions iterate with ours, so their triggers may be the cause
            for (const auto& link : v3Global.opt.links()) {
                puts(libRootFuncName(link, v3Global.rootp()->dumpTriggersFuncp(eval))
                     + "(&(vlSymsp->" + EmitCUtil::libSymsVarName(link.libPrefix())
                     + "->vlInst.TOP));\n");
            }
            puts(funcNameProtect(v3Global.rootp()->dumpTriggersFuncp(eval), m_modp)
                 + "(&(vlSymsp->vlInst.TOP));\n");
            puts("}\n");
        }
    }

    void emitStandardMethods2(AstNodeModule* modp) {
        // ::eval_end_step
        if (v3Global.needTraceDumper() && !optSystemC()) {
            puts("\n");
            putns(modp, "void " + EmitCUtil::topClassName() + "::eval_end_step() {\n");
            puts("VL_DEBUG_IF(VL_DBG_MSGF(\"+eval_end_step " + EmitCUtil::topClassName()
                 + "::eval_end_step\\n\"); );\n");
            puts("#ifdef VM_TRACE\n");
            putsDecoration(nullptr, "// Tracing\n");
            // SystemC's eval loop deals with calling trace, not us
            puts("if (VL_UNLIKELY(vlSymsp->__Vm_dumping)) vlSymsp->_traceDump();\n");
            puts("#endif  // VM_TRACE\n");
            puts("}\n");
        }

        putSectionDelimiter("Events and timing");
        if (auto* const delaySchedp = v3Global.rootp()->delaySchedulerp()) {
            putns(modp, "\nbool " + EmitCUtil::topClassName()
                            + "::eventsPending() { return !vlSymsp->vlInst.TOP.");
            puts(varName(delaySchedp));
            puts(".empty() && !contextp()->gotFinish(); }\n\n");

            putns(modp, "uint64_t " + EmitCUtil::topClassName()
                            + "::nextTimeSlot() { return vlSymsp->vlInst.TOP.");
            puts(varName(delaySchedp));
            puts(".nextTimeSlot(); }\n");
        } else {
            putns(modp, "\nbool " + EmitCUtil::topClassName()
                            + "::eventsPending() { return false; }\n\n");
            puts("uint64_t " + EmitCUtil::topClassName() + "::nextTimeSlot() {\n");
            puts("VL_FATAL_MT(__FILE__, __LINE__, \"\", \"No delays in the design\");\n");
            puts("return 0;\n}\n");
        }

        putSectionDelimiter("Utilities");

        if (!optSystemC()) {
            // ::name
            puts("\n");
            putns(modp, "const char* " + EmitCUtil::topClassName() + "::name() const {\n");
            puts(/**/ "return vlSymsp->name();\n");
            puts("}\n");
        }

        putSectionDelimiter("Invoke final blocks");
        // ::final
        puts("\nVL_ATTR_COLD void " + EmitCUtil::topClassName() + "::final() {\n");
        puts("contextp()->executingFinal(true);\n");
        puts("evalFinal();\n");
        puts("contextp()->executingFinal(false);\n");
        puts("}\n");

        putSectionDelimiter("Implementations of abstract methods from VerilatedModel\n");
        putns(modp, "\nconst char* " + EmitCUtil::topClassName()
                        + "::hierName() const { return vlSymsp->name(); }\n");
        putns(modp, "const char* " + EmitCUtil::topClassName() + "::modelName() const { return \""
                        + EmitCUtil::topClassName() + "\"; }\n");
        const int threads = v3Global.opt.hierChild()
                                ? v3Global.opt.threads()
                                : std::max(v3Global.opt.threads(), v3Global.opt.hierThreads());
        putns(modp, "unsigned " + EmitCUtil::topClassName() + "::threads() const { return "
                        + cvtToStr(threads) + "; }\n");
        putns(modp, "void " + EmitCUtil::topClassName()
                        + "::prepareClone() const { contextp()->prepareClone(); }\n");
        putns(modp, "void " + EmitCUtil::topClassName() + "::atClone() const {\n");
        if (v3Global.opt.threads() > 1) {
            puts("vlSymsp->__Vm_threadPoolp = static_cast<VlThreadPool*>(");
        }
        puts("contextp()->threadPoolpOnClone()");
        if (v3Global.opt.threads() > 1) puts(")");
        puts(";\n}\n");
    }

    void emitSerializationFunctions() {
        putSectionDelimiter("Model serialization");

        puts("\nVerilatedSerialize& operator<<(VerilatedSerialize& os, "
             + EmitCUtil::topClassName() + "& rhs) {\n");
        puts(/**/ "Verilated::quiesce();\n");
        puts(/**/ "rhs.vlSymsp->" + protect("__Vserialize") + "(os);\n");
        puts(/**/ "return os;\n");
        puts("}\n");

        puts("\nVerilatedDeserialize& operator>>(VerilatedDeserialize& os, "
             + EmitCUtil::topClassName() + "& rhs) {\n");
        puts(/**/ "Verilated::quiesce();\n");
        puts(/**/ "rhs.vlSymsp->" + protect("__Vdeserialize") + "(os);\n");
        puts(/**/ "return os;\n");
        puts("}\n");
    }

    void emitImplementation(AstNodeModule* modp) {
        openNewOutputSourceFile(EmitCUtil::topClassName(), false, false,
                                "Model implementation (design independent parts)");
        puts("\n");
        puts("#include \"" + EmitCUtil::pchClassName() + ".h\"\n");
        if (v3Global.opt.rtmd()) puts("#include \"verilated_rtmd.h\"\n");

        emitConstructorImplementation(modp);
        emitDestructorImplementation();
        emitStandardMethods1(modp);
        emitStandardMethods2(modp);
        if (v3Global.opt.savable()) emitSerializationFunctions();

        closeOutputFile();
    }

    void emitDpiExportDispatchers(AstNodeModule* modp) {
        UASSERT(!ofp(), "Output file should not be open");

        // File name utils
        V3UniqueNames uniqueNames;
        const std::string fileBaseName = EmitCUtil::topClassName() + "__Dpi_Export";

        // Emit DPI Export dispatchers
        for (AstNode* const nodep : modp->stmtspList()) {
            AstCFunc* const funcp = VN_CAST(nodep, CFunc);
            if (!funcp || !funcp->dpiExportDispatcher()) continue;

            if (splitNeeded()) {
                // Splitting file, so using parallel build.
                v3Global.useParallelBuild(true);
                // Close old file
                closeOutputFile();
            }

            if (!ofp()) {
                openNewOutputSourceFile(uniqueNames.get(fileBaseName), false, false,
                                        "Implementation of DPI export functions.");
                puts("\n");
                puts("#include \"" + EmitCUtil::topClassName() + ".h\"\n");
                puts("#include \"" + EmitCUtil::symClassName() + ".h\"\n");
                puts("#include \"verilated_dpi.h\"\n");
                puts("\n");
                m_lazyDecls.reset();
            }

            iterateConst(funcp);
        }

        if (ofp()) closeOutputFile();
    }

    void main(AstNodeModule* modp) {
        m_modp = modp;
        emitHeader(modp);
        emitImplementation(modp);
        if (v3Global.dpi()) emitDpiExportDispatchers(modp);
    }

    // VISITORS

public:
    explicit EmitCModel(AstNodeModule* topModulep) { main(topModulep); }
};

//######################################################################
// EmitC class functions

void V3EmitC::emitcModel() {
    UINFO(2, __FUNCTION__ << ":");
    // Precompiled libs do not need a model
    if (v3Global.opt.precompiledCreate()) return;
    v3Global.rootp()->addEvalStats("emitc");
    { EmitCModel{v3Global.rootp()->topModulep()}; }
}
