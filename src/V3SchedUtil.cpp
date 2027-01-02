// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Utility functions used by code scheduling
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
//
//
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Cfg.h"
#include "V3EmitCBase.h"
#include "V3EmitV.h"
#include "V3Order.h"
#include "V3Sched.h"
#include "V3StaticPrefix.h"
#include "V3Stats.h"

VL_DEFINE_DEBUG_FUNCTIONS;

namespace V3Sched {
namespace util {

AstCFunc* makeSubFunction(AstNetlist* netlistp, const string& name, bool slow) {
    AstScope* const scopeTopp = netlistp->topScopep()->scopep();
    AstCFunc* const funcp = new AstCFunc{netlistp->fileline(), name, scopeTopp, ""};
    funcp->dontCombine(true);
    funcp->isStatic(false);
    funcp->isLoose(true);
    funcp->slow(slow);
    funcp->isConst(false);
    funcp->declPrivate(true);
    scopeTopp->addBlocksp(funcp);
    return funcp;
}

AstVarScope* newArgument(AstCFunc* funcp, AstNodeDType* dtypep, const string& name,
                         VDirection direction) {
    FileLine* const flp = funcp->fileline();
    AstScope* const scopep = funcp->scopep();
    AstVar* const varp = new AstVar{flp, VVarType::BLOCKTEMP, name, dtypep};
    varp->funcLocal(true);
    varp->direction(direction);
    funcp->addArgsp(varp);
    AstVarScope* const vscp = new AstVarScope{flp, scopep, varp};
    scopep->addVarsp(vscp);
    return vscp;
}

AstNodeStmt* setVar(AstVarScope* vscp, uint32_t val) {
    FileLine* const flp = vscp->fileline();
    AstVarRef* const refp = new AstVarRef{flp, vscp, VAccess::WRITE};
    AstConst* const valp = new AstConst{flp, AstConst::DTyped{}, vscp->dtypep()};
    valp->num().setLong(val);
    return new AstAssign{flp, refp, valp};
}

AstNodeStmt* incrementVar(AstVarScope* vscp) {
    FileLine* const flp = vscp->fileline();
    AstVarRef* const wrefp = new AstVarRef{flp, vscp, VAccess::WRITE};
    AstVarRef* const rrefp = new AstVarRef{flp, vscp, VAccess::READ};
    AstConst* const onep = new AstConst{flp, AstConst::DTyped{}, vscp->dtypep()};
    onep->num().setLong(1);
    return new AstAssign{flp, wrefp, new AstAdd{flp, rrefp, onep}};
}

AstNodeStmt* callVoidFunc(AstCFunc* funcp) {
    if (!funcp) return nullptr;
    AstCCall* const callp = new AstCCall{funcp->fileline(), funcp};
    callp->dtypeSetVoid();
    return callp->makeStmt();
}

static AstCFunc* splitCheckCreateNewSubFunc(AstCFunc* ofuncp) {
    static std::map<AstCFunc*, uint32_t> s_funcNums;  // What split number to attach to a function
    const uint32_t funcNum = s_funcNums[ofuncp]++;
    const std::string name = ofuncp->name() + "__" + cvtToStr(funcNum);
    AstScope* const scopep = ofuncp->scopep();
    AstCFunc* const subFuncp = new AstCFunc{ofuncp->fileline(), name, scopep};
    scopep->addBlocksp(subFuncp);
    subFuncp->dontCombine(true);
    subFuncp->isStatic(ofuncp->isStatic());
    subFuncp->isLoose(true);
    subFuncp->slow(ofuncp->slow());
    subFuncp->ifdef(ofuncp->ifdef());
    subFuncp->declPrivate(ofuncp->declPrivate());
    if (ofuncp->needsVlProcess()) subFuncp->setNeedsVlProcess();
    for (AstVar* const argp : ofuncp->argspList()) {
        AstVar* const clonep = argp->cloneTree(false);
        subFuncp->addArgsp(clonep);
        AstVarScope* const vscp = new AstVarScope{clonep->fileline(), scopep, clonep};
        scopep->addVarsp(vscp);
        argp->user3p(vscp);
    }
    return subFuncp;
};

void splitCheckFinishSubFunc(AstCFunc* ofuncp, AstCFunc* subFuncp,
                             const std::unordered_map<const AstVar*, AstVarScope*>& argVscps) {
    FileLine* const flp = subFuncp->fileline();
    AstCCall* const callp = new AstCCall{subFuncp->fileline(), subFuncp};
    callp->dtypeSetVoid();
    // Pass arguments through to subfunction
    for (AstVar* const argp : ofuncp->argspList()) {
        UASSERT_OBJ(argp->direction() == VDirection::CONSTREF, argp, "Unexpected direction");
        callp->addArgsp(new AstVarRef{flp, argVscps.at(argp), VAccess::READ});
    }

    bool containsAwait = false;
    subFuncp->foreach([&](AstNode* nodep) {
        // Record if it has a CAwait
        if (VN_IS(nodep, CAwait)) containsAwait = true;
        // Redirect references to arguments to the clone in the sub-function
        if (AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
            if (AstVarScope* const vscp = VN_AS(refp->varp()->user3p(), VarScope)) {
                refp->varp(vscp->varp());
                refp->varScopep(vscp);
            }
        }
    });

    if (ofuncp->isCoroutine() && containsAwait) {  // Wrap call with co_await
        subFuncp->rtnType("VlCoroutine");
        ofuncp->addStmtsp(new AstCAwait{flp, callp});
    } else {
        ofuncp->addStmtsp(callp->makeStmt());
    }
}

// Compute, for each top level statement of 'ofuncp', whether a new sub-function may begin there.
// Sub-functions are emitted as separate C++ functions, so they cannot see each other's automatic
// storage. A function-local AstVar declared among the top level statements must therefore end up
// in the same sub-function as every reference to it, otherwise the emitted C++ refers to an
// undeclared identifier (and the AstVar can be deleted from under the still-live references).
static std::vector<bool> splitCheckBreakable(const AstCFunc* ofuncp) {
    // Gather the top level statements, and where each locally declared variable is declared
    std::vector<const AstNode*> stmtps;
    std::unordered_map<const AstVar*, size_t> declIdx;  // Local var -> index it is declared at
    for (const AstNode* const nodep : ofuncp->stmtspList()) {
        if (const AstVar* const varp = VN_CAST(nodep, Var)) declIdx.emplace(varp, stmtps.size());
        stmtps.push_back(nodep);
    }

    // Find the last statement referencing each locally declared variable
    std::vector<size_t> lastUse(stmtps.size());
    for (size_t i = 0; i < stmtps.size(); ++i) {
        lastUse[i] = i;  // A declaration is live at least where it is declared
        stmtps[i]->foreach([&](const AstNodeVarRef* refp) {
            const auto it = declIdx.find(refp->varp());  // 'end()' if not one of our locals
            if (it != declIdx.end()) lastUse[it->second] = std::max(lastUse[it->second], i);
        });
    }

    // A break before statement 'i' is allowed only if no local declared before 'i' is still live
    std::vector<bool> breakable(stmtps.size(), true);
    size_t liveEnd = 0;  // Last index any so far declared local is referenced at
    for (size_t i = 0; i < stmtps.size(); ++i) {
        breakable[i] = liveEnd < i;
        if (VN_IS(stmtps[i], Var)) liveEnd = std::max(liveEnd, lastUse[i]);
    }
    return breakable;
}

// Split large function according to --output-split-cfuncs
void splitCheck(AstCFunc* const ofuncp) {
    if (!ofuncp) return;
    UASSERT_OBJ(!ofuncp->varsp(), ofuncp, "Can't split function with local variables");
    if (!v3Global.opt.outputSplitCFuncs() || !ofuncp->stmtsp()) return;
    if (ofuncp->nodeCount() < v3Global.opt.outputSplitCFuncs()) return;

    // Statement boundaries that would separate a local declaration from a reference to it
    const std::vector<bool> breakable = splitCheckBreakable(ofuncp);

    // Need to find the AstVarScopes for the function arguments. They should be in the same Scope.
    std::unordered_map<const AstVar*, AstVarScope*> argVscps;
    for (AstVar* const argp : ofuncp->argspList()) {
        UASSERT_OBJ(argVscps.size() < 2, argp, "There should be at most 2 arguments, or O(n^2)");
        bool found = false;
        for (AstVarScope* const vscp : ofuncp->scopep()->varspList()) {
            if (vscp->varp() != argp) continue;
            argVscps[argp] = vscp;
            found = true;
            break;
        }
        UASSERT_OBJ(found, argp, "Can't find VarScope for function argument");
    }

    // AstVar::user3p(): AstVarScope for function argument in clone
    const VNUser3InUse user3InUse;

    size_t size = 0;
    AstCFunc* subFuncp = nullptr;

    // Move statements one by one to the new sub-functions
    AstNodeStmt* stmtsp = ofuncp->stmtsp()->unlinkFrBackWithNext();
    for (size_t index = 0; AstNodeStmt* const itemp = stmtsp; ++index) {
        stmtsp = VN_AS(stmtsp->nextp(), NodeStmt);
        if (stmtsp) stmtsp->unlinkFrBackWithNext();
        const size_t itemSize = static_cast<size_t>(itemp->nodeCount());
        size += itemSize;

        if (size > static_cast<size_t>(v3Global.opt.outputSplitCFuncs()) && breakable[index]) {
            if (subFuncp) splitCheckFinishSubFunc(ofuncp, subFuncp, argVscps);
            subFuncp = nullptr;
            size = itemSize;
        }

        if (!subFuncp) subFuncp = splitCheckCreateNewSubFunc(ofuncp);
        subFuncp->addStmtsp(itemp);
    }
    if (subFuncp) splitCheckFinishSubFunc(ofuncp, subFuncp, argVscps);
}

std::unordered_set<const AstVarScope*> computeImplicitSensitivities(AstNodeProcedure* procp) {
    std::unordered_set<const AstVarScope*> implicitSensitivities;
    const AstAlways* const alwaysp = VN_CAST(procp, Always);
    if (alwaysp
        && (alwaysp->keyword() == VAlwaysKwd::ALWAYS_COMB
            || alwaysp->keyword() == VAlwaysKwd::ALWAYS_LATCH)) {
        // The longest static prefixes read, except those written earlier in the block. IEEE
        // 1800-2023 9.2.2.2.1 also excludes those written later, but that read might be a
        // substitute an optimization made for the read of another variable, a sensitivity.
        const V3StaticPrefix prefixes{procp};
        for (const auto& pair : prefixes.varRefs()) {
            AstVarScope* const vscp = pair.first;
            const V3StaticPrefix::Refs& refs = pair.second;
            if (vscp->varp()->ignoreSchedWrite()) {
                // Writes of these do not count, so any read is a sensitivity
                if (refs.m_mayRd.empty() && refs.m_mayRw.empty()) continue;
            } else {
                // The read of a read-write reference is covered by its own write
                if (refs.m_mayRdFirst.empty()) continue;
            }
            implicitSensitivities.emplace(vscp);
        }
    } else {
        // The variables live on entry, as the process might read them before assigning them
        const std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(procp->stmtsp());
        for (const auto& pair : V3Cfg::liveVarScopes(*cfgp)) {
            implicitSensitivities.emplace(pair.first);
        }
    }
    // Reads through forced values the process computes itself do not trigger it either
    VarScopeSet forceReadEdgeIgnores;
    collectForceReadEdgeIgnores(procp, forceReadEdgeIgnores);
    for (const AstVarScope* const vscp : forceReadEdgeIgnores) implicitSensitivities.erase(vscp);
    return implicitSensitivities;
}

namespace {
using VarGrains = std::unordered_map<AstVarScope*, VIntervalSet<uint64_t>>;

bool addGrains(VarGrains& dst, const VarGrains& src) {
    bool changed = false;
    for (const auto& pair : src) {
        if (pair.second.empty()) continue;
        VIntervalSet<uint64_t>& cur = dst[pair.first];
        const VIntervalSet<uint64_t> prev = cur;
        cur.add(pair.second);
        if (!(cur == prev)) changed = true;
    }
    return changed;
}

void intersectGrains(VarGrains& dst, const VarGrains& src) {
    for (auto it = dst.begin(); it != dst.end();) {
        const auto sit = src.find(it->first);
        if (sit == src.end()) {
            it = dst.erase(it);
            continue;
        }
        const VIntervalSet<uint64_t> missing = it->second.minus(sit->second);
        if (!missing.empty()) it->second = it->second.minus(missing);
        if (it->second.empty()) {
            it = dst.erase(it);
        } else {
            ++it;
        }
    }
}

void addDefWrFromNode(VarGrains& dst, AstNode* nodep) {
    const V3StaticPrefix prefixes{nodep};
    for (const auto& pair : prefixes.varRefs()) {
        if (pair.second.m_defWr.empty()) continue;
        if (pair.first->varp()->isFuncLocal()) continue;
        if (pair.first->varp()->ignoreSchedWrite()) continue;
        dst[pair.first].add(pair.second.m_defWr);
    }
}

struct BlockKillInfo final {
    VarGrains m_directDefWr;  // Direct definite writes in this basic block
    std::vector<const AstCFunc*> m_calls;  // Unconditional calls in this basic block
};

// Shared across all functions belonging to the same call-graph SCC.
struct SccSummary final {
    std::vector<AstVarRef*> m_refs;  // Transitive deduplicated non-local var refs
    std::vector<const AstCFunc*> m_funcs;  // Transitive deduplicated non-DPI callees
    bool m_callsDpiContext = false;  // True if any reachable callee calls a context DPI import
};

struct FuncSummary final {
    std::shared_ptr<SccSummary> m_scc;  // Shared across functions in the same SCC
    V3Cfg::CallEffects m_effects;  // Finalized live-in (m_gen) and must-write (m_kill)
    bool m_hasLiveness = false;  // True if m_effects has been computed
};

struct CallGraphData final {
    std::vector<AstVarRef*> m_directRefs;  // Non-local var refs directly inside funcp
    std::vector<AstCFunc*> m_directCallees;  // Non-DPI callees directly called by funcp
    bool m_directDpiContext = false;  // True if funcp directly calls a context DPI import
};

// Tarjan SCC finder producing SCCs in reverse topological order (callees before callers).
struct TarjanState final {
    const std::unordered_map<const AstCFunc*, CallGraphData>& m_graph;
    std::unordered_map<const AstCFunc*, int> m_index;
    std::unordered_map<const AstCFunc*, int> m_lowlink;
    std::unordered_set<const AstCFunc*> m_onStack;
    std::vector<const AstCFunc*> m_stack;
    std::vector<std::vector<const AstCFunc*>> m_sccs;
    int m_nextIndex = 0;

    explicit TarjanState(const std::unordered_map<const AstCFunc*, CallGraphData>& graph)
        : m_graph{graph} {}

    void strongConnectRecurse(const AstCFunc* funcp) {
        const int idx = m_nextIndex++;
        m_index[funcp] = idx;
        m_lowlink[funcp] = idx;
        m_stack.push_back(funcp);
        m_onStack.emplace(funcp);

        const auto git = m_graph.find(funcp);
        if (git != m_graph.end()) {
            for (const AstCFunc* const calleep : git->second.m_directCallees) {
                if (!m_graph.count(calleep)) continue;
                const auto iit = m_index.find(calleep);
                if (iit == m_index.end()) {
                    strongConnectRecurse(calleep);
                    m_lowlink[funcp] = std::min(m_lowlink[funcp], m_lowlink[calleep]);
                } else if (m_onStack.count(calleep)) {
                    m_lowlink[funcp] = std::min(m_lowlink[funcp], iit->second);
                }
            }
        }

        if (m_lowlink[funcp] == idx) {
            std::vector<const AstCFunc*> scc;
            while (true) {
                const AstCFunc* const wp = m_stack.back();
                m_stack.pop_back();
                m_onStack.erase(wp);
                scc.push_back(wp);
                if (wp == funcp) break;
            }
            m_sccs.push_back(std::move(scc));
        }
    }
};

VarGrains computeFuncMustKill(const CfgGraph& cfg,
                              const std::unordered_map<const CfgBlock*, BlockKillInfo>& blockInfo,
                              const V3Cfg::CallEffectsMap& effects) {
    CfgBlockMap<VarGrains> outKill = cfg.makeBlockMap<VarGrains>();
    std::unordered_set<const CfgBlock*> visited;
    bool cfgChanged = true;
    while (cfgChanged) {
        cfgChanged = false;
        for (const V3GraphVertex& vtx : cfg.vertices()) {
            const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
            VarGrains cur;
            bool hasPred = false;
            if (&bb == &cfg.enter()) {
                hasPred = true;
            } else {
                bb.forEachPredecessor([&](const CfgBlock& pred) {
                    if (!visited.count(&pred)) return;
                    if (!hasPred) {
                        cur = outKill[pred];
                        hasPred = true;
                    } else {
                        intersectGrains(cur, outKill[pred]);
                    }
                });
            }
            if (!hasPred) continue;
            const auto bit = blockInfo.find(&bb);
            if (bit != blockInfo.end()) {
                addGrains(cur, bit->second.m_directDefWr);
                for (const AstCFunc* const calleep : bit->second.m_calls) {
                    const auto eit = effects.find(calleep);
                    if (eit != effects.end() && eit->second.m_kill) {
                        addGrains(cur, *eit->second.m_kill);
                    }
                }
            }
            if (!visited.count(&bb) || !(cur == outKill[bb])) {
                visited.emplace(&bb);
                outKill[bb] = std::move(cur);
                cfgChanged = true;
            }
        }
    }
    return visited.count(&cfg.exit()) ? outKill[cfg.exit()] : VarGrains{};
}

VarGrains cfgLiveInMap(const CfgGraph& cfg, const V3Cfg::CallEffectsMap& effects) {
    VarGrains result;
    for (auto& pair : V3Cfg::liveVarScopes(cfg, {}, &effects, /*skipFuncLocals=*/true)) {
        if (!pair.second.empty()) result.emplace(pair.first, std::move(pair.second));
    }
    return result;
}
}  // namespace

struct RecursiveCallCache::Impl final {
    std::unordered_map<const AstCFunc*, FuncSummary> m_funcs;

    void ensureAnalyzed(AstCFunc* rootp, bool needLiveness) {
        auto existing = m_funcs.find(rootp);
        if (existing != m_funcs.end() && (!needLiveness || existing->second.m_hasLiveness)) {
            return;
        }

        // Collect the uncached reachable subgraph needing analysis.
        std::unordered_map<const AstCFunc*, CallGraphData> graph;
        std::vector<AstCFunc*> worklist{rootp};
        std::unordered_set<const AstCFunc*> queued{rootp};
        while (!worklist.empty()) {
            AstCFunc* const funcp = worklist.back();
            worklist.pop_back();
            const auto fit = m_funcs.find(funcp);
            if (fit != m_funcs.end() && (!needLiveness || fit->second.m_hasLiveness)) continue;

            CallGraphData data;
            std::unordered_set<const AstCFunc*> seenCallees;
            funcp->foreach([&](AstVarRef* refp) {
                if (!refp->varp()->isFuncLocal()) data.m_directRefs.push_back(refp);
            });
            funcp->foreach([&](const AstNodeCCall* callp) {
                AstCFunc* const calleep = callp->funcp();
                if (calleep->dpiImportWrapper()) {
                    if (calleep->dpiContext()) data.m_directDpiContext = true;
                    return;
                }
                if (seenCallees.emplace(calleep).second) {
                    data.m_directCallees.push_back(calleep);
                    if (queued.emplace(calleep).second) worklist.push_back(calleep);
                }
            });
            graph.emplace(funcp, std::move(data));
        }

        // Compute SCCs in reverse topological order (callees before callers).
        TarjanState tarjan{graph};
        for (const auto& pair : graph) {
            if (!tarjan.m_index.count(pair.first)) tarjan.strongConnectRecurse(pair.first);
        }

        for (const std::vector<const AstCFunc*>& scc : tarjan.m_sccs) {
            std::unordered_set<const AstCFunc*> sccSet{scc.begin(), scc.end()};

            // Reuse existing SccSummary when only upgrading liveness.
            std::shared_ptr<SccSummary> sccSummary;
            const auto firstIt = m_funcs.find(scc.front());
            if (firstIt != m_funcs.end() && firstIt->second.m_scc) {
                sccSummary = firstIt->second.m_scc;
            } else {
                sccSummary = std::make_shared<SccSummary>();
                std::unordered_set<AstVarRef*> seenRefs;
                std::unordered_set<const AstCFunc*> seenFuncs;
                std::unordered_set<const SccSummary*> seenChildSccs;
                for (const AstCFunc* const funcp : scc) {
                    if (seenFuncs.emplace(funcp).second) sccSummary->m_funcs.push_back(funcp);
                    const CallGraphData& data = graph.at(funcp);
                    if (data.m_directDpiContext) sccSummary->m_callsDpiContext = true;
                    for (AstVarRef* const refp : data.m_directRefs) {
                        if (seenRefs.emplace(refp).second) sccSummary->m_refs.push_back(refp);
                    }
                    for (const AstCFunc* const calleep : data.m_directCallees) {
                        if (sccSet.count(calleep)) continue;
                        const std::shared_ptr<SccSummary>& childScc = m_funcs.at(calleep).m_scc;
                        if (!seenChildSccs.emplace(childScc.get()).second) continue;
                        if (childScc->m_callsDpiContext) sccSummary->m_callsDpiContext = true;
                        for (AstVarRef* const refp : childScc->m_refs) {
                            if (seenRefs.emplace(refp).second) sccSummary->m_refs.push_back(refp);
                        }
                        for (const AstCFunc* const f : childScc->m_funcs) {
                            if (seenFuncs.emplace(f).second) sccSummary->m_funcs.push_back(f);
                        }
                    }
                }
            }

            if (!needLiveness) {
                for (const AstCFunc* const funcp : scc) {
                    FuncSummary& fs = m_funcs[funcp];
                    fs.m_scc = sccSummary;
                }
                continue;
            }

            // Build CFGs and per-block kill summaries once per function in the SCC.
            std::unordered_map<const AstCFunc*, std::unique_ptr<CfgGraph>> cfgMap;
            std::unordered_map<const AstCFunc*,
                               std::unordered_map<const CfgBlock*, BlockKillInfo>>
                killInfoMap;
            std::unordered_map<const AstCFunc*, std::vector<const AstCFunc*>> callers;
            V3Cfg::CallEffectsMap childEffects;
            VarGrains allWritten;

            for (const AstCFunc* const funcp : scc) {
                const CallGraphData& data = graph.at(funcp);
                for (const AstCFunc* const calleep : data.m_directCallees) {
                    if (sccSet.count(calleep)) {
                        callers[calleep].push_back(funcp);
                    } else {
                        childEffects.emplace(calleep, m_funcs.at(calleep).m_effects);
                        if (const auto& ck = m_funcs.at(calleep).m_effects.m_kill) {
                            addGrains(allWritten, *ck);
                        }
                    }
                }
                if (!funcp->stmtsp()) continue;
                std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(funcp->stmtsp());
                auto& bmap = killInfoMap[funcp];
                for (const V3GraphVertex& vtx : cfgp->vertices()) {
                    const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
                    BlockKillInfo binfo;
                    for (AstNodeStmt* const stmtp : bb.stmtps()) {
                        if (const AstAssign* const ap = VN_CAST(stmtp, Assign)) {
                            addDefWrFromNode(binfo.m_directDefWr, ap->lhsp());
                        } else if (const AstAssignW* const awp = VN_CAST(stmtp, AssignW)) {
                            addDefWrFromNode(binfo.m_directDefWr, awp->lhsp());
                        } else if (const AstSFormat* const sp = VN_CAST(stmtp, SFormat)) {
                            addDefWrFromNode(binfo.m_directDefWr, sp->lhsp());
                        } else if (VN_IS(stmtp, StmtExpr) || VN_IS(stmtp, CAwait)) {
                            AstNodeExpr* const exprp = VN_IS(stmtp, StmtExpr)
                                                           ? VN_AS(stmtp, StmtExpr)->exprp()
                                                           : VN_AS(stmtp, CAwait)->exprp();
                            if (const AstNodeCCall* const callp = VN_CAST(exprp, NodeCCall)) {
                                binfo.m_calls.push_back(callp->funcp());
                                for (AstNodeExpr* const argp : callp->argspList()) {
                                    if (VN_IS(argp, VarRef)) {
                                        addDefWrFromNode(binfo.m_directDefWr, argp);
                                    }
                                }
                            }
                        }
                    }
                    addGrains(allWritten, binfo.m_directDefWr);
                    if (!binfo.m_directDefWr.empty() || !binfo.m_calls.empty()) {
                        bmap.emplace(&bb, std::move(binfo));
                    }
                }
                cfgMap.emplace(funcp, std::move(cfgp));
            }

            // Compute must-write (m_kill) greatest fixed point via worklist when possible.
            V3Cfg::CallEffectsMap effects = childEffects;
            bool anyKill = false;
            if (!allWritten.empty()) {
                auto allWrittenPtr = std::make_shared<const VarGrains>(std::move(allWritten));
                std::vector<const AstCFunc*> wl;
                std::unordered_set<const AstCFunc*> inWl;
                for (const AstCFunc* const funcp : scc) {
                    effects[funcp].m_kill = allWrittenPtr;
                    wl.push_back(funcp);
                    inWl.emplace(funcp);
                }
                while (!wl.empty()) {
                    const AstCFunc* const funcp = wl.back();
                    wl.pop_back();
                    inWl.erase(funcp);
                    const auto cit = cfgMap.find(funcp);
                    VarGrains newKill
                        = cit == cfgMap.end()
                              ? VarGrains{}
                              : computeFuncMustKill(*cit->second, killInfoMap[funcp], effects);
                    const auto& oldKill = effects[funcp].m_kill;
                    const bool changed = oldKill ? !(newKill == *oldKill) : !newKill.empty();
                    if (changed) {
                        effects[funcp].m_kill = newKill.empty()
                                                    ? nullptr
                                                    : std::make_shared<const VarGrains>(
                                                          std::move(newKill));
                        const auto clit = callers.find(funcp);
                        if (clit != callers.end()) {
                            for (const AstCFunc* const callerp : clit->second) {
                                if (inWl.emplace(callerp).second) wl.push_back(callerp);
                            }
                        }
                    }
                }
                for (const AstCFunc* const funcp : scc) {
                    if (effects[funcp].m_kill) {
                        anyKill = true;
                        break;
                    }
                }
            }

            // Compute live-in (m_gen) via V3Cfg::liveVarScopes.
            if (!anyKill) {
                // Fast path: with no must-writes in the SCC, every member shares the union of
                // direct live-ins across the SCC (O(N) CFG runs instead of O(N^2)).
                auto sccLiveIn = std::make_shared<VarGrains>();
                for (const AstCFunc* const funcp : scc) {
                    const auto cit = cfgMap.find(funcp);
                    if (cit == cfgMap.end()) continue;
                    addGrains(*sccLiveIn, cfgLiveInMap(*cit->second, childEffects));
                }
                const auto sharedLive = sccLiveIn->empty() ? nullptr : std::move(sccLiveIn);
                for (const AstCFunc* const funcp : scc) {
                    FuncSummary& fs = m_funcs[funcp];
                    fs.m_scc = sccSummary;
                    fs.m_effects.m_gen = sharedLive;
                    fs.m_effects.m_kill = nullptr;
                    fs.m_hasLiveness = true;
                }
            } else {
                // Worklist least fixed point when some SCC member has non-empty must-write.
                std::vector<const AstCFunc*> wl;
                std::unordered_set<const AstCFunc*> inWl;
                for (const AstCFunc* const funcp : scc) {
                    if (cfgMap.count(funcp)) {
                        wl.push_back(funcp);
                        inWl.emplace(funcp);
                    }
                }
                while (!wl.empty()) {
                    const AstCFunc* const funcp = wl.back();
                    wl.pop_back();
                    inWl.erase(funcp);
                    VarGrains updated = effects[funcp].m_gen ? *effects[funcp].m_gen : VarGrains{};
                    if (addGrains(updated, cfgLiveInMap(*cfgMap.at(funcp), effects))) {
                        effects[funcp].m_gen
                            = std::make_shared<const VarGrains>(std::move(updated));
                        const auto clit = callers.find(funcp);
                        if (clit != callers.end()) {
                            for (const AstCFunc* const callerp : clit->second) {
                                if (inWl.emplace(callerp).second) wl.push_back(callerp);
                            }
                        }
                    }
                }
                for (const AstCFunc* const funcp : scc) {
                    FuncSummary& fs = m_funcs[funcp];
                    fs.m_scc = sccSummary;
                    fs.m_effects = std::move(effects[funcp]);
                    fs.m_hasLiveness = true;
                }
            }
        }
    }
};

RecursiveCallCache::RecursiveCallCache()
    : m_implp{std::make_unique<Impl>()} {}
RecursiveCallCache::~RecursiveCallCache() = default;

bool RecursiveCallCache::collect(const AstNodeProcedure* procp, bool computeSen,
                                 RecursiveCallInfo& out,
                                 std::unordered_set<const AstVarScope*>& senOut) {
    std::unordered_set<AstVarRef*> seenRefs;
    std::unordered_set<const AstCFunc*> seenFuncs;
    std::unordered_set<const SccSummary*> seenSccs;
    std::unordered_set<const AstCFunc*> seenRoots;
    V3Cfg::CallEffectsMap rootEffects;
    procp->foreach([&](const AstNodeCCall* callp) {
        AstCFunc* const funcp = callp->funcp();
        if (!funcp->recursive() || funcp->dpiImportWrapper()) return;
        if (!seenRoots.emplace(funcp).second) return;
        m_implp->ensureAnalyzed(funcp, computeSen);
        const FuncSummary& summary = m_implp->m_funcs.at(funcp);
        if (seenSccs.emplace(summary.m_scc.get()).second) {
            for (AstVarRef* const refp : summary.m_scc->m_refs) {
                if (seenRefs.emplace(refp).second) out.m_refs.push_back(refp);
            }
            for (const AstCFunc* const f : summary.m_scc->m_funcs) {
                if (seenFuncs.emplace(f).second) out.m_funcs.push_back(f);
            }
            if (summary.m_scc->m_callsDpiContext) out.m_callsDpiContext = true;
        }
        if (computeSen) rootEffects.emplace(funcp, summary.m_effects);
    });
    if (!computeSen || seenRoots.empty()) return false;

    const std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(procp->stmtsp());
    for (const auto& pair : V3Cfg::liveVarScopes(*cfgp, {}, &rootEffects)) {
        senOut.emplace(pair.first);
    }
    VarScopeSet forceReadEdgeIgnores;
    collectForceReadEdgeIgnores(procp, forceReadEdgeIgnores, &out.m_refs, &out.m_funcs);
    for (const AstVarScope* const vscp : forceReadEdgeIgnores) senOut.erase(vscp);
    return true;
}

}  // namespace util

}  // namespace V3Sched
