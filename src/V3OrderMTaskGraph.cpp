// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: OrderMTask graph construction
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

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3OrderMTaskGraph.h"

#include "V3Global.h"
#include "V3GraphStream.h"
#include "V3InstrCount.h"
#include "V3Stats.h"

#include <algorithm>
#include <map>
#include <memory>
#include <unordered_map>
#include <unordered_set>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// LogicMTask

uint32_t LogicMTask::s_nextId = 1;  // Start at 1, for historic reasons

LogicMTask::LogicMTask(OrderMTaskGraph& graph, OrderMoveVertex* mVtxp)
    : V3GraphVertex{&graph} {
    UASSERT(s_nextId < 0xFFFFFFFFUL, "Too many LogicMTask instances");
    if (mVtxp) addVertex(mVtxp);
}

void LogicMTask::addVertex(OrderMoveVertex* mVtxp) {
    m_mVertices.linkBack(mVtxp);
    if (const OrderLogicVertex* const olvp = mVtxp->logicp()) {
        m_cost += V3InstrCount::count(olvp->nodep(), true);
    }
}

//######################################################################
// OrderMTaskGraph

OrderMTaskGraph::OrderMTaskGraph(OrderMoveGraph& moveGraph)
    : m_moveGraph{moveGraph}
    , m_entryp{new LogicMTask{*this, nullptr}}
    , m_exitp{new LogicMTask{*this, nullptr}}
    , m_slowAsserts{v3Global.opt.debugPartition()} {}

bool OrderMTaskGraph::pathExistsImpl(LogicMTask* fromp, LogicMTask* top,
                                     const MTaskEdge* excludedEdgep) {
    UDEBUGONLY(UASSERT_OBJ(fromp->m_generation != m_currentGeneration, fromp,
                           "Should not visit an MTask twice in the same search"););
    // Mark visited.
    fromp->m_generation = m_currentGeneration;

    // Base case: we found a path.
    if (fromp == top) return true;

    // Base case: fromp is too late, cannot possibly be a prereq for top.
    if (fromp->cpExclusive<GraphWay::REVERSE>() < top->cpInclusive<GraphWay::REVERSE>()) {
        return false;
    }
    if (fromp->cpInclusive<GraphWay::FORWARD>() > top->cpExclusive<GraphWay::FORWARD>()) {
        return false;
    }

    // Recursively look for a path
    for (const V3GraphEdge& follow : fromp->outEdges()) {
        if (&follow == excludedEdgep) continue;
        LogicMTask* const nextp = static_cast<LogicMTask*>(follow.top());
        // Don't visit the same MTask twice in the same search.
        if (nextp->m_generation == m_currentGeneration) continue;
        if (pathExistsImpl(nextp, top, nullptr)) return true;
    }
    return false;
}

template <GraphWay::en N_Way>
void OrderMTaskGraph::propagatePush(LogicMTask* mtaskp) {
    constexpr GraphWay way{N_Way};
    constexpr GraphWay inv{way.invert()};
    const uint64_t inclusiveCp = mtaskp->cpInclusive<way>();

    for (V3GraphEdge& graphEdge : mtaskp->edges<way>()) {
        MTaskEdge& edge = static_cast<MTaskEdge&>(graphEdge);

        LogicMTask* const relativep = edge.furtherMTaskp<N_Way>();
        EdgeHeap::Node& edgeHeapNode = edge.m_edgeHeapNode[inv];
        if (inclusiveCp > edgeHeapNode.key().m_cp) {
            relativep->m_edgeHeap[inv].increaseKey(&edgeHeapNode, inclusiveCp);
        }

        const uint64_t relativeCp = relativep->cpExclusive<way>();

        if (relativeCp >= inclusiveCp) continue;

        // relativep's critical path is out of step with its longest !wayward edge.
        // Schedule that to be resolved.
        const uint64_t increment = inclusiveCp - relativeCp;

        PropagatePendingHeap::Node*& pendingNodepRef = relativep->m_propagateHeapNodep;
        if (PropagatePendingHeap::Node* const nodep = pendingNodepRef) {
            // Already in heap. Increase the increment if needed.
            if (increment > nodep->key().m_increment) {
                m_pendingHeap.increaseKey(nodep, increment);
            }
            continue;
        }

        // Add to heap
        PropagatePendingHeap::Node* const nodep = m_pendingNodePool.alloc();
        pendingNodepRef = nodep;
        m_pendingHeap.insert(nodep, {increment, relativep->id(), relativep});
    }
}

template <GraphWay::en N_Way>
void OrderMTaskGraph::propagateResolve() {
    constexpr GraphWay way{N_Way};
    constexpr GraphWay inv{way.invert()};

    // Each pending MTask is keyed on how much its critical path will grow by. Resolving them in
    // decreasing order of that growth means each MTask needs resolving only once: the growth of a
    // wayward MTask is never larger than the growth of the MTask it was pushed from, so once an
    // MTask has been resolved, no larger growth can be pushed onto it later.
    while (!m_pendingHeap.empty()) {
        // Pop max element from heap
        PropagatePendingHeap::Node* const maxp = m_pendingHeap.max();
        m_pendingHeap.remove(maxp);
        // Pick up values
        LogicMTask* const mtaskp = maxp->key().m_mtaskp;
        const uint64_t cpGrowBy = maxp->key().m_increment;
        // Confirm that we only set each node's CP once. That's an important property of this
        // algorithm, which allows it to be far faster than a recursive one.
        UASSERT_OBJ(mtaskp->m_generation != m_currentGeneration, mtaskp, "Set CP on node twice");
        mtaskp->m_generation = m_currentGeneration;
        // Free the heap node, we are done with it
        m_pendingNodePool.free(maxp);
        mtaskp->m_propagateHeapNodep = nullptr;
        // Update the critical path of mtaskp, that was out-of-date with respect to its edges
        uint64_t& cpRef = mtaskp->m_cpExclusive[way];
        const uint64_t newCp = cpRef + cpGrowBy;
        // Check that CP matches that of the longest edge wayward of mtaskp.
        if (VL_UNLIKELY(m_slowAsserts)) {
            const uint64_t edgeCp = mtaskp->m_edgeHeap[inv].max()->key().m_cp;
            UASSERT_OBJ(edgeCp == newCp, mtaskp, "CP doesn't match longest wayward edge");
        }
        cpRef = newCp;
        propagatePush<N_Way>(mtaskp);
    }
}

uint64_t OrderMTaskGraph::totalCost() const {
    uint64_t cost = 0;
    for (const V3GraphVertex& vtx : vertices()) cost += static_cast<const LogicMTask&>(vtx).cost();
    return cost;
}

void OrderMTaskGraph::addEdge(LogicMTask* fromp, LogicMTask* top) {
    UASSERT_OBJ(fromp != top, fromp, "Should not create self-edges");
    UDEBUGONLY(UASSERT_OBJ(!fromp->hasEdgeTo(top), fromp, "Should not create redundant edges"););

    // Create the edge. This inserts it into the edge heap of both endpoints with the correct
    // critical path keys, as the critical paths of the endpoints are still unchanged here.
    new MTaskEdge{this, fromp, top};

    // The path through the new edge might be longer than the current critical path of its
    // endpoints, in which case the critical paths need updating. Note each endpoint is the seed of
    // one propagation, and is updated by the other: the inclusive critical paths of the endpoints
    // themselves did not change (a new out-edge cannot lengthen a path into 'fromp', nor a new
    // in-edge a path out of 'top'), so it is the new relative of each seed whose critical path
    // might need to grow. That is, 'top' is updated wayward of 'fromp' below, and vice versa,
    // together with the relatives of each, transitively.
    //
    // The guards below are an asymptotic optimization. The graph is consistent apart from the new
    // edge, so the new relative is the only relative of either seed that can have a stale critical
    // path, and if it does not need updating the propagation does nothing. It would however still
    // walk all edges of the seed to discover that, which is expensive for a high degree seed.
    if (fromp->cpInclusive<GraphWay::FORWARD>() > top->cpExclusive<GraphWay::FORWARD>()) {
        propagate<GraphWay::FORWARD>(fromp);
    }
    if (top->cpInclusive<GraphWay::REVERSE>() > fromp->cpExclusive<GraphWay::REVERSE>()) {
        propagate<GraphWay::REVERSE>(top);
    }
}

void OrderMTaskGraph::mergeMTasks(LogicMTask* recipientp, LogicMTask* donorp) {
    UASSERT_OBJ(recipientp != donorp, recipientp, "Should not merge an MTask with itself");
    UASSERT_OBJ(recipientp->canMergeWith(donorp), recipientp, "Merging different fixed threads");
    if (recipientp->fixedThread() < 0) recipientp->fixedThread(donorp->fixedThread());

    // Note we redirect the edges before updating the cost and critical paths of the recipient,
    // which means the redirected edges are inserted into the edge heaps of the relatives using the
    // pre-merge values of the recipient. The critical path propagation below then brings all of
    // them up to date. This works because the keys in the edge heaps only ever need increasing:
    // the inclusive critical path of the merged MTask is at least the inclusive critical path of
    // either of the two MTasks it is made of, in both directions.

    // Process outgoing edges of donor
    while (MTaskEdge* const edgep = static_cast<MTaskEdge*>(donorp->outEdges().frontp())) {
        LogicMTask* const relativep = edgep->toMTaskp();

        relativep->removeRelativeEdge<GraphWay::REVERSE>(edgep);

        if (relativep == recipientp || recipientp->hasEdgeTo(relativep)) {
            // This is either the edge connecting the two MTasks, which becomes internal to the
            // merged MTask, or is parallel with an existing edge of the recipient. Drop it.
            VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
        } else {
            // No existing edge between recipient and relative of donor.
            // Redirect the edge from donor -> relative to recipient -> relative.
            edgep->relinkFromp(recipientp);
            recipientp->addDependent(relativep);
            recipientp->stealRelativeEdge<GraphWay::FORWARD>(edgep);
            relativep->addRelativeEdge<GraphWay::REVERSE>(edgep);
        }
    }

    // Process incoming edges of donor
    while (MTaskEdge* const edgep = static_cast<MTaskEdge*>(donorp->inEdges().frontp())) {
        LogicMTask* const relativep = edgep->fromMTaskp();

        relativep->removeDependent(donorp);
        relativep->removeRelativeEdge<GraphWay::FORWARD>(edgep);

        if (relativep == recipientp || relativep->hasEdgeTo(recipientp)) {
            // This is either the edge connecting the two MTasks, which becomes internal to the
            // merged MTask, or is parallel with an existing edge of the recipient. Drop it.
            VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
        } else {
            // No existing edge between recipient and relative of donor.
            // Redirect the edge from relative -> donor to relative -> recipient.
            edgep->relinkTop(recipientp);
            relativep->addDependent(recipientp);
            relativep->addRelativeEdge<GraphWay::FORWARD>(edgep);
            recipientp->stealRelativeEdge<GraphWay::REVERSE>(edgep);
        }
    }

    // Move the contents of the donor into the recipient, update its cost
    recipientp->m_mVertices.splice(recipientp->m_mVertices.end(), donorp->m_mVertices);
    recipientp->m_cost += donorp->m_cost;

    // The recipient now holds all edges of the merged MTask, and the critical paths of all its
    // relatives are still up to date, so the critical paths implied by its edges are the critical
    // paths of the merged MTask.
    const uint64_t newCpFwd = recipientp->cpExclusiveFromEdges<GraphWay::FORWARD>();
    const uint64_t newCpRev = recipientp->cpExclusiveFromEdges<GraphWay::REVERSE>();

    // Set the new critical paths, then propagate the increases to the relatives. Note this also
    // brings the keys of all edges of the merged MTask up to date in the relatives' edge heaps.
    recipientp->cpExclusive<GraphWay::FORWARD>(newCpFwd);
    propagate<GraphWay::FORWARD>(recipientp);
    recipientp->cpExclusive<GraphWay::REVERSE>(newCpRev);
    propagate<GraphWay::REVERSE>(recipientp);

    // Remove the donor from the graph
    VL_DO_DANGLING(donorp->unlinkDelete(this), donorp);
}

void OrderMTaskGraph::removeTransitiveEdges() {
    // Removing a transitive edge cannot change any critical path, so none need updating here.
    // Only the edge heaps and the dependent sets need maintaining.
    for (V3GraphVertex& vtx : vertices()) {
        for (V3GraphEdge* const graphEdgep : vtx.outEdges().unlinkable()) {
            MTaskEdge* const edgep = static_cast<MTaskEdge*>(graphEdgep);
            LogicMTask* const fromp = edgep->fromMTaskp();
            LogicMTask* const top = edgep->toMTaskp();
            // If the MTasks are also connected by some other path, then this is a transitive edge
            if (!pathExists(fromp, top, edgep)) continue;
            // Maintain the additional data structures of the OrderMTaskGraph
            fromp->removeDependent(top);
            fromp->removeRelativeEdge<GraphWay::FORWARD>(edgep);
            top->removeRelativeEdge<GraphWay::REVERSE>(edgep);
            VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
        }
    }
    // Confirm the above left the maintained state consistent
    validate();
}

void OrderMTaskGraph::removeEmptyMTasks() {
    // This transform preserves the critical paths as it connects every predecessor of the
    // removed MTask to every successor, and the removed MTask itself has zero cost.
    for (V3GraphVertex* const vtxp : vertices().unlinkable()) {
        LogicMTask* const mtaskp = static_cast<LogicMTask*>(vtxp);

        // Keep the entry and exit vertices.
        if (mtaskp == m_entryp || mtaskp == m_exitp) continue;

        // Keep any MTask that holds logic
        bool empty = true;
        for (const OrderMoveVertex& mVtx : mtaskp->vertexList()) {
            if (mVtx.logicp()) {
                empty = false;
                break;
            }
        }
        if (!empty) continue;

        // The MTask holding no logic should have zero cost
        UASSERT_OBJ(!mtaskp->cost(), mtaskp, "MTask holding no logic should have 0 cost");

        // Connect each predecessor directly to each successor.
        for (V3GraphEdge& inEdge : mtaskp->inEdges()) {
            LogicMTask* const fromp = static_cast<MTaskEdge&>(inEdge).fromMTaskp();
            for (V3GraphEdge& outEdge : mtaskp->outEdges()) {
                LogicMTask* const top = static_cast<MTaskEdge&>(outEdge).toMTaskp();
                if (!fromp->hasEdgeTo(top)) addEdge(fromp, top);
            }
        }

        // Remove incoming edges of 'mtaskp'
        while (MTaskEdge* const edgep = static_cast<MTaskEdge*>(mtaskp->inEdges().frontp())) {
            LogicMTask* const relativep = edgep->fromMTaskp();
            relativep->removeDependent(mtaskp);
            relativep->removeRelativeEdge<GraphWay::FORWARD>(edgep);
            VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
        }
        // Remove outgoing edges of 'mtaskp'
        while (MTaskEdge* const edgep = static_cast<MTaskEdge*>(mtaskp->outEdges().frontp())) {
            LogicMTask* const relativep = edgep->toMTaskp();
            relativep->removeRelativeEdge<GraphWay::REVERSE>(edgep);
            VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
        }
        // Delete the empty MTask
        VL_DO_DANGLING(mtaskp->unlinkDelete(this), mtaskp);
    }
    // Confirm the above left the maintained state consistent
    validate();
}

// Check the critical paths in the given direction, and the critical paths cached in the edge heaps
// in the opposite direction, against those implied by the edges. Note this deliberately iterates
// the edge lists, rather than consulting the edge heaps, so the heaps are validated, not trusted.
template <GraphWay::en N_Way>
void OrderMTaskGraph::validateWay() const {
    constexpr GraphWay way{N_Way};
    constexpr GraphWay inv = way.invert();
    for (const V3GraphVertex& vtx : vertices()) {
        const LogicMTask& mtask = *vtx.as<LogicMTask>();
        uint64_t cpCost = 0;
        std::unordered_set<const V3GraphVertex*> relatives;
        for (const V3GraphEdge& graphEdge : mtask.edges<inv>()) {
            const MTaskEdge& edge = *graphEdge.as<MTaskEdge>();
            const LogicMTask& relative = *(edge.furtherp<inv>()->template as<LogicMTask>());
            // Run a few asserts on the graph, while we are iterating through...
            UASSERT_OBJ(edge.weight() != 0, &mtask, "Should be no cut edges in MTask graph");
            UASSERT_OBJ(&relative != &mtask, &mtask, "Should be no self edges in MTask graph");
            const bool first = relatives.insert(&relative).second;
            UASSERT_OBJ(first, &mtask, "Should be no redundant edges in MTask graph");
            const uint64_t inclusiveCp = relative.cpInclusive<way>();
            // The critical path cached in the edge heap must match that of the relative
            UASSERT_OBJ(edge.cachedCp(inv) == inclusiveCp, &mtask,
                        "Cached critical path does not match the relative");
            // As must the ID it is keyed on, which breaks ties between equal critical paths
            UASSERT_OBJ(edge.cachedId(inv) == relative.id(), &mtask,
                        "Cached ID does not match the relative");
            cpCost = std::max(cpCost, inclusiveCp);
        }
        const uint64_t cp = mtask.cpExclusive<way>();
        UASSERT_OBJ(cp == cpCost, &mtask, "Critical path does not match the edges");
        // The edge heap must yield the same, that is: it must return the largest of its keys
        UASSERT_OBJ(mtask.cpExclusiveFromEdges<N_Way>() == cpCost, &mtask,
                    "Edge heap maximum does not match the edges");
    }
}

void OrderMTaskGraph::validate() const {
    if (!m_slowAsserts) return;

    validateWay<GraphWay::FORWARD>();
    validateWay<GraphWay::REVERSE>();

    // Check the dependents set of each MTask agrees with its out-edges
    for (const V3GraphVertex& vtx : vertices()) {
        const LogicMTask& mtask = *vtx.as<LogicMTask>();
        size_t nDependents = 0;
        for (const V3GraphEdge& graphEdge : mtask.outEdges()) {
            LogicMTask* const top = graphEdge.as<MTaskEdge>()->toMTaskp();
            UASSERT_OBJ(mtask.hasEdgeTo(top), &mtask, "Dependent missing from the dependents set");
            ++nDependents;
        }
        UASSERT_OBJ(mtask.m_dependents.size() == nDependents, &mtask,
                    "Stale entry in the dependents set");
    }
}

//######################################################################
// OrderMTaskGraphBuilder

class OrderMTaskGraphBuilder final {
    // NODE STATE
    // AstNode::user1()    Used by V3InstrCount::count within LogicMTask::addVertex only
    // AstScope::user3p()  Cached group of Scope, see scopeGroup. Claimed in threadsGroupParts
    // AstScope::user4()   Cost of logic in or below Scope. Claimed in threadsGroupParts
    const VNUser1InUse m_user1InUse;

    // TYPES
    struct Part final {
        const AstScope* groupp;  // The Scope forming the group
        uint32_t depth;  // The depth of the vertex
        bool operator<(const Part& other) const {
            if (groupp != other.groupp) return groupp < other.groupp;
            return depth < other.depth;
        }
    };

    // MEMBERS
    OrderMTaskGraph& m_mtaskGraph;  // Output OrderMTaskGraph
    uint64_t m_threadCost = 0;  // Cost of all logic divided by the number of threads

    // METHODS

    // The scope of the group the logic in the given scope belongs to, or the top scope if none
    AstScope* scopeGroup(AstScope* scopep) {
        // Result is cached in user3p
        if (!scopep->user3p()) {
            scopep->user3p([&]() {
                // The top scope does not form a group, instances of marked modules always do
                if (scopep->isTop() || scopep->modp()->threadsGroup()) return scopep;
                AstScope* const groupp = scopeGroup(scopep->aboveScopep());
                if (!groupp->isTop()) return groupp;
                // Not in a group. Forms a group itself if no more than the share of one thread.
                // The logic in a library stub is not in this model, so its cost is not known.
                if (!v3Global.opt.threadsCoarsen() || scopep->modp()->verilatorLib())
                    return groupp;
                return scopep->user4() <= m_threadCost ? scopep : groupp;
            }());
        }
        return VN_AS(scopep->user3p(), Scope);
    }

    // The group of a move vertex, if any.
    const AstScope* groupOf(const OrderMoveVertex* mVtxp) {
        // Logic vertex belongs to the group of its scope
        if (const OrderLogicVertex* const lVtxp = mVtxp->logicp()) {
            const AstScope* const groupp = scopeGroup(lVtxp->scopep());
            return groupp->isTop() ? nullptr : groupp;
        }

        // Variable vertex belongs to the group of its predecessors, if they
        // all agree. There is always at least one, as OrderMoveGraph only
        // creates a var vertex if reachable from logic.
        const AstScope* const groupp
            = groupOf(mVtxp->inEdges().frontp()->fromp()->as<OrderMoveVertex>());
        for (const V3GraphEdge& edge : mVtxp->inEdges()) {
            if (groupOf(edge.fromp()->as<OrderMoveVertex>()) != groupp) return nullptr;
        }
        return groupp;
    }

    // Decide which move vertices start out in the same MTask, so the
    // partitioner keeps the logic of each group together.
    //
    // A group is an instance of a module marked threads_group, or a small
    // instance, with no more logic than the share of one thread. Splitting a
    // small instance gains little parallelism, but V3Combine can only share the
    // code of repeated instances if they are all partitioned the same way.
    //
    // A logic vertex belongs to the nearest enclosing marked instance, or else
    // to the outermost enclosing small instance, and a variable vertex to the
    // group of its predecessors, if they all agree. Other vertices are in no
    // group.
    //
    // Making a whole group one MTask could create a cycle, through a path that
    // leaves the group and comes back, so groups need to be split into 'parts'.
    //
    // A path in the graph 'visits' a group when it enters the group from
    // outside the group. Starting in the group is not a visit.
    //
    // Define 'depth' of a vertex as the largest number of group visits on
    // any path to that vertex. This can be computed in topological order.
    //
    // A 'part' is then the vertices of one group at the same depth. Vertices
    // in the same part will start as a single MTask.
    //
    // The resulting MTasks (parts contracted into a single MTask, plus
    // vertices in no group as their own MTasks) form a DAG. The original
    // graph is acyclic, so a cycle could only appear by contracting a part
    // into one MTask, with the cycle leaving the part and entering it again.
    // The depth never goes down along an edge, and goes up on entering a part.
    // As all vertices of a part have the same depth, closing the cycle
    // would require the depth to decrease, which never happens.
    //
    // For example, with each vertex annotated with (group, depth),
    // where '-' is no group:
    //
    //   i (-,0) ---------+
    //                    v
    //   a (G,0) -------> c (G,1)         b (G,1) -------> d (G,1)
    //   |                                ^                ^
    //   +--------------> t (-,0) --------+                |
    //                    |                                |
    //                    +--------------------------------+
    //
    // a starts at depth 0, while i -> c and t -> b each visit G, so c, b and d
    // are at depth 1, and G is split into the parts {a} and {b, c, d}. Keeping
    // a separate lets it run without waiting for i.
    // As one MTask, G would form a cycle with t.
    //
    // This is still conservative and might break a group into more parts than
    // needed, but is cheap to compute.
    //
    // Returns the group and depth of each vertex. The group is nullptr for
    // vertices not in a group. For vertices in a group the pair (group, depth)
    // identifies the 'part' they belong to.
    std::unordered_map<const OrderMoveVertex*, Part> threadsGroupParts() {
        std::unordered_map<const OrderMoveVertex*, Part> vtx2Part;
        const VNUser3InUse user3InUse;
        const VNUser4InUse user4InUse;
        // Compute the cost of each scope
        uint64_t totalCost = 0;
        for (const V3GraphVertex& vtx : m_mtaskGraph.moveGraph().vertices()) {
            const OrderLogicVertex* const lVtxp = vtx.as<OrderMoveVertex>()->logicp();
            if (!lVtxp) continue;
            const uint64_t cost = V3InstrCount::count(lVtxp->nodep(), false);
            totalCost += cost;
            for (AstScope* scopep = lVtxp->scopep(); scopep; scopep = scopep->aboveScopep()) {
                scopep->user4Inc(cost);
            }
        }
        m_threadCost = totalCost / v3Global.opt.threads();
        // Find the group and depth of each vertex, in dependency order
        GraphStreamUnordered stream{&m_mtaskGraph.moveGraph()};
        while (const V3GraphVertex* const vtxp = stream.nextp()) {
            const OrderMoveVertex* const mVtxp = vtxp->as<OrderMoveVertex>();
            const AstScope* const groupp = groupOf(mVtxp);
            // Compute the depth of this vertex (largest number of group visits
            // along any path leading to this vertex, see comment above).
            uint32_t depth = 0;
            if (!groupp) {
                // Vertex not in a group, so a group visit does not start here.
                // Its depth is the max of its predecessors.
                for (const V3GraphEdge& edge : vtxp->inEdges()) {
                    const Part& from = vtx2Part.at(edge.fromp()->as<OrderMoveVertex>());
                    depth = std::max(depth, from.depth);
                }
            } else {
                // Vertex is in a group. The depth is the highest of:
                // - 0 (path starts in the group, which is not a visit)
                // - the depth of predecessors in the same group (within same visit)
                // - depth + 1 of predecessors not in same group (visit enter group)
                for (const V3GraphEdge& edge : vtxp->inEdges()) {
                    const Part& from = vtx2Part.at(edge.fromp()->as<OrderMoveVertex>());
                    if (from.groupp != groupp) {
                        // Edge enters from different/no group, increase visit count
                        depth = std::max(depth, from.depth + 1);
                    } else {
                        // Edge is within same group, does not increase visit count
                        depth = std::max(depth, from.depth);
                    }
                }
            }
            vtx2Part.emplace(mVtxp, Part{groupp, depth});
        }
        return vtx2Part;
    }

    // Predicate function to determine what OrderMoveVertex to bypass when constructing the MTask
    // graph. The OrderMoveGraph is a bipartite graph of:
    // - 1. OrderMoveVertex instances containing logic via OrderLogicVertex
    //      (OrderMoveVertex::logicp() != nullptr)
    // - 2. OrderMoveVertex instances containing an (OrderVarVertex, domain) pair
    // The goal is to order the logic vertices. The second type of variable/domain vertices only
    // carry dependencies and are eventually discarded. In order to reduce the working set size,
    // we 'bypass' and not create LogicMTask vertices for some variable vertices, and instead add
    // the transitive dependencies directly, but only if adding the transitive edges directly does
    // not require more dependency edges than keeping the intermediate vertex. That is, we bypass a
    // variable vertex if fanIn * fanOut <= fanIn + fanOut. This is true if fanIn or fanOut are 1,
    // or if they are both 2. This can significantly reduce the initial size of OrderMTaskGraph.
    static bool bypassOk(OrderMoveVertex* mvtxp) {
        // Need to keep all logic vertices
        if (mvtxp->logicp()) return false;
        // Count fan-in, up to 3
        unsigned fanIn = 0;
        auto& inEdges = mvtxp->inEdges();
        for (auto it = inEdges.begin(); it != inEdges.end(); ++it) {
            if (++fanIn == 3) break;
        }
        // If fanIn no more than one, bypass
        if (fanIn <= 1) return true;
        // Count fan-out, up to 3
        unsigned fanOut = 0;
        auto& outEdges = mvtxp->outEdges();
        for (auto it = outEdges.begin(); it != outEdges.end(); ++it) {
            if (++fanOut == 3) break;
        }
        // If fan-out no more than one, bypass
        if (fanOut <= 1) return true;
        // They can only be (2, 2), (2, 3), (3, 2), (3, 3) at this point, bypass if (2, 2)
        return fanIn + fanOut == 4;
    }

    // Add an edge to the graph, if there is not already an edge between the two vertices, and
    // they are not the same, which happens within a part.
    void addEdge(LogicMTask* srcp, LogicMTask* dstp) {
        if (srcp == dstp || srcp->hasEdgeTo(dstp)) return;  // Don't create redundant edges.
        m_mtaskGraph.addEdge(srcp, dstp);
    }

    // CONSTRUCTORS
    explicit OrderMTaskGraphBuilder(OrderMTaskGraph& mtaskGraph)
        : m_mtaskGraph{mtaskGraph} {

        // Create the LogicMTasks for each OrderMoveVertex, or each part of a group
        const std::unordered_map<const OrderMoveVertex*, Part> vtx2Part = threadsGroupParts();
        std::map<Part, LogicMTask*> partMTasks;
        size_t placedParts = 0;
        for (V3GraphVertex& vtx : mtaskGraph.moveGraph().vertices()) {
            OrderMoveVertex& mVtx = static_cast<OrderMoveVertex&>(vtx);

            // If the vertex is in a group, add it to the single LogicMTask of its part
            const Part part = vtx2Part.at(&mVtx);
            if (part.groupp) {
                LogicMTask*& mtaskp = partMTasks[part];
                if (!mtaskp) {
                    mtaskp = new LogicMTask{mtaskGraph, nullptr};
                    // Worker 0 is the thread calling eval, the scheduler's last thread
                    const int worker = part.groupp->threadsGroupWorker();
                    if (worker >= 0) {
                        mtaskp->fixedThread(worker ? worker - 1 : v3Global.opt.threads() - 1);
                        ++placedParts;
                    }
                }
                mtaskp->addVertex(&mVtx);
                mVtx.userp(mtaskp);
                continue;
            }

            if (bypassOk(&mVtx)) {
                mVtx.userp(nullptr);  // Set to nullptr to mark as bypassed
            } else {
                mVtx.userp(new LogicMTask{mtaskGraph, &mVtx});  // Create vertex and set userp
            }
        }
        V3Stats::addStatSum("MTask graph, threads_group parts", partMTasks.size());
        V3Stats::addStatSum("MTask graph, threads_group placed parts", placedParts);

        LogicMTask& entry = *mtaskGraph.entryp();
        LogicMTask& exit = *mtaskGraph.exitp();

        // Create the MTask dependency edges based on the OrderMoveGraph dependencies
        for (V3GraphVertex& vtx : mtaskGraph.moveGraph().vertices()) {
            LogicMTask* const mtaskp = static_cast<LogicMTask*>(vtx.userp());
            if (!mtaskp) continue;  // Bypassed

            // Iterate downstream direct dependents
            for (const V3GraphEdge& dEdge : vtx.outEdges()) {
                V3GraphVertex* const top = dEdge.top();

                // If the opposite end of the edge is not a bypassed vertex, add direct dependency
                if (LogicMTask* const otherp = static_cast<LogicMTask*>(top->userp())) {
                    addEdge(mtaskp, otherp);
                    continue;
                }

                // The opposite end of the edge is a bypassed vertex, add transitive dependencies
                for (const V3GraphEdge& tEdge : top->outEdges()) {
                    LogicMTask* const transp = static_cast<LogicMTask*>(tEdge.top()->userp());
                    // The Move graph is bipartite (logic <-> var), and logic is never
                    // bypassed, hence 'transp' must be non-nullptr.
                    UASSERT_OBJ(transp, &vtx, "This cannot be a bypassed vertex");
                    addEdge(mtaskp, transp);
                }
            }
        }

        // Create Dependencies to/from the entry/exit vertices, so all vertices are
        // reachable from the entry point and flow to the exit point.
        for (V3GraphVertex& vtx : mtaskGraph.vertices()) {
            LogicMTask& mtask = static_cast<LogicMTask&>(vtx);
            if (VL_UNLIKELY((&mtask == &entry) || (&mtask == &exit))) continue;
            // Add the entry/exit edges if not otherwise connected
            if (mtask.inEmpty()) addEdge(&entry, &mtask);
            if (mtask.outEmpty()) addEdge(&mtask, &exit);
        }
    }
    ~OrderMTaskGraphBuilder() = default;
    VL_UNCOPYABLE(OrderMTaskGraphBuilder);
    VL_UNMOVABLE(OrderMTaskGraphBuilder);

public:
    static void apply(OrderMTaskGraph& mtaskGraph) { OrderMTaskGraphBuilder{mtaskGraph}; }
};

std::unique_ptr<OrderMTaskGraph> OrderMTaskGraph::build(OrderMoveGraph& moveGraph) {
    std::unique_ptr<OrderMTaskGraph> resp{new OrderMTaskGraph{moveGraph}};
    OrderMTaskGraphBuilder::apply(*resp);
    resp->validate();
    return resp;
}
