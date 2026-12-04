// -*- mode: C++; c-file-style: "cc-mode" -*-
//=============================================================================
//
// Code available from: https://verilator.org
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2012-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//=============================================================================
///
/// \file
/// \brief Verilated thread pool implementation code
///
/// This file must be compiled and linked against all Verilated objects
/// that use --threads.
///
/// Use "verilator --threads" to add this to the Makefile for the linker.
///
//=============================================================================

#include "verilatedos.h"

#include "verilated_threads.h"

#include <algorithm>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>

#ifdef __FreeBSD__
#include <pthread_np.h>
#endif

//=============================================================================
// Globals

// Internal note: Globals may multi-construct, see verilated.cpp top.

std::atomic<uint64_t> VlThreadProgress::s_yields;

//=============================================================================
// VlWorkerThread

VlWorkerThread::VlWorkerThread(VerilatedContext* contextp)
    : m_ready_size{0}
    , m_contextp{contextp} {
#ifdef VL_USE_PTHREADS
    // Init attributes
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    // Attempt to use the same stack size as the current (main) thread if possible
    const size_t stacksize = pthread_get_stacksize_np(pthread_self());
    if (!stacksize || pthread_attr_setstacksize(&attr, stacksize)) {
        // Fall back on default atributes if failed to get/set stack size
        pthread_attr_destroy(&attr);
        pthread_attr_init(&attr);
    }
    // Create thread
    if (pthread_create(&m_pthread, &attr, &VlWorkerThread::start, this)) {
        std::cerr << "pthread_create failed" << std::endl;
        std::abort();
    }
    // Destroy attributes
    pthread_attr_destroy(&attr);
#else
    m_cthread = std::thread(start, this);
#endif
}

VlWorkerThread::~VlWorkerThread() {
    shutdown();
    // The thread should exit; join it.
#ifdef VL_USE_PTHREADS
    pthread_join(m_pthread, nullptr);
#else
    m_cthread.join();
#endif
}

static void shutdownTask(void*) {  // LCOV_EXCL_LINE
    // Deliberately empty, we use the address of this function as a magic number
}

void VlWorkerThread::shutdown() { addTask(shutdownTask, nullptr); }

void VlWorkerThread::wait() {
    // Enqueue a task that sets this flag. Execution is in-order so this ensures completion.
    std::atomic<bool> flag{false};
    addTask([](void* flagp) { static_cast<std::atomic<bool>*>(flagp)->store(true); }, &flag);
    // Spin wait
    for (unsigned i = 0; i < VL_LOCK_SPINS; ++i) {
        if (flag.load()) return;
        VL_CPU_RELAX();
    }
    // Yield wait
    while (!flag.load()) std::this_thread::yield();
}

void VlWorkerThread::main() {
    // One work item
    ExecRec work;
    // Wait for the first task without spinning, in case the thread is never actually used.
    dequeWork</* SpinWait: */ false>(&work);
    // Initialize thread_locals once the thread is used. Receiving the task synchronizes with
    // the thread that added it, and a thread that is never used must not touch the context,
    // which may already be destructing when the shutdown task arrives.
    if (work.m_fnp != shutdownTask) Verilated::threadContextp(m_contextp);
    // Loop until shutdown task is received
    while (VL_UNLIKELY(work.m_fnp != shutdownTask)) {
        work.m_fnp(work.m_selfp);
        // Wait for next task with spinning.
        dequeWork</* SpinWait: */ true>(&work);
    }
}

void* VlWorkerThread::start(void* argp) {
    reinterpret_cast<VlWorkerThread*>(argp)->main();
    return nullptr;
}

//=============================================================================
// VlThreadPool

VlThreadPool::VlThreadPool(VerilatedContext* contextp, unsigned nThreads)
    : m_contextp{contextp} {
    for (unsigned i = 0; i < nThreads; ++i) {
        m_workers.push_back(new VlWorkerThread{contextp});
        m_unassignedWorkers.push(i);
    }
    m_numaStatus = numaAssign(contextp);
}

VlThreadPool::~VlThreadPool() {
    // Each ~WorkerThread will wait for its thread to exit.
    for (auto& i : m_workers) delete i;
    for (VlWorkerThread* const workerp : m_idleWorkers) delete workerp;
}

VlWorkerThread* VlThreadPool::acquireWorker() VL_MT_SAFE_EXCLUDES(m_mutex) {
    {
        const VerilatedLockGuard lock{m_mutex};
        if (!m_idleWorkers.empty()) {
            VlWorkerThread* const workerp = m_idleWorkers.back();
            m_idleWorkers.pop_back();
            return workerp;
        }
    }
    return new VlWorkerThread{m_contextp};
}

void VlThreadPool::releaseWorker(VlWorkerThread* workerp) VL_MT_SAFE_EXCLUDES(m_mutex) {
    const VerilatedLockGuard lock{m_mutex};
    m_idleWorkers.push_back(workerp);
}

std::string VlThreadPool::numaAssign(VerilatedContext* contextp) {
#if defined(__linux) || defined(CPU_ZERO) || defined(VL_CPPCHECK)  // Linux-like pthreads
    if (contextp && !contextp->useNumaAssign()) { return "NUMA assignment not requested"; }
    const std::string numa_strategy = VlOs::getenvStr("VERILATOR_NUMA_STRATEGY", "default");
    if (numa_strategy == "none") return "no NUMA assignment requested";
    if (numa_strategy != "default" && numa_strategy != "")
        return "%Warning: unknown VERILATOR_NUMA_STRATEGY value '" + numa_strategy + "'";

    // Get number of processor available to the current process
    const unsigned num_proc = VlOs::getProcessAvailableParallelism();
    if (!num_proc) return "Can't determine number of available threads";
    // If fewer than hardware threads in the host, user presumably set affinity
    if (num_proc < std::thread::hardware_concurrency()) return "processor affinity already set";

    // Make a reasonable processor affinity selection
    const int num_threads = static_cast<int>(m_workers.size());
    if (num_threads < 2) return "too few threads";
    if (static_cast<unsigned>(num_threads) > num_proc) return "too many threads";

    // Read CPU info.
    // Uncertain if any modern system has gaps in the processor id (Solaris
    // did), but just in case use vectors instead of processor number math.
    //
    // Currently ignoring socket number "physical id".
    // If processor numbers are sequential on sockets, algorithm works out ok.
    // If processor numbers are strided on sockets, algorithm also works out ok.
    std::ifstream is{"/proc/cpuinfo"};
    if (VL_UNLIKELY(!is)) return "%Warning: no /proc/cpuinfo";

    std::vector<int> unassigned_processors;  // Processors to assign in sorted order
    std::map<int, int> processor_core;
    std::multimap<int, int> core_processors;
    std::set<int> cores;
    {
        int processor = -1;
        int core = -1;

        const auto finishEntry = [&]() {
            if (processor == -1) return;
            // If "core id" is not known, assume all processors are on separate cores with same id.
            if (core == -1) core = processor;
            cores.emplace(core);
            processor_core[processor] = core;
            core_processors.emplace(core, processor);
            unassigned_processors.push_back(processor);
            processor = -1;
            core = -1;
        };

        while (!is.eof()) {
            std::string line;
            std::getline(is, line);
            const std::string::size_type pos = line.find(':');
            int number = -1;
            if (pos != std::string::npos) number = atoi(line.c_str() + pos + 1);
            if (line.compare(0, std::strlen("processor"), "processor") == 0) {
                finishEntry();
                processor = number;
            } else if (line.compare(0, std::strlen("core id"), "core id") == 0) {
                core = number;
            }
        }
        finishEntry();
    }

    // Start scheduling on the current CPU + 1.
    // This will help to land on the same socket as current CPU, and also
    // help make sure that different processes have different masks (when
    // num_threads is not a common-factor of the processor count).
    std::sort(unassigned_processors.begin(), unassigned_processors.end());
    {
        const int on_cpu = sched_getcpu();  // TODO: this is a system call. Not exactly cheap.
        bool hit = false;
        std::vector<int> new_front;
        std::vector<int> new_back;
        for (const int processor : unassigned_processors) {
            if (hit) {
                new_front.push_back(processor);
            } else {
                new_back.push_back(processor);
            }
            if (processor == on_cpu) hit = true;
        }
        unassigned_processors = new_front;
        unassigned_processors.insert(unassigned_processors.end(), new_back.begin(),
                                     new_back.end());
    }

    // If less threads than cores, we can schedule per-core
    const bool core_per_thread = num_threads <= cores.size();

    // Compute core mapping
    std::multimap<int, int> thread_processors;
    {
        std::set<int> assigned_processors;
        int thread = 0;
        for (const int processor : unassigned_processors) {
            // Find free processor, the current thread can use that
            if (assigned_processors.find(processor) != assigned_processors.end()) continue;
            assigned_processors.emplace(processor);
            thread_processors.emplace(thread, processor);
            if (core_per_thread) {
                // Also include all other processors same core,
                // so that another thread doesn't land on different processor in same core
                const int core = processor_core[processor];
                const auto bounds = core_processors.equal_range(core);
                for (auto it{bounds.first}; it != bounds.second; ++it) {
                    if (assigned_processors.find(it->second) != assigned_processors.end())
                        continue;
                    if (it->second == processor) continue;
                    thread_processors.emplace(thread, it->second);
                    assigned_processors.emplace(it->second);
                }
            }
            // Prepare for next loop
            thread = (thread + 1) % num_threads;
        }
    }

    // Set affinity
    std::string status = "assigned ";
    for (int thread = 0; thread < num_threads; ++thread) {
        cpu_set_t cpuset;
        CPU_ZERO(&cpuset);

        const auto bounds = thread_processors.equal_range(thread);
        for (auto it{bounds.first}; it != bounds.second; ++it) {
            if (it != bounds.first) status += ',';
            status += std::to_string(it->second);
            CPU_SET(it->second, &cpuset);
        }
        status += ";";

#ifdef __TERMUX__
        const int rc = sched_setaffinity(m_workers[thread]->m_cthread.native_handle(),
                                         sizeof(cpu_set_t), &cpuset);
#else
        const int rc = pthread_setaffinity_np(m_workers[thread]->m_cthread.native_handle(),
                                              sizeof(cpu_set_t), &cpuset);
#endif
        if (rc != 0) return "%Warning: pthread_setaffinity_np failed";
    }
    // std::cout << "Status: " << status << std::endl;
    return status;
#else
    return "non-supported host OS";
#endif
}

//=============================================================================
// VlExecGraph

namespace {
// Per-thread activity heuristic. This is a performance hint only, and is shared by
// graphs evaluated on the same thread.
struct ActivityHeuristic final {
    int32_t m_bias = 0;  // Leaky bucket of dispatch-worthy evaluations
    uint32_t m_skip = 0;  // Evaluations to skip activity scanning
};
thread_local ActivityHeuristic s_activity;
}  // namespace

void vl_invokeExecGraph(VlExecGraph& graph, VlSelfP selfp, const QData* triggersp) VL_MT_UNSAFE {
    // Sum the cost of the logic the set triggers guard, noting the trigger words with any trigger
    // set. Run in parallel as soon as the pass is costly, or sets too many words to note.
    constexpr size_t MAX_SET_WORDS = 16;
    size_t setWords[MAX_SET_WORDS];
    size_t nSetWords = 0;
    uint64_t cost = 0;
    bool overflow = false;
    for (size_t word = 0; word < graph.nTriggerWords(); ++word) {
        if (!triggersp[word]) continue;
        for (QData bits = triggersp[word]; bits;) {
            const IData bit = VL_MOSTSETBITP1_Q(bits) - 1;
            cost += graph.triggerCostsp()[word * VL_QUADSIZE + bit];
            bits ^= VL_BIT_Q(bit);
        }
        if (nSetWords == MAX_SET_WORDS) {
            overflow = true;
            break;
        }
        setWords[nSetWords++] = word;
    }

    // Profiling sets serialCost to zero, and must observe the real parallel dispatch.
    const bool skipActivity = s_activity.m_skip && graph.hasActivity() && graph.serialCost();
    if (skipActivity) --s_activity.m_skip;
    if (graph.hasActivity() && graph.serialCost() && !skipActivity && !overflow) {
        // Count the vertices that both match a set trigger and report activity.
        // A null predicate is an always-active vertex and must run. Only graphs with
        // stable activity bits may skip individual vertices; others use the predicates
        // just to skip the whole dispatch.
        const bool prune = graph.activityPrune();
        uint32_t nActive = 0;
        uint64_t activeCost = 0;
        const VlExecGraph::Vertex* const endp = graph.verticesp() + graph.nVertices();
        for (const VlExecGraph::Vertex* vertexp = graph.verticesp(); vertexp != endp; ++vertexp) {
            bool triggered = false;
            for (size_t i = 0; i < nSetWords; ++i) {
                if (vertexp->m_maskp[setWords[i]] & triggersp[setWords[i]]) {
                    triggered = true;
                    break;
                }
            }
            if (!triggered) continue;
            if (vertexp->m_activep && !vertexp->m_activep(selfp)) continue;
            ++nActive;
            activeCost += vertexp->m_staticCost;
            if (!prune) break;
            if (nActive > 2 && activeCost > graph.serialCost()) break;
        }
        if (!nActive) {
            s_activity.m_bias = std::max<int32_t>(s_activity.m_bias - 1, 0);
            Verilated::mtaskId(0);
            return;
        }
        if (prune) {
            if (nActive > 2 && activeCost > graph.serialCost()) {
                s_activity.m_bias = std::min<int32_t>(s_activity.m_bias + 2, 64);
                if (s_activity.m_bias >= 32) s_activity.m_skip = 64;
                graph.dispatchp()(selfp);
                return;
            }
            s_activity.m_bias = std::max<int32_t>(s_activity.m_bias - 1, 0);
            // Run only the active vertices on the calling thread, in topological order.
            for (const VlExecGraph::Vertex* vertexp = graph.verticesp(); vertexp != endp;
                 ++vertexp) {
                bool triggered = false;
                for (size_t i = 0; i < nSetWords; ++i) {
                    if (vertexp->m_maskp[setWords[i]] & triggersp[setWords[i]]) {
                        triggered = true;
                        break;
                    }
                }
                if (!triggered) continue;
                if (vertexp->m_activep && !vertexp->m_activep(selfp)) continue;
                vertexp->m_fnp(selfp);
            }
            Verilated::mtaskId(0);
            return;
        }
    }

    if (overflow || cost > graph.serialCost()) {
        graph.dispatchp()(selfp);
        return;
    }

    // Otherwise run on this thread the MTasks testing a set trigger, in their topological order.
    // The others would do nothing.
    const VlExecGraph::Vertex* const endp = graph.verticesp() + graph.nVertices();
    for (const VlExecGraph::Vertex* vertexp = graph.verticesp(); vertexp != endp; ++vertexp) {
        for (size_t i = 0; i < nSetWords; ++i) {
            if (vertexp->m_maskp[setWords[i]] & triggersp[setWords[i]]) {
                vertexp->m_fnp(selfp);
                break;
            }
        }
    }
    Verilated::mtaskId(0);
}
