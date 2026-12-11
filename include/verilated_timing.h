// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
//
// Code available from: https://verilator.org
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2001-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
///
/// \file
/// \brief Verilated timing header
///
/// This file is included automatically by Verilator in some of the C++ files
/// it generates if timing features are used.
///
/// This file is not part of the Verilated public-facing API.
/// It is only for internal use.
///
/// See the internals documentation docs/internals.rst for details.
///
//*************************************************************************
#ifndef VERILATOR_VERILATED_TIMING_H_
#define VERILATOR_VERILATED_TIMING_H_

#include "verilated.h"

#include <functional>
#include <limits>
#include <vector>

// clang-format off
// Some preprocessor magic to support both Clang and GCC coroutines with both libc++ and libstdc++
#ifdef _LIBCPP_VERSION  // libc++
# if defined(__has_include) && !__has_include(<coroutine>) && __has_include(<experimental/coroutine>)
#  if __clang_major__ > 13  // Clang > 13 warns that coroutine types in std::experimental are deprecated
#   pragma clang diagnostic push
#   pragma clang diagnostic ignored "-Wdeprecated-experimental-coroutine"
#  endif
#  include <experimental/coroutine>
   namespace std {
       using namespace experimental;  // Bring std::experimental into the std namespace
   }
# else
#  include <coroutine>
# endif
#else
# if defined __clang__ && defined __GLIBCXX__ && !defined __cpp_impl_coroutine
#  define __cpp_impl_coroutine 1  // Clang doesn't define this, but it's needed for libstdc++
# endif
# include <coroutine>
# if __clang_major__ < 14
   namespace std {  // Bring coroutine library into std::experimental, as Clang < 14 expects it to be there
       namespace experimental {
           using namespace std;
       }
   }
# endif
#endif
// clang-format on

namespace VerilatedDpiCall {
/// Queue an aborted import for resumption after its exported coroutine is destroyed.
void enqueueAborted(std::function<void()> resume) VL_MT_SAFE;
void resumeAborted() VL_MT_UNSAFE_ONE;
}  // namespace VerilatedDpiCall

//=============================================================================
// VlCoroutineHandle is a non-copyable (but movable) coroutine handle. On resume, the handle is
// cleared, as we assume that either the coroutine has finished and deleted itself, or, if it got
// suspended, another VlCoroutineHandle was created to manage it.

class VlCoroutine;
class VlDelayScheduler;

struct VlPromise final {
    std::coroutine_handle<VlPromise>
        m_continuation;  // Coroutine to resume after this one finishes
    VlCoroutine* m_corop = nullptr;  // Pointer to the coroutine return object
    bool m_forever = false;  // Coroutine suspended forever

    ~VlPromise();

    VlCoroutine get_return_object();

    // Never suspend at the start of the coroutine
    std::suspend_never initial_suspend() const { return {}; }

    // Never suspend at the end of the coroutine (thanks to this, the coroutine will clean up
    // after itself)
    std::suspend_never final_suspend() noexcept;

    void unhandled_exception() const { std::abort(); }  // LCOV_EXCL_LINE
    void return_void() const {}
};

class VlCoroutineHandle final {
    VL_UNCOPYABLE(VlCoroutineHandle);

    // MEMBERS
    std::coroutine_handle<VlPromise> m_coro;  // The wrapped coroutine handle
    VlProcessRef m_process;  // Data of the suspended process, null if not needed
    // Scheduler holding the Reactive region queue if a program thread, else nullptr
    VlDelayScheduler* m_reactivep = nullptr;
    // Context counting this suspended program thread, nullptr if not counted. Held here as the
    // scheduler may be gone when a handle is destroyed.
    VerilatedContext* m_programContextp = nullptr;
    VlFileLineDebug m_fileline;  // Source location, for debug

    // m_reactivep of the running coroutine, inherited by the handles it suspends with
    static thread_local VlDelayScheduler* t_reactivep;

    void destroy();  // Clean up a nonempty handle
    // A suspended program thread counts towards the end of simulation, see VlDelayScheduler
    void programAdd();
    // Context holding the count of this handle, nullptr if none or already released
    VerilatedContext* programTake();

public:
    // CONSTRUCTORS
    // Construct
    // non-explicit:
    // cppcheck-suppress noExplicitConstructor
    VlCoroutineHandle(VlProcessRef process)
        : m_coro{nullptr}
        , m_process{process} {
        if (m_process) m_process->state(VlProcess::WAITING);
    }
    VlCoroutineHandle(std::coroutine_handle<VlPromise> coro, VlProcessRef process,
                      VlFileLineDebug fileline, VlDelayScheduler* reactivep = t_reactivep)
        : m_coro{coro}
        , m_process{process}
        , m_reactivep{reactivep}
        , m_fileline{fileline} {
        if (m_process) m_process->state(VlProcess::WAITING);
        programAdd();
    }
    // Move the handle, leaving a nullptr
    // non-explicit:
    // cppcheck-suppress noExplicitConstructor
    VlCoroutineHandle(VlCoroutineHandle&& moved)
        : m_coro{std::exchange(moved.m_coro, nullptr)}
        , m_process{std::exchange(moved.m_process, nullptr)}
        , m_reactivep{moved.m_reactivep}
        , m_programContextp{std::exchange(moved.m_programContextp, nullptr)}
        , m_fileline{moved.m_fileline} {}
    ~VlCoroutineHandle() {
        if (VL_UNLIKELY(m_coro)) destroy();
    }
    // METHODS
    // Move the handle, leaving a null handle
    auto& operator=(VlCoroutineHandle&& moved) {
        m_coro = std::exchange(moved.m_coro, nullptr);
        m_process = std::exchange(moved.m_process, nullptr);
        m_reactivep = moved.m_reactivep;
        m_programContextp = std::exchange(moved.m_programContextp, nullptr);
        m_fileline = moved.m_fileline;
        return *this;
    }
    // Resume the coroutine if the handle isn't null and the process isn't killed
    void resume();
    // Resume now if a program thread resumed from a program thread, or a design process
    // resumed from a design process, otherwise defer to the other's region
    void resumeOrDefer();
    static VlDelayScheduler* reactivep() VL_MT_UNSAFE { return t_reactivep; }
    static void reactivep(VlDelayScheduler* reactivep) VL_MT_UNSAFE { t_reactivep = reactivep; }
#ifdef VL_DEBUG
    void dump() const;
#endif
};

enum class VlDelayPhase : bool { ACTIVE, INACTIVE };

//=============================================================================
// VlDelayScheduler stores coroutines to be resumed at a certain simulation time. If the current
// time is equal to a coroutine's resume time, the coroutine gets resumed.

class VlDelayScheduler final {
    // TYPES
    // Time-sorted queue of timestamps and handles
    using VlDelayedCoroutineQueue = std::multimap<uint64_t, VlCoroutineHandle>;

    // MEMBERS
    VerilatedContext& m_context;  // Context to get current time from
    VlDelayedCoroutineQueue m_queue;  // Coroutines to be restored at a certain simulation time
    std::vector<VlCoroutineHandle> m_zeroDelayed;  // Coroutines waiting for #0
    // Coroutines that waited for #0 and are being resumed now. As member to avoid reallocations
    std::vector<VlCoroutineHandle> m_zeroDelayesSwap;
    std::vector<VlCoroutineHandle> m_reactive;  // Program threads to resume in Reactive region
    // Program threads being resumed in the Reactive region. As member to avoid reallocations
    std::vector<VlCoroutineHandle> m_reactiveSwap;
    std::vector<VlCoroutineHandle>
        m_forevered;  // Coroutines, that called wait(0), and are to be freed.
    // Their callers are freed recursively through m_continuation.
    //
    // NOTE: it would be possible to clean up forevered coroutines immedietely without storing
    // them, but it involves a lot of nasty edge cases. Defering cleanup to end of eval step
    // simplifies logic a lot by ensuring that whole "coroutine stack" was already suspended.
public:
    // CONSTRUCTORS
    explicit VlDelayScheduler(VerilatedContext& context)
        : m_context{context} {}
    // METHODS
    VerilatedContext& context() const { return m_context; }
    // Resume coroutines waiting for the current simulation time
    void resume();
    // Resume coroutines waiting for #0
    void resumeZeroDelay();
    // Resume program threads pending in the Reactive region, returns if any
    bool resumeReactive();
    // Defer a program thread to the Reactive region
    void deferReactive(VlCoroutineHandle&& handle) { m_reactive.emplace_back(std::move(handle)); }
    // Defer a design process resumed by a program thread to the Active region
    void deferActive(VlCoroutineHandle&& handle) {
        m_queue.emplace(m_context.time(), std::move(handle));
    }
    // Returns the simulation time of the next time slot (aborts if there are no delayed
    // coroutines)
    uint64_t nextTimeSlot() const;
    // Are there no delayed coroutines awaiting?
    bool empty() const { return m_queue.empty() && m_zeroDelayed.empty(); }
    // Are there coroutines to resume at the current simulation time?
    bool awaitingCurrentTime() const {
        return !m_context.gotFinish()
               && (!m_queue.empty() && (m_queue.cbegin()->first <= m_context.time()));
    }
    // Are there coroutines to resume in the inactive region after a #0 delay?
    bool awaitingZeroDelay() const { return !m_context.gotFinish() && !m_zeroDelayed.empty(); }
    // Are there program threads to resume in the Reactive region?
    bool awaitingReactive() const { return !m_context.gotFinish() && !m_reactive.empty(); }
    void cleanupForevered() { m_forevered.clear(); };
#ifdef VL_DEBUG
    void dump() const;
#endif
    // Used by coroutines for co_awaiting a certain simulation time
    auto delay(uint64_t delay, VlProcessRef process, const char* filename = VL_UNKNOWN_FILENAME,
               int lineno = 0) {
        struct Awaitable final {
            VlProcessRef process;  // Data of the suspended process, null if not needed
            VlDelayedCoroutineQueue& queue;
            std::vector<VlCoroutineHandle>& queueZeroDelay;
            const uint64_t delay;
            const VlDelayPhase phase;
            const VlFileLineDebug fileline;

            bool await_ready() const { return false; }  // Always suspend
            void await_suspend(std::coroutine_handle<VlPromise> coro) {
                // Both active delays and fork..join_none #0 are resumed out of the time queue.
                if (phase != VlDelayPhase::INACTIVE) {
                    queue.emplace(delay, VlCoroutineHandle{coro, process, fileline});
                } else {
                    queueZeroDelay.emplace_back(VlCoroutineHandle{coro, process, fileline});
                }
            }
            void await_resume() const {}
        };

        VlDelayPhase phase;
        if (delay != 0) {
            // UINT64_MAX is a sentinel for synthetic fork..join_none delays.
            if (delay == std::numeric_limits<uint64_t>::max()) delay = 0;
            phase = VlDelayPhase::ACTIVE;
        } else {
            phase = VlDelayPhase::INACTIVE;
        }
        // A program thread resumes from #0, and starts forked processes, in the Reactive region
        // in order, approximating the Re-Inactive region
        const bool reactive = delay == 0 && VlCoroutineHandle::reactivep();
        if (reactive) phase = VlDelayPhase::INACTIVE;
        return Awaitable{process,
                         m_queue,
                         reactive ? m_reactive : m_zeroDelayed,
                         m_context.time() + delay,
                         phase,
                         VlFileLineDebug{filename, lineno}};
    }

    // Used by program threads for starting in the Reactive region, which they inherit from then
    auto reactive(VlProcessRef process, const char* filename = VL_UNKNOWN_FILENAME,
                  int lineno = 0) {
        struct Awaitable final {
            VlProcessRef process;  // Data of the suspended process, null if not needed
            VlDelayScheduler& sched;
            VlFileLineDebug fileline;

            bool await_ready() const { return false; }  // Always suspend
            void await_suspend(std::coroutine_handle<VlPromise> coro) {
                sched.deferReactive({coro, process, fileline, &sched});
            }
            void await_resume() const {}
        };
        return Awaitable{process, *this, VlFileLineDebug{filename, lineno}};
    }

    // Helper awaitable func for suspending coroutines forever.
    // Used for constant wait statements.
    auto waitForever(VlProcessRef process, const char* filename = VL_UNKNOWN_FILENAME,
                     int lineno = 0) {
        VL_DEBUG_IF(
            VL_DBG_MSGF("             Awaiting join of fork at: %s:%d\n", filename, lineno););
        struct Awaitable final {
            VlProcessRef process;  // Data of the suspended process, null if not needed
            std::vector<VlCoroutineHandle>& forevered;
            VlFileLineDebug fileline;

            bool await_ready() { return false; }
            void await_suspend(std::coroutine_handle<VlPromise> coro) {
                coro.promise().m_forever = true;
                forevered.emplace_back(VlCoroutineHandle{coro, process, fileline});
            }
            void await_resume() const {}  // LCOV_EXCL_LINE
        };
        return Awaitable{process, m_forevered, VlFileLineDebug{filename, lineno}};
    }
};

//=============================================================================
// VlTriggerScheduler stores coroutines to be resumed by a trigger. It does not keep track of its
// trigger, relying on calling code to resume when appropriate. Coroutines are kept in three stages
// - 'awaiting', 'fired' and 'toResume'. Whenever a coroutine is suspended, it lands in the
// 'awaiting' stage. Only when ready() is called, these coroutines get moved to the 'fired' stage.
// When moveToResumeQueue() is begin called all coroutines from 'ready' are moved to 'toResume'.
// That's when they can be resumed. This is done to avoid resuming processes before they start
// waiting.

class VlTriggerScheduler final {
    // TYPES
    using VlCoroutineVec = std::vector<VlCoroutineHandle>;

    // MEMBERS
    VlCoroutineVec m_awaiting;  // Coroutines suspended before ready() was called
                                // (not resumable)
    VlCoroutineVec m_fired;  // Coroutines that were triggered (all coros from m_awaiting are moved
                             // here in ready())
    VlCoroutineVec m_toResume;  // Coroutines to resume in next resumePrep()
                                // - moved here in commit()

public:
    // METHODS
    // Resumes all coroutines from the m_toResume
    void resume(const char* eventDescription = VL_UNKNOWN_FILENAME);
    // Moves all coroutines from m_fired to m_toResume
    void moveToResumeQueue(const char* eventDescription = VL_UNKNOWN_FILENAME);
    // Moves all coroutines from m_awaiting to m_fired
    void ready(const char* eventDescription = VL_UNKNOWN_FILENAME);
    // Are there no coroutines awaiting?
    bool empty() const { return m_fired.empty() && m_awaiting.empty(); }
#ifdef VL_DEBUG
    void dump(const char* eventDescription) const;
#endif
    // Used by coroutines for co_awaiting a certain trigger
    auto trigger(bool ready, VlProcessRef process,
                 const char* eventDescription = VL_UNKNOWN_FILENAME,
                 const char* filename = VL_UNKNOWN_FILENAME, int lineno = 0) {
        VL_DEBUG_IF(VL_DBG_MSGF("         Suspending process waiting for %s at %s:%d\n",
                                eventDescription, filename, lineno););
        struct Awaitable final {
            VlCoroutineVec& suspended;  // Coros waiting on trigger
            VlProcessRef process;  // Data of the suspended process, null if not needed
            VlFileLineDebug fileline;

            bool await_ready() const { return false; }  // Always suspend
            void await_suspend(std::coroutine_handle<VlPromise> coro) {
                suspended.emplace_back(coro, process, fileline);
            }
            void await_resume() const {}
        };
        // A program thread suspends after this 'act' iteration's triggers were evaluated, so
        // only resume it when they fire, else resuming it would be the next iteration's cause
        const bool commit = ready && !VlCoroutineHandle::reactivep();
        return Awaitable{commit ? m_fired : m_awaiting, process,
                         VlFileLineDebug{filename, lineno}};
    }
};

//=============================================================================
// VlDynamicTriggerScheduler is used for cases where triggers cannot be statically referenced and
// evaluated. Coroutines that make use of this scheduler must adhere to a certain procedure:
//     __Vtrigger = 0;
//     <locals and inits required for trigger eval>
//     while (!__Vtrigger) {
//         co_await __VdynSched.evaluation();
//         <pre updates>;
//         __Vtrigger = <trigger eval>;
//         __VdynShed.anyTriggered(__Vtrigger);
//         [optionally] co_await __VdynSched.postUpdate();
//         <post updates>;
//     }
//    co_await __VdynSched.resumption();
// The coroutines get resumed at trigger evaluation time, evaluate their local triggers, optionally
// await the post update step, and if the trigger is set, await proper resumption in the 'act' eval
// step.

class VlDynamicTriggerScheduler final {
    // TYPES
    using VlCoroutineVec = std::vector<VlCoroutineHandle>;

    // MEMBERS
    bool m_anyTriggered = false;  // If true, at least one trigger was set
    VlCoroutineVec m_suspended;  // Suspended coroutines awaiting trigger evaluation
    VlCoroutineVec m_evaluated;  // Coroutines currently being evaluated (for evaluate())
    VlCoroutineVec m_triggered;  // Coroutines whose triggers were set, and are awaiting resumption
    VlCoroutineVec m_post;  // Coroutines awaiting the post update step (only relevant for triggers
                            // with destructive post updates, e.g. named events)

    // METHODS
    auto awaitable(VlProcessRef process, VlCoroutineVec& queue, const char* filename, int lineno) {
        struct Awaitable final {
            VlProcessRef process;  // Data of the suspended process, null if not needed
            VlCoroutineVec& suspended;  // Coros waiting on trigger
            VlFileLineDebug fileline;

            bool await_ready() const { return false; }  // Always suspend
            void await_suspend(std::coroutine_handle<VlPromise> coro) {
                suspended.emplace_back(coro, process, fileline);
            }
            void await_resume() const {}
        };
        return Awaitable{process, queue, VlFileLineDebug{filename, lineno}};
    }

public:
    // Evaluates all dynamic triggers (resumed coroutines that co_await evaluation())
    bool evaluate();
    // Called by coroutines that evaluate triggers to notify the scheduler if any triggers were set
    void anyTriggered(bool triggered) { m_anyTriggered = m_anyTriggered || triggered; }
    // Runs post updates for all dynamic triggers (resumes coroutines that co_await postUpdate())
    void doPostUpdates();
    // Resumes all coroutines whose triggers are set (those that co_await resumption())
    void resume();
#ifdef VL_DEBUG
    void dump() const;
#endif
    // Used by coroutines for co_awaiting trigger evaluation
    auto evaluation(VlProcessRef process, const char* eventDescription, const char* filename,
                    int lineno) {
        VL_DEBUG_IF(VL_DBG_MSGF("         Suspending process waiting for %s at %s:%d\n",
                                eventDescription, filename, lineno););
        return awaitable(process, m_suspended, filename, lineno);
    }
    // Used by coroutines for co_awaiting the trigger post update step
    auto postUpdate(VlProcessRef process, const char* eventDescription, const char* filename,
                    int lineno) {
        VL_DEBUG_IF(
            VL_DBG_MSGF("         Process waiting for %s at %s:%d awaiting the post update step\n",
                        eventDescription, filename, lineno););
        return awaitable(process, m_post, filename, lineno);
    }
    // Used by coroutines for co_awaiting the resumption step (in 'act' eval)
    auto resumption(VlProcessRef process, const char* eventDescription, const char* filename,
                    int lineno) {
        VL_DEBUG_IF(VL_DBG_MSGF("         Process waiting for %s at %s:%d awaiting resumption\n",
                                eventDescription, filename, lineno););
        return awaitable(process, m_triggered, filename, lineno);
    }
};

//=============================================================================
// VlForkSync is used to manage fork..join and fork..join_any constructs.

// Shared fork..join state, because VlForkSync is copied into generated coroutine frames.
class VlForkSyncState final {
public:
    size_t m_counter = 0;  // When reaches 0, resume suspended coroutine
    VlCoroutineHandle m_susp;  // Coroutine to resume
    bool m_inited = false;  // Initialization complete
    size_t m_pendingDones = 0;  // done() calls seen before init() (e.g. early killed branch)
    bool m_inDone = false;  // Guard against re-entrant resume recursion from nested kills
    bool m_resumePending = false;  // Join reached zero again while inside done()

    VlForkSyncState()  // Construct with a null coroutine handle
        : m_susp{VlProcessRef{}} {}
    void done(const char* filename = VL_UNKNOWN_FILENAME, int lineno = 0);
};

class VlForkSync final {
    // State shared between copies of this object
    std::shared_ptr<VlForkSyncState> m_state{std::make_shared<VlForkSyncState>()};

public:
    // Create the join object and set the counter to the specified number
    void init(size_t count, VlProcessRef process) {
        const size_t pendingDones = m_state->m_pendingDones;
        m_state->m_pendingDones = 0;
        count = (pendingDones >= count) ? 0 : (count - pendingDones);
        m_state->m_counter = count;
        m_state->m_susp = {process};
        m_state->m_inited = true;
    }
    // Register process kill callback so killed fork branches still decrement join counter
    void onKill(VlProcessRef process);
    // Called whenever any of the forked processes finishes. If the join counter reaches 0, the
    // main process gets resumed
    void done(const char* filename = VL_UNKNOWN_FILENAME, int lineno = 0) {
        m_state->done(filename, lineno);
    }
    // Used by coroutines for co_awaiting a join. The joining coroutine must not keep the state
    // alive while suspended, as the state owns that coroutine
    auto join(VlProcessRef process, const char* filename = VL_UNKNOWN_FILENAME, int lineno = 0) {
        VL_DEBUG_IF(
            VL_DBG_MSGF("             Awaiting join of fork at: %s:%d\n", filename, lineno););
        struct Awaitable final {
            VlProcessRef process;  // Data of the suspended process, null if not needed
            std::shared_ptr<VlForkSyncState> state;  // Join to await on
            VlFileLineDebug fileline;

            bool await_ready() { return state->m_counter == 0; }  // Suspend if join still exists
            void await_suspend(std::coroutine_handle<VlPromise> coro) {
                state->m_susp = {coro, process, fileline};
                // Destroying the state destroys this coroutine, which is not safe until it has
                // finished suspending. That only happens here if no branch is left to resume it.
                if (state.use_count() > 1) state.reset();
            }
            void await_resume() const {}
        };
        return Awaitable{process, std::move(m_state), VlFileLineDebug{filename, lineno}};
    }
};

//=============================================================================
// VlCoroutine
// Return value of a coroutine. Used for chaining coroutine suspension/resumption.

class VlCoroutine final {
public:
    // MEMBERS
    VlPromise* m_promisep;  // The promise created for this coroutine

    // TYPES
    using promise_type = VlPromise;  // promise_type has to be public

    // CONSTRUCTORS
    // Construct
    // cppcheck-suppress noExplicitConstructor
    VlCoroutine(VlPromise* promisep)
        : m_promisep{promisep} {
        m_promisep->m_corop = this;
    }
    // Move. Update the pointers each time the return object is moved
    // cppcheck-suppress noExplicitConstructor
    VlCoroutine(VlCoroutine&& other)
        : m_promisep{std::exchange(other.m_promisep, nullptr)} {
        if (m_promisep) m_promisep->m_corop = this;
    }
    ~VlCoroutine() {
        // Indicate to the promise that the return object is gone
        if (m_promisep) m_promisep->m_corop = nullptr;
    }

    // METHODS
    // Suspend the awaiter if the coroutine is suspended (the promise exists)
    bool await_ready() const noexcept { return !m_promisep; }
    // Set the awaiting coroutine as the continuation of the current coroutine
    // If the current coroutine is suspended forever, propagate that to the awaiting coroutine
    // In that case, m_continuation will be used for cleaning up the whole suspended coroutine
    // stack
    void await_suspend(std::coroutine_handle<VlPromise> awaiting_coro) {
        if (m_promisep->m_forever) awaiting_coro.promise().m_forever = true;
        m_promisep->m_continuation = awaiting_coro;
    }
    void await_resume() const noexcept {}
};

//=============================================================================
// VlNewAwaitable
// Awaitable for 'new' of a class whose constructor is a coroutine. Used for constructors using
// kill() function

template <typename T_Class>
class VlNewAwaitable final {
    VlClassRef<T_Class> m_object;  // Object being constructed
    VlCoroutine m_init;  // Running constructor (init) of m_object

public:
    template <typename... T_Args>
    VlNewAwaitable(VlDeleter& deleter, T_Args&&... args)
        : m_object{deleter, VlClassRefNoInit{}}
        , m_init{m_object->init(std::forward<T_Args>(args)...)} {}

    bool await_ready() const noexcept { return m_init.await_ready(); }
    void await_suspend(std::coroutine_handle<VlPromise> awaiting_coro) {
        m_init.await_suspend(awaiting_coro);
    }
    VlClassRef<T_Class> await_resume() noexcept {
        m_init.await_resume();
        return std::move(m_object);
    }
};

template <typename T_Class, typename... T_Args>
VlNewAwaitable<T_Class> vlNewAsync(VlDeleter& deleter, T_Args&&... args) {
    return {deleter, std::forward<T_Args>(args)...};
}

#define VL_NEW_ASYNC(Class, ...) vlNewAsync<Class>(vlSymsp->__Vm_deleter, __VA_ARGS__)

#endif  // Guard
