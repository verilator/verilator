// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Check for unused/undriven signals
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
// V3Undriven's Transformations:
//
// Netlist:
//      Make vector for all variables
//      SEL(VARREF(...))) mark only some bits as used/driven
//      else VARREF(...) mark all bits as used/driven
//      STRUCTSEL(VARREF(...)) track the drivers of each leaf member separately
//      Report unused/undriven nets
//      Also report MULTIDRIVEN for a net's second driver besides an output
//      port connection: its lowered declaration initializer and continuous
//      assigns (the DFG check does not see these); undriven ports and
//      Z/open-drain drivers are not counted
//
// A leaf member is a member of an unpacked struct that is not itself an
// unpacked struct.  The leaf members of a variable are numbered from zero in
// declaration order, descending into nested unpacked structs, so with
//      struct { struct { logic a; logic b; } x; logic y; } s;
// s.x.a is leaf 0, s.x.b is leaf 1 and s.y is leaf 2.  A write covers a
// contiguous range of leaves: s.x covers 0..1, and s covers 0..2.  A union or
// an unpacked array member is one leaf, as its members or elements are not
// tracked separately.  Two writes conflict only if they share a leaf.  A write
// to only some bits or elements of a leaf is not tracked as a driver of it.
// A write in a task or function, or through a call of one, is tracked against
// every leaf, as the summary of what a call writes has no member detail.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Undriven.h"

#include "V3Stats.h"
#include "V3UndrivenCapture.h"
#include "V3Width.h"

#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

// Driver nets for the port-connection check: only the plain wire type --
// tri-family nets resolve multiple drivers by design (wired OR/AND,
// strength, built-in pulls), and variables have no driver conflict (their
// initial value is a one-time write; assigns are last-write-wins)
static bool isDriverNet(const AstVar* const varp) {
    return varp->varType().isWireNet() && !varp->isFuncLocal();
}

//######################################################################
// Drivers of the whole of a variable, or of one leaf member of it

class UndrivenDriver final {
    // MEMBERS
    const AstAlways* m_alwCombp
        = nullptr;  // always_comb of var if driven within always_comb, else nullptr
    const AstAlways* m_alwFFp = nullptr;  // always_ff of var if driven within always_ff
    const AstAlways* m_alwPlainp = nullptr;  // plain always of var if driven within plain always
    const AstClocking* m_clockingp = nullptr;  // clocking block of var if driven as output
    const AstNodeVarRef* m_nodep = nullptr;  // varref if driven, else nullptr
    const AstNode* m_initStaticp = nullptr;  // varref if in InitialStatic driven
    const AstNode* m_initialp = nullptr;  // varref if driven in an explicit initial block
    const AstNode* m_contAssignp = nullptr;  // varref if in continuous assignment driven
    const AstNode* m_procWritep = nullptr;  // varref if written in process
    const AstNodeFTaskRef* m_callNodep = nullptr;  // Call node if driven via writeSummary
    bool m_driven = false;  // Has been written/driven
    bool m_underGen = false;  // Under a generate
    bool m_ftaskDriven = false;  // Last driven by function or task

public:
    // METHODS
    void drivenWhole() { m_driven = true; }
    void drivenWhole(const AstNodeVarRef* nodep, bool ftaskDef) {
        const bool wasDriven = isDrivenWhole();
        drivenWhole();
        // A write in a task/function definition is not an executed process, so it must not
        // displace an already recorded write, nor clear the flag that keeps such a write
        // from being reported as the other write of a MULTIDRIVEN
        if (ftaskDef && wasDriven) return;
        m_ftaskDriven = ftaskDef;
        m_nodep = nodep;
    }
    void drivenAlwaysCombWhole(const AstAlways* alwCombp) { m_alwCombp = alwCombp; }
    void drivenAlwaysFFWhole(const AstAlways* alwFFp) { m_alwFFp = alwFFp; }
    void drivenAlwaysPlainWhole(const AstAlways* alwPlainp) { m_alwPlainp = alwPlainp; }
    void drivenClockingWhole(const AstClocking* clockingp) { m_clockingp = clockingp; }
    void drivenViaCall(const AstNodeFTaskRef* nodep) {
        drivenWhole();
        if (!m_callNodep) m_callNodep = nodep;
    }

    const AstNode* initStaticp() const { return m_initStaticp; }
    void initStaticp(const AstNode* nodep) { m_initStaticp = nodep; }
    const AstNode* initialp() const { return m_initialp; }
    void initialp(const AstNode* nodep) { m_initialp = nodep; }
    const AstNode* contAssignp() const { return m_contAssignp; }
    void contAssignp(const AstNode* nodep) { m_contAssignp = nodep; }
    const AstNode* procWritep() const { return m_procWritep; }
    void procWritep(const AstNode* nodep) { m_procWritep = nodep; }
    void underGenerate() { m_underGen = true; }
    bool isUnderGen() const { return m_underGen; }
    bool isDrivenWhole() const { return m_driven; }
    bool isDrivenAlwaysCombWhole() const { return m_alwCombp; }
    bool isDrivenAlwaysFFWhole() const { return m_alwFFp; }
    bool isDrivenAlwaysPlainWhole() const { return m_alwPlainp; }
    bool isDrivenClockingWhole() const { return m_clockingp; }
    bool isFtaskDriven() const { return m_ftaskDriven; }
    const AstNodeVarRef* getNodep() const { return m_nodep; }
    const AstAlways* getAlwCombp() const { return m_alwCombp; }
    const AstAlways* getAlwFFp() const { return m_alwFFp; }
    const AstAlways* getAlwPlainp() const { return m_alwPlainp; }
    const AstClocking* getClockingp() const { return m_clockingp; }
    const AstNodeFTaskRef* callNodep() const { return m_callNodep; }
};

//######################################################################
// Class for every variable we may process

class UndrivenVarEntry final {
    // MEMBERS
    AstVar* const m_varp;  // Variable this tracks
    UndrivenDriver m_driver;  // Drivers of the whole variable
    std::vector<UndrivenDriver> m_leafDrivers;  // Drivers of each leaf member, if any written
    std::vector<bool> m_bitFlags;  // Used/Driven on each subbit
    const AstNode* m_usedNotDrivenp = nullptr;  // First read before any write
    bool m_usedWhole = false;  // Whole variable has been read/observed

    // Driver counts for the port-connection MULTIDRIVEN check
    const AstNode* m_initDriverp = nullptr;  // Lowered declaration initial value
    int m_contDriverCount = 0;  // Real user continuous-assign drivers
    const AstNode* m_contDriverp = nullptr;  // First of them
    std::vector<const AstPin*> m_pinps;  // Whole-net output pin connections

    enum : uint8_t {
        FLAG_USED = 0,  // Bit has been read/observed
        FLAG_DRIVEN = 1,  // Bit has been written/driven
        FLAGS_PER_BIT = 2  // Number of flags stored for each tracked bit
    };

public:
    // CONSTRUCTORS
    explicit UndrivenVarEntry(AstVar* varp)  // Construction for when a var is used
        : m_varp{varp}
        , m_bitFlags(varp->width() * FLAGS_PER_BIT, false) {  // Need () for sized-constructor
        UINFO(9, "create " << varp);
    }
    ~UndrivenVarEntry() = default;

private:
    // METHODS
    bool bitNumOk(int bit) const {
        return bit >= 0 && (bit * FLAGS_PER_BIT < static_cast<int>(m_bitFlags.size()));
    }
    bool usedFlag(int bit) const {
        return m_usedWhole || m_bitFlags[bit * FLAGS_PER_BIT + FLAG_USED];
    }
    bool drivenFlag(int bit) const {
        return isDrivenWhole() || m_bitFlags[bit * FLAGS_PER_BIT + FLAG_DRIVEN];
    }
    int bitCount() const { return m_bitFlags.size() / FLAGS_PER_BIT; }
    bool anyBitDriven() const {
        if (isDrivenWhole()) return true;
        for (int bit = 0; bit < bitCount(); ++bit) {
            if (m_bitFlags[bit * FLAGS_PER_BIT + FLAG_DRIVEN]) return true;
        }
        return false;
    }
    void recordUsedNotDriven(const AstNode* nodep) {
        if (!m_usedNotDrivenp) m_usedNotDrivenp = nodep;
    }
    enum BitNamesWhich : uint8_t { BN_UNUSED, BN_UNDRIVEN, BN_BOTH };
    string bitNames(BitNamesWhich which) {
        string bits;
        bool prev = false;
        int msb = 0;
        // bit==-1 loops below; we do one extra iteration so end with prev=false
        for (int bit = (m_bitFlags.size() / FLAGS_PER_BIT) - 1; bit >= -1; --bit) {
            if (bit >= 0
                && ((which == BN_UNUSED && !usedFlag(bit) && drivenFlag(bit))
                    || (which == BN_UNDRIVEN && usedFlag(bit) && !drivenFlag(bit))
                    || (which == BN_BOTH && !usedFlag(bit) && !drivenFlag(bit)))) {
                if (!prev) {
                    prev = true;
                    msb = bit;
                }
            } else if (prev) {
                const AstBasicDType* const bdtypep = m_varp->basicp();
                const int lsb = bit + 1;
                if (bits != "") bits += ",";
                if (lsb == msb) {
                    bits += cvtToStr(lsb + bdtypep->lo());
                } else {
                    if (bdtypep->ascending()) {
                        bits
                            += cvtToStr(lsb + bdtypep->lo()) + ":" + cvtToStr(msb + bdtypep->lo());
                    } else {
                        bits
                            += cvtToStr(msb + bdtypep->lo()) + ":" + cvtToStr(lsb + bdtypep->lo());
                    }
                }
                prev = false;
            }
        }
        return "[" + bits + "]";
    }

public:
    void usedWhole(const AstNode* nodep) {
        UINFO(9, "set u[*] " << m_varp->name() << " " << nodep);
        if (!isDrivenWhole()) {
            for (int bit = 0; bit < bitCount(); ++bit) {
                if (!drivenFlag(bit)) {
                    recordUsedNotDriven(nodep);
                    break;
                }
            }
        }
        m_usedWhole = true;
    }
    void drivenWhole(const AstNode* nodep) {
        UINFO(9, "set d[*] " << m_varp->name() << " " << nodep);
        m_driver.drivenWhole();
    }
    UndrivenDriver& driver() { return m_driver; }
    UndrivenDriver& leafDriver(int leaf, int leafCount) {
        if (m_leafDrivers.empty()) m_leafDrivers.resize(leafCount);
        UASSERT_OBJ(leaf < static_cast<int>(m_leafDrivers.size()), m_varp, "Leaf out of range");
        return m_leafDrivers[leaf];
    }
    void setInitDriver(const AstNode* nodep) {
        if (!m_initDriverp) m_initDriverp = nodep;
    }
    void addContDriver(const AstNode* nodep) {
        ++m_contDriverCount;
        if (!m_contDriverp) m_contDriverp = nodep;
    }
    const AstNode* contDriverp() const { return m_contDriverp; }
    // Whole-net output pin; counted as a driver at report time
    void addPinDriver(const AstPin* const pinp) { m_pinps.push_back(pinp); }
    bool isDrivenWhole() const { return m_driver.isDrivenWhole(); }
    void usedBit(int bit, int width, const AstNode* nodep) {
        UINFO(9, "set u[" << (bit + width - 1) << ":" << bit << "] " << m_varp->name());
        for (int i = 0; i < width; i++) {
            if (bitNumOk(bit + i)) {
                if (!drivenFlag(bit + i)) recordUsedNotDriven(nodep);
                m_bitFlags[(bit + i) * FLAGS_PER_BIT + FLAG_USED] = true;
            }
        }
    }
    void drivenBit(int bit, int width) {
        UINFO(9, "set d[" << (bit + width - 1) << ":" << bit << "] " << m_varp->name());
        for (int i = 0; i < width; i++) {
            if (bitNumOk(bit + i)) m_bitFlags[(bit + i) * FLAGS_PER_BIT + FLAG_DRIVEN] = true;
        }
    }
    bool isUsedNotDrivenBit(int bit, int width) const {
        for (int i = 0; i < width; i++) {
            if (bitNumOk(bit + i)
                && (m_usedWhole || m_bitFlags[(bit + i) * FLAGS_PER_BIT + FLAG_USED])
                && !(isDrivenWhole() || m_bitFlags[(bit + i) * FLAGS_PER_BIT + FLAG_DRIVEN]))
                return true;
        }
        return false;
    }
    bool isUsedNotDrivenAny() const {
        return isUsedNotDrivenBit(0, m_bitFlags.size() / FLAGS_PER_BIT);
    }
    const AstNode* firstUsedNotDrivenp() const { return m_usedNotDrivenp; }
    static bool unusedMatch(AstVar* nodep) {
        const string regexp = v3Global.opt.unusedRegexp();
        if (regexp == "") return false;
        const string prettyName = nodep->prettyName();
        return VString::wildmatch(prettyName.c_str(), regexp.c_str());
    }
    // Return true if reported
    bool reportContAssInit(const UndrivenDriver& driver) const {
        const AstVar* const nodep = m_varp;
        const AstNode* const initp
            = nodep->hasUserInit() ? driver.initStaticp() : driver.initialp();
        if (initp && driver.contAssignp() && !nodep->isClassMember() && !nodep->isFuncLocal()) {
            initp->v3warn(E_CONTASSINIT, "Continuous assignment to variable with initial value: "
                                             << nodep->prettyNameQ() << '\n'
                                             << initp->warnMore()
                                             << "... Location of variable initialization\n"
                                             << initp->warnContextPrimary() << '\n'
                                             << driver.contAssignp()->warnOther()
                                             << "... Location of continuous assignment\n"
                                             << driver.contAssignp()->warnContextSecondary());
            return true;
        }
        return false;
    }
    void reportViolations() {
        // Combine bits into overall state
        AstVar* const nodep = m_varp;

        if (m_driver.initStaticp() && m_driver.procWritep() && nodep->hasUserInit()
            && !nodep->isClassMember() && !nodep->isFuncLocal()) {
            m_driver.initStaticp()->v3warn(
                PROCASSINIT,
                "Procedural assignment to declaration with initial value: "
                    << nodep->prettyNameQ() << '\n'
                    << m_driver.initStaticp()->warnMore()
                    << "... Location of variable initialization\n"
                    << m_driver.initStaticp()->warnContextPrimary() << '\n'
                    << m_driver.procWritep()->warnOther()
                    << "... Location of variable process write\n"
                    << m_driver.procWritep()->warnMore()
                    << "... Perhaps should initialize instead using a reset in this process\n"
                    << m_driver.procWritep()->warnContextSecondary());
        }
        // A leaf may be assigned continuously and another procedurally (IEEE 1800-2023 6.5)
        if (m_leafDrivers.empty()) reportContAssInit(m_driver);
        for (const UndrivenDriver& leaf : m_leafDrivers) {
            if (reportContAssInit(leaf)) break;
        }
        // Drivers no other check sees: the lowered initial value and output
        // port connections, which the DFG driver check does not lower into
        // driver logic.  Pure-Z (open-drain), inout bus, and pins whose child
        // module never drives the port were not counted above.
        if (isDriverNet(nodep) && !nodep->fileline()->warnIsOff(V3ErrorCode::MULTIDRIVEN)) {
            // A pin drives the net only if its child module drives the port;
            // decided at report time, when all child entries exist
            int pinDrivers = 0;
            const AstNode* drivingPin1p = nullptr;
            const AstNode* drivingPin2p = nullptr;
            for (const AstPin* const pinp : m_pinps) {
                const AstVar* const childVarp = pinp->modVarp();
                const UndrivenVarEntry* const childEntry
                    = reinterpret_cast<UndrivenVarEntry*>(childVarp->user1p());
                if (!childEntry || !childEntry->anyBitDriven()) continue;
                if (!drivingPin1p)
                    drivingPin1p = pinp->exprp();
                else if (!drivingPin2p)
                    drivingPin2p = pinp->exprp();
                ++pinDrivers;
            }
            const int initDrivers = m_initDriverp ? 1 : 0;
            const int contDrivers = m_contDriverCount;
            if (pinDrivers >= 1 && (initDrivers + contDrivers + pinDrivers) >= 2) {
                if (pinDrivers >= 2) {
                    nodep->v3warn(MULTIDRIVEN,
                                  "Variable driven by multiple module output ports: "
                                      << nodep->prettyNameQ() << '\n'
                                      << drivingPin1p->warnOther()
                                      << "... Location of output port connection\n"
                                      << drivingPin1p->warnContextSecondary() << '\n'
                                      << drivingPin2p->warnOther()
                                      << "... Location of other output port connection\n"
                                      << drivingPin2p->warnContextSecondary());
                } else if (initDrivers) {
                    nodep->v3warn(MULTIDRIVEN, "Variable with initial value also driven by "
                                               "module output port: "
                                                   << nodep->prettyNameQ() << '\n'
                                                   << m_initDriverp->warnOther()
                                                   << "... Location of variable initialization\n"
                                                   << m_initDriverp->warnContextPrimary() << '\n'
                                                   << drivingPin1p->warnOther()
                                                   << "... Location of output port connection\n"
                                                   << drivingPin1p->warnContextSecondary());
                } else {
                    nodep->v3warn(
                        MULTIDRIVEN,
                        "Variable driven by continuous assignment also driven by module output "
                        "port: "
                            << nodep->prettyNameQ() << '\n'
                            << contDriverp()->warnOther()
                            << "... Location of continuous assignment\n"
                            << contDriverp()->warnContextSecondary() << '\n'
                            << drivingPin1p->warnOther()
                            << "... Location of output port connection\n"
                            << drivingPin1p->warnContextSecondary());
                }
            }
        }
        if (nodep->isGenVar()) {  // Genvar
            if (!nodep->isIfaceRef() && !nodep->isUsedParam() && !unusedMatch(nodep)) {
                nodep->v3warn(UNUSEDGENVAR, "Genvar is not used: " << nodep->prettyNameQ());
                nodep->fileline()->modifyWarnOff(V3ErrorCode::UNUSEDGENVAR,
                                                 true);  // Warn only once
            }
        } else if (nodep->isParam()) {  // Parameter
            if (!nodep->isIfaceRef() && !nodep->isUsedParam() && !unusedMatch(nodep)) {
                nodep->v3warn(UNUSEDPARAM, "Parameter is not used: " << nodep->prettyNameQ());
                nodep->fileline()->modifyWarnOff(V3ErrorCode::UNUSEDPARAM,
                                                 true);  // Warn only once
            }
        } else {  // Signal
            const string varType{nodep->isFuncLocal() ? "Function variable" : "Signal"};
            const bool funcInout = nodep->isFuncLocal() && nodep->isInout();
            bool allU = true;
            bool allD = true;
            bool anyU = m_usedWhole;
            bool anyD = isDrivenWhole();
            bool anyUnotD = false;
            bool anyDnotU = false;
            bool anynotDU = false;
            for (unsigned bit = 0; bit < m_bitFlags.size() / FLAGS_PER_BIT; bit++) {
                const bool used = usedFlag(bit);
                const bool driv = drivenFlag(bit);
                allU &= used;
                anyU |= used;
                allD &= driv;
                anyD |= driv;
                anyUnotD |= used && !driv;
                anyDnotU |= !used && driv;
                anynotDU |= !used && !driv;
            }
            if (funcInout) {
                if (anyD) allU = true;
                allD = true;
            }
            if (allU) m_usedWhole = true;
            if (allD) m_driver.drivenWhole();
            // Test results
            if (nodep->isIfaceRef()) {
                // For interface top level we don't do any tracking
                // Ideally we'd report unused instance cells, but presumably a signal inside one
                // would get reported as unused
            } else if (allU && allD) {
                // It's fine
            } else if (!anyD && !anyU) {
                // UNDRIVEN is considered more serious - as is more likely a bug,
                // thus undriven+unused bits get UNUSED warnings, as they're not as buggy.
                if (!unusedMatch(nodep)) {
                    nodep->v3warn(UNUSEDSIGNAL,
                                  varType << " is not driven, nor used: " << nodep->prettyNameQ());
                    nodep->fileline()->modifyWarnOff(V3ErrorCode::UNUSEDSIGNAL,
                                                     true);  // Warn only once
                }
            } else if (allD && !anyU) {
                if (!unusedMatch(nodep)) {
                    nodep->v3warn(UNUSEDSIGNAL,
                                  varType << " is not used: " << nodep->prettyNameQ());
                    nodep->fileline()->modifyWarnOff(V3ErrorCode::UNUSEDSIGNAL,
                                                     true);  // Warn only once
                }
            } else if (!anyD && allU) {
                nodep->v3warn(UNDRIVEN, varType << " is not driven: " << nodep->prettyNameQ());
                nodep->fileline()->modifyWarnOff(V3ErrorCode::UNDRIVEN, true);  // Warn only once
            } else if (!funcInout) {
                // Bits have different dispositions
                const std::string varTypeLower = [&varType]() {
                    std::string str = varType;
                    str[0] = std::tolower(static_cast<unsigned char>(str[0]));
                    return str;
                }();
                bool setU = false;
                bool setD = false;
                if (anynotDU && !unusedMatch(nodep)) {
                    nodep->v3warn(UNUSEDSIGNAL,
                                  "Bits of " << varTypeLower << " are not driven, nor used: "
                                             << nodep->prettyNameQ() << bitNames(BN_BOTH));
                    setU = true;
                }
                if (anyDnotU && !unusedMatch(nodep)) {
                    nodep->v3warn(UNUSEDSIGNAL, "Bits of " << varTypeLower << " are not used: "
                                                           << nodep->prettyNameQ()
                                                           << bitNames(BN_UNUSED));
                    setU = true;
                }
                if (anyUnotD) {
                    nodep->v3warn(UNDRIVEN, "Bits of " << varTypeLower << " are not driven: "
                                                       << nodep->prettyNameQ()
                                                       << bitNames(BN_UNDRIVEN));
                    setD = true;
                }
                if (setU) {  // Warn only once
                    nodep->fileline()->modifyWarnOff(V3ErrorCode::UNUSEDSIGNAL, true);
                }
                if (setD) {  // Warn only once
                    nodep->fileline()->modifyWarnOff(V3ErrorCode::UNDRIVEN, true);
                }
            }
        }
    }
};

//######################################################################
// Undriven state, as a visitor of each AstNode

class UndrivenVisitor final : public VNVisitorConst {
    // NODE STATE
    // Netlist:
    //  AstVar::user1p          -> UndrivenVar* for usage var, 0=not set yet
    //  AstStructDType::user1   -> int. Number of leaf members, 0=not set yet
    //  AstMemberDType::user1   -> int. Number of the member's first leaf within its struct
    const VNUser1InUse m_inuser1;
    // Each always:
    //  AstNode::user2p         -> UndrivenVar* for usage var, 0=not set yet
    const VNUser2InUse m_inuser2;

    // STATE
    std::array<std::vector<UndrivenVarEntry*>, 3> m_entryps = {};  // Nodes to delete when finished
    bool m_inBBox = false;  // In black box; mark as driven+used
    bool m_inContAssign = false;  // In a continuous assignment
    bool m_inDeclInitAssign = false;  // The assign is a lowered declaration initializer
    bool m_inInitial = false;  // In explicit initial block
    bool m_inInitialSetup = false;  // In InitialAutomatic*/InitialStatic* assignment LHS
    bool m_inInitialStatic = false;  // In InitialStatic
    bool m_inProcAssign = false;  // In procedural assignment
    bool m_inFTaskRef = false;  // In function or task call
    bool m_inInoutOrRefPin = false;  // Connected to pin that is inout
    const AstPin* m_drivingPinp = nullptr;  // In a pin of an output port, which drives its net
    bool m_contAssignZExempt = false;  // Current continuous assign RHS may be all-Z (open-drain)
    bool m_inSelLhs = false;  // Iterating the fromp of a select (a partial write target)
    int m_memberSelLsb = 0;  // Bit offset through nested packed selections of a member
    int m_memberSelWidth = 0;  // Selected member width, or zero for a whole-member access
    const AstNodeFTask* m_taskp = nullptr;  // Current task
    const AstAlways* m_alwaysp = nullptr;  // Current always of either type
    const AstAlways* m_alwaysCombp = nullptr;  // Current always if combo, otherwise nullptr
    const AstAlways* m_alwaysFFp = nullptr;  // Current always if ff, otherwise nullptr
    const AstAlways* m_alwaysPlainp = nullptr;  // Current always if plain (not comb/ff/latch)
    const AstClocking* m_clockingp = nullptr;  // Current clocking block, otherwise nullptr

    V3UndrivenCapture* const m_capturep = nullptr;  // Capture object.  'nullptr' if disabled.

    // METHODS

    UndrivenVarEntry* getEntryp(AstVar* nodep, int which_user) {
        if (!(which_user == 1 ? nodep->user1p() : nodep->user2p())) {
            UndrivenVarEntry* const entryp = new UndrivenVarEntry{nodep};
            // UINFO(9," Associate u="<<which_user<<" "<<cvtToHex(this)<<" "<<nodep->name()<<endl);
            m_entryps[which_user].push_back(entryp);
            if (which_user == 1) {
                nodep->user1p(entryp);
            } else if (which_user == 2) {
                nodep->user2p(entryp);
            } else {
                nodep->v3fatalSrc("Bad case");
            }
            return entryp;
        } else {
            UndrivenVarEntry* const entryp = reinterpret_cast<UndrivenVarEntry*>(
                which_user == 1 ? nodep->user1p() : nodep->user2p());
            return entryp;
        }
    }

    static bool isUnpackedStruct(const AstNodeDType* const dtypep) {
        const AstStructDType* const structp = VN_CAST(dtypep->skipRefp(), StructDType);
        return structp && !structp->packed();
    }
    // Number of leaf members of the data type; anything but an unpacked struct is one leaf
    int leafCount(AstNodeDType* const dtypep) {
        if (!isUnpackedStruct(dtypep)) return 1;
        AstStructDType* const structp = VN_AS(dtypep->skipRefp(), StructDType);
        // A struct has at least one member, so a zero count means not set yet
        if (!structp->user1()) {
            int count = 0;
            for (AstMemberDType* const memberp : structp->memberspList()) {
                memberp->user1(count);
                count += leafCount(memberp->subDTypep());
            }
            structp->user1(count);
        }
        return structp->user1();
    }

    void warnAlwCombOrder(AstNodeVarRef* nodep, const AstNode* readp) {
        AstVar* const varp = nodep->varp();
        if (!varp->isParam() && !varp->isGenVar() && !varp->isUsedLoopIdx()
            && !varp->ignoreSchedWrite()
            && !m_inBBox  // We may have falsely considered a SysIgnore as a driver
            && !VN_IS(nodep, VarXRef)  // Xrefs might point at two different instances
            && !varp->fileline()->warnIsOff(
                V3ErrorCode::ALWCOMBORDER)) {  // Warn only once per variable
            nodep->v3warn(ALWCOMBORDER,
                          "always_comb reads "
                              << nodep->prettyNameQ()
                              << " before assigning it later in the same block; behavior "
                                 "may imply latch/state-like behavior and is not purely "
                                 "combinational"
                              << (readp ? "\n" + readp->warnOther()
                                              + "... Location of earlier read\n"
                                              + readp->warnContextSecondary()
                                        : ""));
            varp->fileline()->modifyWarnOff(V3ErrorCode::ALWCOMBORDER,
                                            true);  // Complain just once for any usage
        }
    }
    // A driver that may produce Z is not a definite conflict: a pure-Z
    // constant, or a Z on a conditional's data path (the open-drain idiom);
    // a Z in a comparison/argument never reaches the net; partially-Z counts
    static bool isZDataPath(AstNodeExpr* nodep) {
        if (const AstConst* const constp = VN_CAST(nodep, Const)) return constp->num().hasZ();
        if (const AstCond* const condp = VN_CAST(nodep, Cond))
            return isZDataPath(condp->thenp()) || isZDataPath(condp->elsep());
        return false;
    }
    static bool isZExemptDriver(AstNodeExpr* nodep) {
        if (const AstConst* const constp = VN_CAST(nodep, Const)) return constp->num().isAllZ();
        return isZDataPath(nodep);
    }
    // A continuous-assign write to a driver net, not Z-exempt and not the
    // net's own lowered declaration initializer, counts as a driver. The
    // read-ref, Z-exempt, and decl-init arcs are untaken in coverage: no
    // test case routes those combinations to this helper.
    bool isContDriver(const AstNodeVarRef* const refp) const {
        return refp->access().isWriteOrRW() && isDriverNet(refp->varp()) && m_inContAssign
               && !m_contAssignZExempt && !m_inDeclInitAssign;
    }
    // A clocking block 'output' is an additional driver of the signal it names.
    // The conflict is found from whichever driver is reached second.
    bool clockingDrivesOther(const UndrivenDriver& driver, bool otherWriteIsStaticInit) const {
        const bool otherIsExplicitProc
            = driver.isDrivenAlwaysCombWhole() || driver.isDrivenAlwaysFFWhole();
        return m_clockingp && !otherIsExplicitProc && !otherWriteIsStaticInit
               && m_clockingp != driver.getClockingp();
    }
    bool otherDrivesClocking(const UndrivenDriver& driver) const {
        return !m_clockingp && !m_alwaysCombp && !m_alwaysFFp && !m_inInitialStatic
               && driver.isDrivenClockingWhole();
    }
    // A continuous assignment contending with a clocking block 'output' is an
    // unambiguous driver conflict. Multiple clocking blocks may drive the same
    // signal, the last drive wins (IEEE 1800-2023 14.16.2).
    bool warnClockingDriven(const AstNodeVarRef* const nodep, const UndrivenDriver& driver,
                            const AstNode* otherWritep, bool otherWriteIsStaticInit) {
        bool warned = false;
        if (clockingDrivesOther(driver, otherWriteIsStaticInit)
            && otherWritep == driver.contAssignp()) {
            nodep->v3warn(MULTIDRIVEN,
                          "Variable written to in clocking block also driven by continuous "
                          "assignment"
                              << " (IEEE 1800-2023 14.3): " << nodep->prettyNameQ() << '\n'
                              << nodep->warnOther() << '\n'
                              << nodep->warnContextPrimary() << '\n'
                              << otherWritep->warnOther()
                              << "... Location of continuous assignment\n"
                              << otherWritep->warnContextSecondary());
            warned = true;
        }
        if (otherDrivesClocking(driver) && m_inContAssign) {
            nodep->v3warn(MULTIDRIVEN,
                          "Variable driven by continuous assignment also written to in "
                          "clocking block"
                              << " (IEEE 1800-2023 14.3): " << nodep->prettyNameQ() << '\n'
                              << nodep->warnOther() << '\n'
                              << nodep->warnContextPrimary() << '\n'
                              << otherWritep->warnOther()
                              << "... Location of clocking block output\n"
                              << otherWritep->warnContextSecondary());
            warned = true;
        }
        return warned;
    }
    // Driving a signal from both a clocking block and a plain process is a deliberate
    // idiom in some testbenches, as with the plain always conflicts above.
    bool warnClockingDrivenProc(const AstNodeVarRef* const nodep, const UndrivenDriver& driver,
                                const AstNode* otherWritep, bool otherWriteIsStaticInit) {
        bool warned = false;
        if (clockingDrivesOther(driver, otherWriteIsStaticInit) && !driver.getClockingp()
            && otherWritep != driver.contAssignp()) {
            nodep->v3warn(MULTIDRIVENPROC,
                          "Variable written to in clocking block also written by another "
                          "process"
                              << " (IEEE 1800-2023 14.3): " << nodep->prettyNameQ() << '\n'
                              << nodep->warnOther() << '\n'
                              << nodep->warnContextPrimary() << '\n'
                              << otherWritep->warnOther() << "... Location of other write\n"
                              << otherWritep->warnContextSecondary());
            warned = true;
        }
        if (otherDrivesClocking(driver) && !m_inContAssign) {
            nodep->v3warn(MULTIDRIVENPROC,
                          "Variable written to in process also written to in clocking block"
                              << " (IEEE 1800-2023 14.3): " << nodep->prettyNameQ() << '\n'
                              << nodep->warnOther() << '\n'
                              << nodep->warnContextPrimary() << '\n'
                              << otherWritep->warnOther()
                              << "... Location of clocking block output\n"
                              << otherWritep->warnContextSecondary());
            warned = true;
        }
        return warned;
    }

    // Warn if the write by nodep conflicts with an earlier write tracked by driver.
    // Return true if warned.
    bool warnMultidriven(const AstNodeVarRef* const nodep, const UndrivenDriver& driver,
                         bool ftaskDef) {
        bool warned = false;
        const AstNodeVarRef* const otherVarRefp = driver.getNodep();
        const AstNode* const otherWritep
            = otherVarRefp ? static_cast<const AstNode*>(otherVarRefp) : driver.callNodep();
        const bool sameFileLine = otherVarRefp && nodep->fileline() == otherVarRefp->fileline();
        // Preconditions shared by MULTIDRIVEN and MULTIDRIVENPROC.
        const bool multidrivenCommon = driver.isDrivenWhole() && !m_inBBox
                                       && !VN_IS(nodep, VarXRef)
                                       && !VN_IS(nodep->dtypep()->skipRefp(), UnpackArrayDType)
                                       && !sameFileLine && !driver.isUnderGen() && otherWritep
                                       && !driver.isFtaskDriven() && !ftaskDef && !m_inSelLhs;
        // The two warnings are gated independently on the variable
        // declaration's fileline, as v3warn suppression will check
        // the driving fileline and still warn even if the warning
        // was suppressed with lint_off at the declaration.
        const bool otherWriteIsStaticInit
            = nodep->varp()->hasUserInit() && otherWritep == driver.initStaticp();
        if (multidrivenCommon && !nodep->varp()->fileline()->warnIsOff(V3ErrorCode::MULTIDRIVEN)) {
            if (m_alwaysCombp
                && (!driver.isDrivenAlwaysCombWhole()
                    || (m_alwaysCombp != driver.getAlwCombp()
                        && m_alwaysCombp->fileline() != driver.getAlwCombp()->fileline()))) {
                nodep->v3warn(MULTIDRIVEN,
                              "Variable written to in always_comb also written by other process"
                                  << " (IEEE 1800-2023 9.2.2.2): " << nodep->prettyNameQ() << '\n'
                                  << nodep->warnOther() << '\n'
                                  << nodep->warnContextPrimary() << '\n'
                                  << otherWritep->warnOther() << "... Location of other write\n"
                                  << otherWritep->warnContextSecondary());
                warned = true;
            }
            if (!m_alwaysCombp && driver.isDrivenAlwaysCombWhole()) {
                nodep->v3warn(MULTIDRIVEN,
                              "Variable also written to in always_comb"
                                  << " (IEEE 1800-2023 9.2.2.2): " << nodep->prettyNameQ() << '\n'
                                  << nodep->warnOther() << '\n'
                                  << nodep->warnContextPrimary() << '\n'
                                  << otherWritep->warnOther()
                                  << "... Location of always_comb write\n"
                                  << otherWritep->warnContextSecondary());
                warned = true;
            }
            if (m_alwaysFFp && !otherWriteIsStaticInit
                && (!driver.isDrivenAlwaysFFWhole()
                    || (m_alwaysFFp != driver.getAlwFFp()
                        && m_alwaysFFp->fileline() != driver.getAlwFFp()->fileline()))) {
                nodep->v3warn(MULTIDRIVEN,
                              "Variable written to in always_ff also written by other process"
                                  << " (IEEE 1800-2023 9.2.2.4): " << nodep->prettyNameQ() << '\n'
                                  << nodep->warnOther() << '\n'
                                  << nodep->warnContextPrimary() << '\n'
                                  << otherWritep->warnOther() << "... Location of other write\n"
                                  << otherWritep->warnContextSecondary());
                warned = true;
            }
            if (!m_alwaysFFp && !m_inInitialStatic && driver.isDrivenAlwaysFFWhole()) {
                nodep->v3warn(MULTIDRIVEN,
                              "Variable also written to in always_ff"
                                  << " (IEEE 1800-2023 9.2.2.4): " << nodep->prettyNameQ() << '\n'
                                  << nodep->warnOther() << '\n'
                                  << nodep->warnContextPrimary() << '\n'
                                  << otherWritep->warnOther()
                                  << "... Location of always_ff write\n"
                                  << otherWritep->warnContextSecondary());
                warned = true;
            }
            warned |= warnClockingDriven(nodep, driver, otherWritep, otherWriteIsStaticInit);
        }
        if (multidrivenCommon && !nodep->varp()->isUsedLoopIdx()
            && !nodep->varp()->fileline()->warnIsOff(V3ErrorCode::MULTIDRIVENPROC)) {
            // Two plain always blocks driving the whole signal: legal
            // SystemVerilog, but a driver conflict for synthesis. The
            // always_ff/always_comb cases above already cover mixes with
            // an explicit process, so only warn for plain+plain here.
            const AstAlways* const otherAlwaysp = driver.getAlwPlainp();
            if (m_alwaysPlainp && driver.isDrivenAlwaysPlainWhole()
                && m_alwaysPlainp != otherAlwaysp
                && m_alwaysPlainp->fileline() != otherAlwaysp->fileline()) {
                nodep->v3warn(MULTIDRIVENPROC,
                              "Variable written to in always block also written by another always "
                              "block: "
                                  << nodep->prettyNameQ() << '\n'
                                  << nodep->warnOther() << '\n'
                                  << nodep->warnContextPrimary() << '\n'
                                  << otherWritep->warnOther() << "... Location of other write\n"
                                  << otherWritep->warnContextSecondary());
                warned = true;
            }
            warned |= warnClockingDrivenProc(nodep, driver, otherWritep, otherWriteIsStaticInit);
        }
        return warned;
    }
    // Track the write by nodep as a driver
    void recordDriven(const AstNodeVarRef* const nodep, UndrivenDriver& driver, bool ftaskDef) {
        if (!m_inInitialSetup || nodep->varp()->hasUserInit()) {
            // Else don't count default initialization as a driver to a net/variable
            driver.drivenWhole(nodep, ftaskDef);
        }
        if (m_alwaysCombp && driver.isDrivenAlwaysCombWhole()
            && m_alwaysCombp != driver.getAlwCombp()
            && m_alwaysCombp->fileline() == driver.getAlwCombp()->fileline())
            driver.underGenerate();
        if (m_alwaysCombp) driver.drivenAlwaysCombWhole(m_alwaysCombp);
        if (m_alwaysFFp) driver.drivenAlwaysFFWhole(m_alwaysFFp);
        if (m_alwaysPlainp) driver.drivenAlwaysPlainWhole(m_alwaysPlainp);
        if (m_clockingp) driver.drivenClockingWhole(m_clockingp);
        recordAssigned(nodep, driver);
    }
    // Track the kind of assignment that nodep is written by
    void recordAssigned(const AstNodeVarRef* const nodep, UndrivenDriver& driver) {
        if (nodep->access().isWriteOrRW() && !VN_IS(nodep, VarXRef)) {
            // Ignoring xrefs as the initial and assignment to track might refer to two
            // different instances.  Ideally all of V3Undriven would move after V3Scope,
            // then could use VarScope tracking instead.
            if (m_inInitialStatic && !driver.initStaticp()) driver.initStaticp(nodep);
            if (m_inInitial && !driver.initialp()) driver.initialp(nodep);
            if (m_inContAssign && !driver.contAssignp()) driver.contAssignp(nodep);
            if (m_alwaysp && m_inProcAssign && !driver.procWritep()) driver.procWritep(nodep);
        }
    }

    void drivenViaCall(const AstNodeFTaskRef* const nodep, UndrivenDriver& driver) {
        driver.drivenViaCall(nodep);
        if (m_alwaysCombp) driver.drivenAlwaysCombWhole(m_alwaysCombp);
        if (m_alwaysFFp) driver.drivenAlwaysFFWhole(m_alwaysFFp);
    }

    // VISITORS
    void visit(AstVar* nodep) override {
        const bool funcInout = nodep->isFuncLocal() && nodep->isInout();
        for (int usr = 1; usr < (m_alwaysCombp ? 3 : 2); ++usr) {
            // For assigns and non-combo always, do just usr==1, to look
            // for module-wide undriven etc.
            // For combo always, run both usr==1 for above, and also
            // usr==2 for always-only checks.
            UndrivenVarEntry* const entryp = getEntryp(nodep, usr);
            if ((nodep->isNonOutput() && !funcInout) || nodep->isSigPublic()
                || nodep->hasUserInit() || nodep->isSigUserRWPublic()
                || (m_taskp && (m_taskp->dpiImport() || m_taskp->dpiExport()))) {
                entryp->drivenWhole(nodep);
            }
            if ((nodep->isWritable() && !funcInout) || nodep->isSigPublic()
                || nodep->isSigUserRWPublic() || nodep->isSigUserRdPublic()
                || (m_taskp && (m_taskp->dpiImport() || m_taskp->dpiExport()))) {
                entryp->usedWhole(nodep);
            }
            if (nodep->valuep()) entryp->drivenWhole(nodep->valuep());
        }
        // Discover variables used in bit definitions, etc
        iterateChildrenConst(nodep);
    }
    void visit(AstArraySel* nodep) override { visitArraySel(nodep); }
    void visit(AstSliceSel* nodep) override { visitArraySel(nodep); }
    void visitArraySel(AstNode* const nodep) {
        // Arrays are rarely constant assigned, so for now we punt and do all entries
        VL_RESTORER(m_inSelLhs);
        m_inSelLhs = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstStructSel* nodep) override {
        // Walk the chain of struct selects to find the leaves selected of its variable
        int first = 0;  // First leaf selected
        int count = 0;  // Number of leaves selected, or zero for the whole variable
        AstNodeExpr* basep = nodep;
        while (const AstStructSel* const selp = VN_CAST(basep, StructSel)) {
            if (isUnpackedStruct(selp->fromp()->dtypep())) {
                leafCount(selp->fromp()->dtypep());  // Sets the member's first leaf
                if (!count) count = leafCount(selp->dtypep());
                first += selp->memberp()->user1();
            } else {
                // Members of a union overlap, so the union is one leaf
                first = 0;
                count = 0;
            }
            basep = selp->fromp();
        }
        if (AstNodeVarRef* const refp = VN_CAST(basep, NodeVarRef)) {
            visitVarRef(refp, first, count);
        } else {
            iterateConst(basep);
        }
    }
    void visit(AstMemberRef* nodep) override {
        // The selected field is not a VarRef child; track it separately from the object handle.
        // Only user1: user2 tracks per-always_comb order, but this field declaration
        // is shared across class instances, so field-only tracking lacks object identity.
        UndrivenVarEntry* const entryp = getEntryp(nodep->varp(), 1);
        if (m_inBBox || nodep->access().isWriteOrRW()) {
            if (m_memberSelWidth) {
                entryp->drivenBit(m_memberSelLsb, m_memberSelWidth);
            } else {
                entryp->drivenWhole(nodep);
            }
        }
        if (m_inBBox || nodep->access().isReadOrRW()) {
            if (m_memberSelWidth) {
                entryp->usedBit(m_memberSelLsb, m_memberSelWidth, nodep);
            } else {
                entryp->usedWhole(nodep);
            }
        }
        // The object's own fields and indices are independent of this field's bit range.
        VL_RESTORER(m_memberSelWidth);
        m_memberSelWidth = 0;
        iterateChildrenConst(nodep);
    }
    void visit(AstSel* nodep) override {
        AstNodeVarRef* const varrefp = VN_CAST(nodep->fromp(), NodeVarRef);
        AstConst* const constp = VN_CAST(nodep->lsbp(), Const);
        const bool constSel = varrefp && constp && !constp->num().isFourState();
        // A select of the whole vector has the whole vector as its longest static
        // prefix (IEEE 1800-2023 11.5.3), so treat it as a whole-variable access.
        // Aggregate selects come from member accesses and stay per-bit.
        const bool wholeSel = constSel && constp->toUInt() == 0
                              && nodep->width() == varrefp->varp()->width()
                              && !VN_IS(nodep->fromp()->dtypep()->skipRefp(), NodeUOrStructDType);
        if (wholeSel) {
            iterateConst(nodep->fromp());
            return;
        }
        if (constSel) {
            for (int usr = 1; usr < (m_alwaysCombp ? 3 : 2); ++usr) {
                UndrivenVarEntry* const entryp = getEntryp(varrefp->varp(), usr);
                const int lsb = constp->toUInt();
                if (m_inBBox || varrefp->access().isWriteOrRW()) {
                    // Don't warn if already driven earlier as "a=0; if(a) a=1;" is fine.
                    if (usr == 2 && m_alwaysCombp
                        && entryp->isUsedNotDrivenBit(lsb, nodep->width())) {
                        UINFO(9, " Select.  Entryp=" << cvtToHex(entryp));
                        warnAlwCombOrder(varrefp, entryp->firstUsedNotDrivenp());
                    }
                    entryp->drivenBit(lsb, nodep->width());
                    // Partial-range continuous assigns count as drivers too
                    if (usr == 1 && isContDriver(varrefp)) entryp->addContDriver(varrefp);
                }
                if (m_inBBox || !varrefp->access().isWriteOrRW())
                    entryp->usedBit(lsb, nodep->width(), varrefp);
            }
        } else {
            // skip over static longest static prefix
            {
                VL_RESTORER(m_memberSelWidth);
                m_memberSelWidth = 0;
                iterateConst(nodep->lsbp());
            }
            VL_RESTORER(m_memberSelLsb);
            VL_RESTORER(m_memberSelWidth);
            // The width is known, but an X/Z LSB has no definite offset for toUInt().
            // Track it like a dynamic index rather than claiming a specific bit range.
            if (constp && !constp->num().isFourState()
                && (VN_IS(nodep->fromp(), Sel) || VN_IS(nodep->fromp(), MemberRef))) {
                m_memberSelLsb = constp->toUInt() + (m_memberSelWidth ? m_memberSelLsb : 0);
                if (!m_memberSelWidth) m_memberSelWidth = nodep->width();
            } else {
                // A dynamic select may access any bit of its constant prefix.
                m_memberSelWidth = 0;
            }
            VL_RESTORER(m_inSelLhs);
            m_inSelLhs = !V3Width::selectNonConstantRecurse(nodep->lsbp(), /*inSel=*/true);
            iterateConst(nodep->fromp());
        }
    }
    void visit(AstNodeVarRef* nodep) override { visitVarRef(nodep, 0, 0); }
    // Any variable; leafCount leaves from leafFirst are selected, or the whole if zero
    void visitVarRef(AstNodeVarRef* const nodep, int leafFirst, int leafCount) {
        if (nodep->access().isWriteOrRW()
            && !VN_IS(nodep, VarXRef)) {  // Ignore interface variables and similar ugly items
            if (m_inProcAssign && !nodep->varp()->varType().isProcAssignable()
                && !nodep->varp()->isDeclTyped()  //
                // A ref port is a variable, even without a data type (IEEE 1800-2023 23.2.2.3)
                && !(nodep->varp()->isRef() && !nodep->varp()->isNet())  //
                && !nodep->varp()->isClassMember() && !nodep->varp()->isFuncLocal()) {
                nodep->v3warn(PROCASSWIRE, "Procedural assignment to wire, perhaps intended var"
                                               << " (IEEE 1800-2023 6.5): "
                                               << nodep->prettyNameQ());
            } else if (m_inContAssign && !nodep->fileline()->language().systemVerilog()
                       && (!nodep->varp()->varType().isContAssignable()
                           // A port declared with a data type, e.g. 'output reg', is a variable
                           || (nodep->varp()->varType().isPort()
                               && nodep->varp()->isDeclTyped()))) {
                nodep->v3warn(CONTASSREG,
                              "Continuous assignment to reg, perhaps intended wire"
                                  << " (IEEE 1364-2005 6.1; Verilog only, legal in SV): "
                                  << nodep->prettyNameQ());
            }
            if (m_inFTaskRef && nodep->varp()->varType().isNet()) {
                nodep->v3warn(
                    PROCASSWIRE,
                    "Passed wire on output or inout subroutine argument, expected expression that "
                    "is valid on the left hand side of a procedural assignment"
                        << " (IEEE 1800-2023 13.5): " << nodep->prettyNameQ());
            }
        }

        // If writeSummary is enabled, task/function definitions are treated as non-executed.
        // Remember that anything driven here doesn't count toward MULTIDRIVEN.
        bool ftaskDef = false;
        if (m_taskp && !m_alwaysp && !m_inContAssign && !m_inInitialStatic && !m_inBBox
            && !m_taskp->dpiExport()) {
            AstVar* const retVarp = m_taskp->fvarp();
            if (!retVarp || nodep->varp() != retVarp) ftaskDef = true;
        }

        for (int usr = 1; usr < (m_alwaysCombp ? 3 : 2); ++usr) {
            UndrivenVarEntry* const entryp = getEntryp(nodep->varp(), usr);
            const bool fdrv = nodep->access().isWriteOrRW()
                              && nodep->varp()->attrFileDescr();  // FD's are also being read from
            if (m_inBBox || nodep->access().isWriteOrRW()) {
                if (usr == 2 && m_alwaysCombp && entryp->isUsedNotDrivenAny()) {
                    UINFO(9, " Full bus.  Entryp=" << cvtToHex(entryp));
                    warnAlwCombOrder(nodep, entryp->firstUsedNotDrivenp());
                }
                if (usr == 1 && isUnpackedStruct(nodep->dtypep())) {
                    // Check and track each leaf member written, warning only once
                    const int leaves = this->leafCount(nodep->dtypep());
                    const bool whole = !leafCount || ftaskDef;
                    const int beginLeaf = whole ? 0 : leafFirst;
                    const int endLeaf = whole ? leaves : leafFirst + leafCount;
                    bool warned = false;
                    for (int leaf = beginLeaf; leaf < endLeaf; ++leaf) {
                        UndrivenDriver& driver = entryp->leafDriver(leaf, leaves);
                        if (m_inSelLhs) {
                            recordAssigned(nodep, driver);
                        } else {
                            if (!warned) warned = warnMultidriven(nodep, driver, ftaskDef);
                            recordDriven(nodep, driver, ftaskDef);
                        }
                    }
                } else {
                    warnMultidriven(nodep, entryp->driver(), ftaskDef);
                }
                recordDriven(nodep, entryp->driver(), ftaskDef);
            }
            if ((!m_inInitialSetup || nodep->varp()->hasUserInit())
                && (m_inBBox || nodep->access().isReadOrRW()
                    || fdrv
                    // Inouts have only isWrite set, as we don't have more
                    // information and operating on module boundary, treat as
                    // both read and writing
                    || m_inInoutOrRefPin))
                entryp->usedWhole(nodep);
            // Count the net's drivers: only write refs qualify, since the
            // flagged assign's RHS may reference (read) other nets
            if (usr == 1 && nodep->access().isWriteOrRW() && isDriverNet(nodep->varp())) {
                if (m_inContAssign && !m_contAssignZExempt) {
                    if (m_inDeclInitAssign)
                        entryp->setInitDriver(nodep);
                    else if (isContDriver(nodep))  // always true: caller gated all conditions
                        entryp->addContDriver(nodep);
                }
                if (m_drivingPinp && m_drivingPinp->exprp() == nodep)
                    entryp->addPinDriver(m_drivingPinp);
            }
        }
    }

    // Don't know what black boxed calls do, assume in+out
    void visit(AstSysIgnore* nodep) override {
        VL_RESTORER(m_inBBox);
        m_inBBox = true;
        iterateChildrenConst(nodep);
    }

    void visit(AstAssign* nodep) override {
        VL_RESTORER(m_inProcAssign);
        m_inProcAssign = true;
        {
            VL_RESTORER(m_inInitialSetup);
            m_inInitialSetup = false;
            iterateConst(nodep->rhsp());
        }
        iterateConst(nodep->lhsp());
    }
    void visit(AstAssignDly* nodep) override {
        VL_RESTORER(m_inProcAssign);
        m_inProcAssign = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstAssignForce* nodep) override {
        iterateConst(nodep->rhsp());
        VL_RESTORER(m_inInitial);
        m_inInitial = false;
        iterateConst(nodep->lhsp());
    }
    void visit(AstAssignW* nodep) override {
        VL_RESTORER(m_inContAssign);
        m_inContAssign = true;
        VL_RESTORER(m_contAssignZExempt);
        m_contAssignZExempt = isZExemptDriver(nodep->rhsp());
        // The flagged assign is the net's lowered declaration initializer
        VL_RESTORER(m_inDeclInitAssign);
        m_inDeclInitAssign = nodep->declInit();
        iterateChildrenConst(nodep);
    }
    void visit(AstRelease* nodep) override {
        VL_RESTORER(m_inInitial);
        m_inInitial = false;
        iterateConst(nodep->lhsp());
    }
    void visit(AstInitial* nodep) override {
        VL_RESTORER(m_inInitial);
        m_inInitial = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialAutomatic* nodep) override {
        VL_RESTORER(m_inInitialSetup);
        m_inInitialSetup = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialAutomaticStmt* nodep) override {
        VL_RESTORER(m_inInitialSetup);
        m_inInitialSetup = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialStatic* nodep) override {
        VL_RESTORER(m_inInitialStatic);
        m_inInitialStatic = true;
        VL_RESTORER(m_inInitialSetup);
        m_inInitialSetup = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialStaticStmt* nodep) override {
        VL_RESTORER(m_inInitialSetup);
        m_inInitialSetup = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstAlways* nodep) override {
        VL_RESTORER(m_alwaysp);
        VL_RESTORER(m_alwaysCombp);
        VL_RESTORER(m_alwaysFFp);
        VL_RESTORER(m_alwaysPlainp);
        AstNode::user2ClearTree();
        m_alwaysp = nodep;
        if (nodep->keyword() == VAlwaysKwd::ALWAYS_COMB) {
            UINFO(9, "   " << nodep);
            m_alwaysCombp = nodep;
        } else {
            m_alwaysCombp = nullptr;
        }
        m_alwaysFFp = nodep->keyword() == VAlwaysKwd::ALWAYS_FF ? nodep : nullptr;
        m_alwaysPlainp
            = nodep->keyword() == VAlwaysKwd::ALWAYS || nodep->keyword() == VAlwaysKwd::ALWAYS_STAR
                  ? nodep
                  : nullptr;
        iterateChildrenConst(nodep);
        if (nodep->keyword() == VAlwaysKwd::ALWAYS_COMB) UINFO(9, "   Done " << nodep);
    }
    void visit(AstClocking* nodep) override {
        VL_RESTORER(m_clockingp);
        m_clockingp = nodep;
        iterateChildrenConst(nodep);
    }

    void visit(AstNodeFTaskRef* nodep) override {
        VL_RESTORER(m_inFTaskRef);
        m_inFTaskRef = true;

        iterateChildrenConst(nodep);

        if (!m_capturep) return;

        // If writeSummary is enabled, task/function definitions are treated as non-executed.
        // Do not apply writeSummary at calls inside a task definition, or they will look like
        // independent drivers (phantom MULTIDRIVEN).
        const bool inExecutedContext
            = !(m_taskp && !m_alwaysp && !m_inContAssign && !m_inInitialStatic && !m_inBBox
                && !m_taskp->dpiExport());

        if (!inExecutedContext) return;

        AstNodeFTask* const calleep = nodep->taskp();
        if (!calleep) return;

        const auto& vars = m_capturep->writeSummary(calleep);
        for (AstVar* const varp : vars) {
            for (int usr = 1; usr < (m_alwaysCombp ? 3 : 2); ++usr) {
                UndrivenVarEntry* const entryp = getEntryp(varp, usr);
                drivenViaCall(nodep, entryp->driver());
                if (usr == 1 && isUnpackedStruct(varp->dtypep())) {
                    // A call has no member detail, so it drives every leaf
                    const int leaves = leafCount(varp->dtypep());
                    for (int leaf = 0; leaf < leaves; ++leaf) {
                        drivenViaCall(nodep, entryp->leafDriver(leaf, leaves));
                    }
                }
            }
        }
    }

    void visit(AstNodeFTask* nodep) override {
        VL_RESTORER(m_taskp);
        m_taskp = nodep;
        iterateChildrenConst(nodep);
    }
    void visit(AstPin* nodep) override {
        VL_RESTORER(m_inInoutOrRefPin);
        m_inInoutOrRefPin = nodep->modVarp()->isInoutOrRef();
        // Only output pins count as drivers; inout pins are bus connections
        VL_RESTORER(m_drivingPinp);
        m_drivingPinp = nodep->modVarp()->direction().isOutput() ? nodep : nullptr;
        iterateChildrenConst(nodep);
    }

    // Until we support tables, primitives will have undriven and unused I/Os
    void visit(AstPrimitive*) override {}

    // Coverage artifacts etc shouldn't count as a sink
    void visit(AstNodeCoverDecl*) override {}
    void visit(AstCoverInc*) override {}
    void visit(AstCoverToggle*) override {}
    void visit(AstRtmdHier*) override {}  // Descriptors are not a sink for UNUSED warnings

    // iterate
    void visit(AstConst* nodep) override {}
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    // CONSTRUCTORS
    explicit UndrivenVisitor(AstNetlist* nodep, V3UndrivenCapture* capturep)
        : m_capturep{capturep} {
        iterateConst(nodep);
    }

    ~UndrivenVisitor() override {
        for (UndrivenVarEntry* ip : m_entryps[1]) ip->reportViolations();
        for (int usr = 1; usr < 3; ++usr) {
            for (UndrivenVarEntry* ip : m_entryps[usr]) delete ip;
        }
    }
};

//######################################################################
// Undriven class functions

void V3Undriven::undrivenAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");

    V3UndrivenCapture capture{nodep};
    { UndrivenVisitor{nodep, &capture}; }

    if (v3Global.opt.stats()) V3Stats::statsStage("undriven");
}
