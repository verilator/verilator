// ======================================================================
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Christian Hecken
// SPDX-License-Identifier: CC0-1.0
// ======================================================================

// DESCRIPTION: Scope hierarchy map clearing upon VerilatedModel destruction
//
// VerilatedImp::s() is a VerilatedImpData singleton that contains an m_hierMap
// whose keys are pointers to VerilatedScope objects. Because it is a
// singleton, it is not automatically destroyed together with the
// VerilatedModel, so this test checks that the VerilatedSyms destructor that is
// invoked upon the VerilatedModel's destruction clears the keys from the map.

// Workaround to be able to include verilated_imp.h, needed to directly test the hierarchy map
#define VERILATOR_VERILATED_CPP_
#include "verilated_imp.h"
#include <verilated.h>

#include "TestVpi.h"
#include VM_PREFIX_INCLUDE
#include "Vt_vpi_hierarchy_clear__Syms.h"

#include <memory>

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);

    const VM_PREFIX other{contextp.get(), "other"};
    Vt_vpi_hierarchy_clear__Syms* const symsp = other.rootp->vlSymsp;
    CHECK_RESULT_NZ(symsp->__Vscopep_t__sub);
    CHECK_RESULT(symsp->__Vscopep_t__sub, contextp->scopeFind("other.t.sub"));
    VerilatedScope additionalScope{symsp,
                                   symsp->name(),
                                   "t.additional",
                                   "additional",
                                   "Additional",
                                   -12,
                                   VerilatedScope::SCOPE_MODULE};

    {
        // Construct and destroy
        const std::unique_ptr<VM_PREFIX> topp{
            new VM_PREFIX{contextp.get(),
                          // Note null name - we're flattening it out
                          ""}};

        // Insert additional scope into map for the first topp
        VerilatedImp::hierarchyAdd(&additionalScope, nullptr);
        const bool scopeFound = (VerilatedImp::hierarchyMap()->find(&additionalScope)
                                 != VerilatedImp::hierarchyMap()->end());
        CHECK_RESULT_NZ(scopeFound);  // NOLINT(concurrency-mt-unsafe)
    }

    // Test second construction
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get(),
                                                        // Note null name - we're flattening it out
                                                        ""}};

    // Do not insert additionalScope this time, so it should not be present in the map any more
    const bool scopeFound = (VerilatedImp::hierarchyMap()->find(&additionalScope)
                             != VerilatedImp::hierarchyMap()->end());
    CHECK_RESULT_Z(scopeFound);  // NOLINT(concurrency-mt-unsafe)

    return 0;
}
