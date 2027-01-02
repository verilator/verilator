// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************

#include "TestVpi.h"
#include "vpi_user.h"

static vpiHandle handleByName(const char* namep) {
    return vpi_handle_by_name(const_cast<PLI_BYTE8*>(namep), nullptr);
}

extern "C" int vpi_get_int(const char* namep) {
    const TestVpiHandle handle = handleByName(namep);
    s_vpi_value value{};
    value.format = vpiIntVal;
    vpi_get_value(handle, &value);
    return value.value.integer;
}

static void put(const char* namep, int integer, PLI_INT32 flags) {
    const TestVpiHandle handle = handleByName(namep);
    s_vpi_value value{};
    value.format = vpiIntVal;
    value.value.integer = integer;
    vpi_put_value(handle, &value, nullptr, flags);
}

extern "C" void vpi_put_int(const char* namep, int value) { put(namep, value, vpiNoDelay); }
extern "C" void vpi_force_int(const char* namep, int value) { put(namep, value, vpiForceFlag); }
extern "C" void vpi_release_int(const char* namep) { put(namep, 0, vpiReleaseFlag); }
