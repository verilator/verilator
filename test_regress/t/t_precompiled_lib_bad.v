// DESCRIPTION: Verilator: malformed lib_config pragma
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// Not a --link file, so this pragma shouldn't be here
/*verilator precompiled_lib_prefix some_prefix*/

module T;
endmodule
