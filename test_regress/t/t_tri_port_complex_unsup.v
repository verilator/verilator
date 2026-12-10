// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

interface unsup_if;
  wire d;
endinterface

// verilator lint_off USEBEFOREDECL
module via_unsup (
  .a(w),
  .b(w)
);
  inout w;
  wire w;
endmodule
// verilator lint_on USEBEFOREDECL

module t;
  unsup_if ifc ();
  wire pad;
  assign pad = 1'b0;
  via_unsup u (
    .a(ifc.d),
    .b(pad)
  );
endmodule
