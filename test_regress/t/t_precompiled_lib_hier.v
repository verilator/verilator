// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Uses the linked library from within a hierarchical block
module sub (
    input int by,
    output int got
);
  /*verilator hier_block*/
  initial begin
    `checkd(cls::count, 5);
    cls::bump();
    `checkd(pkg_only::counter, 3);
    pkg_only::bump(cls::count + by);
    got = pkg_only::counter;
  end
endmodule

module t;
  int got;
  sub u_sub (
      .by(2),
      .got(got)
  );

  initial begin
    `checkd(cls::is_toggled(), 1);
    cls::turn_off_toggle();
    `checkd(cls::is_toggled(), 0);
  end

  always @(got) begin
    `checkd(got, 11);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
