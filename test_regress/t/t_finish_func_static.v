// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;

  bit did_finish;
  int after_finish;  // Statements executed after $finish

  function bit do_finish();
    did_finish = 1;
    $finish;
    return 1;
  endfunction

  initial begin
    // Static initializers execute before any initial block
    static bit a = do_finish();
    static logic [31:0] b;
    static logic [31:0] c;
    after_finish += a ? 0 : (b + c);
  end

  final begin
    `checkd(did_finish, 1);
    `checkd(after_finish, 0);
    $write("*-* All Finished *-*\n");
  end

endmodule
