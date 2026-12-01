// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  function automatic string broken_case(input string some_string);
    case (some_string)
      "alpha": return "alpha";
      default: return "beta";
    endcase
  endfunction

  initial begin
    static int match_count;
    match_count = 0;
    for (int i = 0; i < 2; ++i) begin
      casez (string'("zz"))
        $sformatf("%b", i[0] ? 2'bzz : 2'b10): ++match_count;
        default: ;
      endcase
    end
    `checkd(match_count, 1);

    $display(broken_case("gamma"));
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
