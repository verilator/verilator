// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2003 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  function automatic string foo(int i);
    return $sformatf("'%d'", i);  // %0d does not work here
  endfunction
  real r = 1.234;
  string bar = foo(1);
  localparam string pbar = foo(1);
  initial begin
    string str;
    logic [6:0] val;
    string got;
    // verilog_format: off
    // Left justification applies only to the conversion carrying the minus
    str = $test$plusargs("other") ? "cd" : "ab";
    val = $test$plusargs("other") ? 7'h06 : 7'h05;
    got = $sformatf("[%-4s] [%b] [%h] [%4s] [%d]", str, val, val, str, val);
    `checks(got, "[ab  ] [0000101] [05] [  ab] [  5]");
    // A minus in one $write must not affect the formats of the next $write
    $write("[%-4s]", str);
    $write(" [%b] [%h]\n", val, val);
    $write("String: "); $display("'          1'");
    $write("foo(1): "); $display(foo(1));
    $write("s f(1): "); $display("%s", foo(1));
    $write("s parm: "); $display("%s", pbar);
    $write("s strg: "); $display("%s", bar);
    $write("r: "); $display(r);
    // verilog_format: on
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
