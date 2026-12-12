// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Peter Monsson
// SPDX-License-Identifier: Unlicense

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0d exp=%0d\n", `__FILE__, `__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  integer cyc;
  initial cyc = 1;
  wire [31:0] in = cyc;

  Test test (  /*AUTOINST*/
      // Inputs
      .clk(clk),
      .in(in[31:0])
  );

  Test2 test2 (  /*AUTOINST*/
      // Inputs
      .clk(clk),
      .in(in[31:0])
  );

  Test3 test3 (  /*AUTOINST*/
      // Inputs
      .clk(clk),
      .in(in[31:0])
  );

  Test4 test4 (  /*AUTOINST*/
      // Inputs
      .clk(clk),
      .in(in[31:0])
  );

  always @(posedge clk) begin
    if (cyc != 0) begin
      cyc <= cyc + 1;
      if (cyc == 10) begin
        $write("*-* All Finished *-*\n");
        $finish;
      end
    end
  end

endmodule

module Test (  /*AUTOARG*/
    // Inputs
    clk,
    in
);

  input clk;
  input [31:0] in;

  bit [31:0] dly0 = 0;
  bit [31:0] dly1 = 0;
  bit [31:0] dly2 = 0;
  bit fell1 = 1;
  bit stable1 = 1;

  initial fell1 = 0;

  // If called in an assertion, sequence, or property, the appropriate clocking event.
  // Otherwise, if called in a disable condition or a clock expression in an assertion, sequence, or prop, explicit.
  // Otherwise, if called in an action block of an assertion, the leading clock of the assertion is used.
  // Otherwise, if called in a procedure, the inferred clock
  // Otherwise, default clocking

  always @(posedge clk) begin
    dly0 <= in;
    dly1 <= dly0;
    dly2 <= dly1;
    // In clock expression
    $write("in=%0d, dly0=%0d, rose=%0d, past=%0d\n", in, dly0, $rose(dly0), $past(dly0));
    if ($rose(dly0[4])) $stop;
    if ($fell(dly0[4])) $stop;
    if (!$stable(dly0[4])) $stop;
    if (!$stable(1'b1)) $stop;
    if (in == 1 && !$stable(stable1)) $stop;
    if ($changed(dly0[4])) $stop;
    if (in == 1) begin
      `checkd($past(stable1), 1);
      `checkd($past(stable1, 2), 1);
      `checkd($sampled(stable1), 1);
      `checkd($rose(stable1), 0);
      `checkd($fell(fell1), 1);
      `checkd($stable(stable1), 1);
      `checkd($changed(stable1), 0);
    end
    stable1 <= ~stable1;
  end

  assert property (@(posedge clk) $rose(dly0) || dly0 % 2 == 0 || dly2 < 3);
  assert property (@(posedge clk) $fell(dly1) || dly1 % 2 == 1 || dly2 < 3);
  assert property (@(posedge clk) !$stable(dly2) || dly2 < 3);
  assert property (@(posedge clk) $changed(dly2) || dly2 < 3);
  // Source $past history must not initialize the history used to lower |=>.
  assert property (@(posedge clk) stable1 |=> in > 1);

  global clocking @(posedge clk);
  endclocking
  always @($global_clock) $display("gc in=%0d", in);
  always @(posedge clk) begin
    if (in == 1) begin
      `checkd($rose(stable1, @$global_clock), 0);
      `checkd($fell(fell1, @$global_clock), 1);
      `checkd($stable(stable1, @$global_clock), 1);
      `checkd($changed(stable1, @$global_clock), 0);
      `checkd($past_gclk(stable1), 1);
      `checkd($past(stable1, 1, , @$global_clock), 1);
      `checkd($rose_gclk(stable1), 0);
      `checkd($fell_gclk(fell1), 1);
      `checkd($stable_gclk(stable1), 1);
      `checkd($changed_gclk(stable1), 0);
    end
  end
  //
  assert property (@(posedge clk) $rose(dly0, @($global_clock)) || dly0 % 2 == 0 || dly2 < 3);
  assert property (@(posedge clk) $fell(dly1, @($global_clock)) || dly1 % 2 == 1 || dly2 < 3);
  assert property (@(posedge clk) !$stable(dly2, @($global_clock)) || dly2 < 3);
  assert property (@(posedge clk) $changed(dly2, @($global_clock)) || dly2 < 3);
  //
  assert property (@(posedge clk) $rose_gclk(dly0) || dly0 % 2 == 0 || dly2 < 3);
  assert property (@(posedge clk) $fell_gclk(dly1) || dly1 % 2 == 1 || dly2 < 3);
  assert property (@(posedge clk) $past_gclk(dly1) == dly2 || dly2 < 3);
  assert property (@(posedge clk) !$stable_gclk(dly2) || dly2 < 3);
  assert property (@(posedge clk) $changed_gclk(dly2) || dly2 < 3);
  assert property (@$global_clock $rose(dly0) == $rose_gclk(dly0));

  // global_clocking_future_functions are not supported yet:
  // $changing_gclk     global_clocking_future_function
  // $falling_gclk      global_clocking_future_function
  // $future_gclk       global_clocking_future_function
  // $rising_gclk       global_clocking_future_function
  // $steady_gclk       global_clocking_future_function

endmodule


module Test2 (  /*AUTOARG*/
    // Inputs
    clk,
    in
);

  input clk;
  input [31:0] in;

  bit [31:0] dly0 = 0;
  bit [31:0] dly1 = 0;
  bit [31:0] dly2 = 0;

  always @(posedge clk) begin
    dly0 <= in;
    dly1 <= dly0;
    dly2 <= dly1;
    if ($rose(dly0[31:4])) $stop;
    if ($fell(dly1[31:4])) $stop;
    if (!$stable(dly2[31:4])) $stop;
    if ($changed(dly2[31:4])) $stop;
  end

  default clocking @(posedge clk);
  endclocking

  assert property ($rose(dly0[0]) || dly0 % 2 == 0 || dly2 < 3);
  assert property ($fell(dly1[0]) || dly1 % 2 == 1 || dly2 < 3);
  assert property ($stable(dly2[31:4]) || dly2 < 3);
  assert property (!$changed(dly2[31:4]) || dly2 < 3);
endmodule

module Test3 (  /*AUTOARG*/
    // Inputs
    clk,
    in
);

  input clk;
  input [31:0] in;

  // Check the named form of global clocking
  global clocking gck @(posedge clk);
  endclocking

endmodule

module Test4 (  /*AUTOARG*/
    // Inputs
    clk,
    in
);

  input clk;
  input [31:0] in;

  // Elements of unpacked arrays without an initializer
  bit [3:0] arr[2];
  bit m[2][2];
  bit [3:0] dly;
  bit mdly;
  // With an initializer, which is the default
  bit [3:0] ai[2] = '{4'd1, 4'd2};
  bit [3:0] aidly;
  bit [3:0] vdly;
  // Bit and part selects of a packed vector with a variable index
  bit [6:0] vec;
  bit bsdly;
  bit [1:0] psdly;
  // Select of a parameter or a variable with an initializer, and of a 4-state vector
  localparam bit [6:0] P = 7'h2a;
  bit [6:0] iv = 7'h33;
  logic [6:0] lv;
  bit pdly;
  bit ivdly;
  logic lvdly;
  // Index beyond the vector
  bit odly;

  always @(posedge clk) begin
    vec <= in[6:0] ^ 7'h55;
    bsdly <= vec[{1'b0, in[1:0]}];
    psdly <= vec[{1'b0, in[1:0]}+:2];
    lv <= in[6:0];
    pdly <= P[{1'b0, in[1:0]}];
    ivdly <= iv[{1'b0, in[1:0]}];
    lvdly <= lv[{1'b0, in[1:0]}];
    odly <= vec[in[2:0]];
    arr[0] <= in[3:0];
    arr[1] <= ~in[3:0];
    m[1][0] <= in[0];
    dly <= arr[0];
    mdly <= m[1][0];
    ai[1] <= in[3:0];
    aidly <= ai[1];
    vdly <= arr[in[1]];
    if (in == 1) begin
      // Before the first tick, the default of the element type
      `checkd($past(arr[0]), 0);
      `checkd($past(m[1][0]), 0);
      `checkd($past(ai[1]), 2);
      `checkd($past(vec[{1'b0, in[1:0]}]), 0);
      `checkd($past(P[{1'b0, in[1:0]}]), 0);
      `checkd($past(P[1]), 1);
      `checkd($past(iv[{1'b0, in[1:0]}]), 0);
    end
    if (in > 2) begin
      `checkd($past(arr[0]), dly);
      `checkd($past(arr[1]), ~dly);
      `checkd($past(m[1][0]), mdly);
      `checkd($stable(arr[0]), arr[0] == dly);
      `checkd($past(ai[1]), aidly);
      // Variable index
      `checkd($past(arr[in[1]]), vdly);
      `checkd($past(vec[{1'b0, in[1:0]}]), bsdly);
      `checkd($stable(vec[{1'b0, in[1:0]}]), vec[{1'b0, in[1:0]}] == bsdly);
      `checkd($past(vec[{1'b0, in[1:0]}+:2]), psdly);
      `checkd($past(P[{1'b0, in[1:0]}]), pdly);
      `checkd($past(iv[{1'b0, in[1:0]}]), ivdly);
      `checkd($past(lv[{1'b0, in[1:0]}]), lvdly);
      `checkd($past(vec[in[2:0]]), odly);
    end
  end
endmodule
