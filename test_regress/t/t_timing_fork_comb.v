// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  bit clk;

  assign #5 clk = ~clk;

  int a = 0;
  always @(posedge clk) begin
    a <= a + 1;
`ifdef TEST_VERBOSE
    $display("a=%0d, b=%0d, c=%0d, d=%0d, e=%0d, f=%0d, v=%b", a, b, c, d, e, f, v);
`endif
  end

  int b = 0, c = 0, d = 0, e = 0, f = 0;
  always @a begin
    b = a << 1;
    fork
      #10 d = b + c;
      e = c + d;
      #5 f = d + e;
    join_none
    c = a + b;
  end

  bit [5:0] v;
  always @a begin
    v[0] = a[0];
    fork
      begin
        v[1] = a[1];
        #5 v[2] = a[2];
      end
      #10 v[3] = a[3];
    join_none
    v[4] = a[4];
  end

  // An always procedure with only value changes in its event control runs once per event
  // (IEEE 1800-2023 9.4.2), also if it forks. Until the checks, clk changes at 5, 10, ..., 95,
  // and a changes at 5, 15, ..., 95.

  // Test: the forked process writes what it reads, in the same time step
  int n1;
  always @(clk)
    fork
      n1 = n1 + 1;
    join_none
  initial #98 `checkd(n1, 19);

  // Test: the forked process writes after a delay
  int x2;
  int n2;
  always @(a) begin
    x2 = a;
    fork
      #1 n2 = n2 + 1;
    join_none
  end
  initial #98 `checkd(n2, 10);

  // Test: a blocking fork
  int n3;
  always @(a)
    fork
      #1 n3 = n3 + 1;
    join
  initial #98 `checkd(n3, 10);

  // Test: a forked task delaying its argument
  bit x4;
  initial repeat (20) #1 x4 = ~x4;
  bit y4;
  task automatic delayed(bit val);
    #3 y4 = val;
  endtask
  always @(x4)
    fork
      delayed(x4);
    join_none
  int n4;
  always @(y4) n4++;
  initial #98 `checkd(n4, 20);

  initial
    #100 begin
`ifdef TEST_VERBOSE
      $display("a=%0d, b=%0d, c=%0d, d=%0d, e=%0d, f=%0d, v=%b", a, b, c, d, e, f, v);
`endif
      if (a != 10) $stop;
      if (b != 20) $stop;
      if (c != 30) $stop;
      if (d != 45) $stop;
      if (e != 75) $stop;
      if (f != 107) $stop;
      if (v != 'b001010) $stop;
      $write("*-* All Finished *-*\n");
      $finish;
    end
endmodule
