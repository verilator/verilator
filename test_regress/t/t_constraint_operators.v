// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0


// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Packet;
  rand int x;
  rand int y;
  rand int z;
  rand int w;
  rand int v;
  rand int u;
  rand bit [31:0] b;
  rand bit [31:0] c;
  rand bit [31:0] d;
  rand bit [31:0] e;
  rand bit [31:0] f;
  rand bit tiny;
  rand bit zero;
  rand bit one;
  rand int out0, out1, out2, out3, out4, out5, out6;

  bit state;

  typedef bit signed [63:0] s64;
  typedef bit [63:0] u64;

  constraint arith { x + x - x == x; }
  constraint divmod { int'((x % 5) / 2) != (b % 99) / 7; }
  constraint mul { x * 9 != b * 3; }
  constraint mul_signed {
    y * y == 4;
    y > 0;
    y < 4;
    z * z == 4;
    z < 0;
    z > -4;
  }
  constraint c_power { e ** 32'h5 < 10000; }
  constraint c_power_ss { w ** 5 < 10000; }
  constraint c_power_us { f ** 5 < 10000; }
  constraint c_power_su { v ** 32'h5 < 10000; }
  constraint c_power_many { u ** 2 ** 3 < 1000; u > 2; u < 10; }
  // check for negative values in constant
  constraint c_power_neg_exp { v ** 4'shf == 0; }
  constraint c_power_u_neg_exp { f ** 4'shf == 0; }
  constraint c_power_zero_exp { v ** 0 == 1; }
  constraint c_power_u_zero_exp { f ** 0 == 1; }
  constraint impl { tiny == 1 -> x != 10; }
  constraint concat { {c, b} != 'h1111; }
  constraint unary { !(-~c == 'h22); }
  constraint log { ((b ^ c) & (b >>> c | b >> c | b << c)) > 0; }
  constraint cmps { x < x || x <= x || x > x || x >= x; }
  constraint cmpu { b < b || b <= b || b > b || b >= b; }
  constraint ext { s64'(x) != u64'(tiny); }
  constraint cond { (tiny == 1 ? b : c) != 17; }
  constraint zero_c { zero == 0; }
  constraint one_c { one == 1; }
  constraint sel { d[15:8] == 8'h55; }
  constraint ifelse {
    if (one) out0 == 'h333;

    if (!one) tiny != tiny;
    else out1 == 'h333;
    if (one == 1) out2 == 'h333;
    else tiny != tiny;
    if (0) tiny != tiny;
    else out3 == 'h333;
    if (1) out4 == 'h333;
    else tiny != tiny;

    if (one == 1)
      if (1) { out5 == 'h333; out5 == 'h333; out5 == 'h333; }
      else tiny != tiny;
    else
      if (1) tiny != tiny;
      else { tiny != tiny; }

    if (1)
      if (one == 1) { out6 == 'h333; out6 == 'h333; out6 == 'h333; }
      else tiny != tiny;
    else
      if (one == 1) tiny != tiny;
      else { tiny != tiny; }

    if (one && zero) tiny != tiny;
    if (~one && zero) tiny != tiny;
    if (zero || (one & zero)) tiny != tiny;
    if (zero && (one | zero)) tiny != tiny;
  }

endclass

// The result of % takes the sign of the first operand (IEEE 1800-2023 11.4.2).
class SignedMod;
  rand bit signed [6:0] a7;
  rand bit signed [6:0] b7;
  rand bit signed [6:0] r7;
  rand bit signed [32:0] a33;
  rand bit signed [32:0] b33;
  rand bit signed [32:0] r33;
  rand bit signed [64:0] a65;
  rand bit signed [64:0] b65;
  rand bit signed [64:0] r65;
  constraint c { r7 == a7 % b7; r33 == a33 % b33; r65 == a65 % b65; }
endclass

// Only -7 and -3 in range leave a remainder of -3 by 4.
class SignedModOperand;
  rand bit signed [32:0] a;
  constraint c { a inside {[-10:10]}; a % 4 == -3; }
endclass

module t;

  Packet p;

  int v;

  initial begin
    automatic SignedMod m = new;
    automatic int ok;
    for (int k = 0; k < 4; k++) begin
      automatic int a = (k % 2 == 0) ? -7 : 7;
      automatic int b = (k < 2) ? 4 : -4;
      ok = m.randomize() with {
        a7 == 7'(a); b7 == 7'(b); a33 == 33'(a); b33 == 33'(b); a65 == 65'(a); b65 == 65'(b);
      };
      `checkd(ok, 1);
      `checkd(m.r7, m.a7 % m.b7);
      `checkd(m.r33, m.a33 % m.b33);
      `checkd(m.r65, m.a65 % m.b65);
    end
  end

  initial begin
    automatic SignedModOperand m = new;
    automatic int ok;
    repeat (8) begin
      ok = m.randomize();
      `checkd(ok, 1);
      `checkd(m.a % 4, -3);
    end
  end

  initial begin
    p = new;
    v = p.randomize();
    if (v != 1) $stop;
    if ((p.x % 5) / 2 == (p.b % 99) / 7) $stop;
    if (p.x * 9 == p.b * 3) $stop;
    if (p.y != 2) $stop;
    if (p.z != -2) $stop;
    if (p.w ** 5 >= 10000) $stop;
    if (p.e ** 32'h5 >= 10000) $stop;
    if (p.v ** 32'h5 >= 10000) $stop;
    if (p.f ** 5 >= 10000) $stop;
    if (p.u != 3) $stop;
    if (p.tiny && p.x == 10) $stop;
    if ({p.c, p.b} == 'h1111) $stop;
    if (-~p.c == 'h22) $stop;
    if (((p.b ^ p.c) & (p.b >>> p.c | p.b >> p.c | p.b << p.c)) <= 0) $stop;
    if (p.x == int'(p.tiny)) $stop;
    if ((p.tiny == 1 ? p.b : p.c) == 17) $stop;
    if ((p.tiny == 1 ? p.b : p.c) == 17) $stop;
    if (p.zero != 0) $stop;
    if (p.one != 1) $stop;
    if (p.out0 != 'h333) $stop;
    if (p.out1 != 'h333) $stop;
    if (p.out2 != 'h333) $stop;
    if (p.out3 != 'h333) $stop;
    if (p.out4 != 'h333) $stop;
    if (p.out5 != 'h333) $stop;
    if (p.out6 != 'h333) $stop;
    if (p.d[15:8] != 'h55) $stop;

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
