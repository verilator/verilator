// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkr(gotv, expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got=%f exp=%f\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv, expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  parameter P = 4'h5;

  typedef struct {  // Must be unpacked -- existing error check
    // Update ctor_var_reset to check instead of making a constructor
    bit [3:0] m_lo = P;
    bit [93:0] m_mid = '1;  // Wide
    bit [3:0] m_hi;
  } s_t;
  s_t s;

  typedef struct {
    string m_strg = "ab";
    string m_strg_esc = "a\"b\\c";
    string m_strg_none;
    real m_real = 1.1;
    real m_real_none;
    longint m_quad = 64'h1_2345_6789;
    int m_int = -3;
  } d_t;
  typedef struct {
    d_t m_in;
    string m_strg = "out";
  } nest_t;
  class Cls;
    d_t m_d;
  endclass

  function automatic void check_local();
    d_t loc;
    `checks(loc.m_strg, "ab");
    `checkr(loc.m_real, 1.1);
    `checkh(loc.m_quad, 64'h1_2345_6789);
  endfunction

  initial begin
    $display("%p", s);
    `checkh(s.m_lo, 4'h5);
    `checkh(s.m_mid, ~94'h0);
    `checkh(s.m_hi, 4'h0);
    s.m_mid = 94'ha;
    s.m_hi = 4'hb;
    $display("%p", s);
    `checkh(s.m_lo, 4'h5);
    `checkh(s.m_mid, 94'ha);
    `checkh(s.m_hi, 4'hb);

    begin
      d_t d;
      d_t da[2];
      nest_t n;
      Cls c;
      c = new;
      $display("%p", d);
      `checks(d.m_strg, "ab");
      `checks(d.m_strg_esc, "a\"b\\c");
      `checks(d.m_strg_none, "");
      `checkr(d.m_real, 1.1);
      `checkr(d.m_real_none, 0.0);
      `checkh(d.m_quad, 64'h1_2345_6789);
      `checkh(d.m_int, -3);
      `checks(da[1].m_strg, "ab");
      `checkr(da[1].m_real, 1.1);
      `checkh(da[1].m_quad, 64'h1_2345_6789);
      `checks(c.m_d.m_strg, "ab");
      `checkr(c.m_d.m_real, 1.1);
      `checks(n.m_in.m_strg, "ab");
      `checkr(n.m_in.m_real, 1.1);
      `checkh(n.m_in.m_quad, 64'h1_2345_6789);
      `checks(n.m_strg, "out");
      d.m_strg = "cd";
      d.m_real = 3.3;
      `checks(d.m_strg, "cd");
      `checkr(d.m_real, 3.3);
      check_local();
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
