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

  typedef enum bit [2:0] {
    A = 1,
    B = 2,
    C = 3
  } enum_t;
  typedef struct {
    bit [3:0] m_sub = 4'h5;
    bit [3:0] m_arr[2] = '{4'h1, 4'h2};
  } in_t;
  typedef struct {
    bit [6:0] m_arr[3:1] = '{7'h11, 7'h22, 7'h33};
    bit [30:0] m_rev[1:3] = '{31'h1, 31'h2, 31'h3};
    bit [3:0] m_dflt[3] = '{default: 4'h9};
    bit [3:0] m_md[2][3:1] = '{'{4'h1, 4'h2, 4'h3}, '{4'h4, 4'h5, 4'h6}};
    bit [64:0] m_wide[2] = '{65'h1_0000_0000_0001, 65'h5};
    string m_strg[2] = '{"x", "y\"z"};
    bit [3:0] m_q[$] = '{4'h1, 4'h2, 4'h3};
    bit [3:0] m_dyn[] = '{4'h4, 4'h5};
    bit [3:0] m_qq[$][$] = '{'{4'h1, 4'h2}, '{4'h3}};
    in_t m_eq[$] = '{'{m_sub: 4'h6, m_arr: '{4'h7, 4'h8}}, '{m_sub: 4'h9, m_arr: '{4'ha, 4'hb}}};
    enum_t m_en[2] = '{B, C};
    real m_re[2] = '{1.5, 2.5};
    int m_as[string] = '{"a": 1, "b": 2};
    in_t m_ae[string] = '{"k": '{m_sub: 4'h9, m_arr: '{4'h1, 4'h2}}};
    int m_wc[*] = '{4: 40, 5: 50};
    in_t m_ea[2] = '{'{m_sub: 4'hc, m_arr: '{4'hd, 4'he}}, '{m_sub: 4'hf, m_arr: '{4'h0, 4'h1}}};
    bit [3:0] m_none[2];
  } arr_t;
  typedef struct {in_t m_in = '{m_sub: 4'h7, m_arr: '{4'h3, 4'h4}};} outer_t;
  class ArrCls;
    arr_t m_a;
  endclass

  function automatic void check_arr(arr_t a);
    `checkh(a.m_arr[3], 7'h11);
    `checkh(a.m_arr[2], 7'h22);
    `checkh(a.m_arr[1], 7'h33);
    `checkh(a.m_rev[1], 31'h1);
    `checkh(a.m_rev[2], 31'h2);
    `checkh(a.m_rev[3], 31'h3);
    `checkh(a.m_dflt[0], 4'h9);
    `checkh(a.m_dflt[2], 4'h9);
    `checkh(a.m_md[0][1], 4'h3);
    `checkh(a.m_md[0][3], 4'h1);
    `checkh(a.m_md[1][1], 4'h6);
    `checkh(a.m_md[1][3], 4'h4);
    `checkh(a.m_wide[0], 65'h1_0000_0000_0001);
    `checkh(a.m_wide[1], 65'h5);
    `checks(a.m_strg[0], "x");
    `checks(a.m_strg[1], "y\"z");
    `checkh(a.m_q.size(), 3);
    `checkh(a.m_q[0], 4'h1);
    `checkh(a.m_q[2], 4'h3);
    `checkh(a.m_dyn.size(), 2);
    `checkh(a.m_dyn[1], 4'h5);
    `checkh(a.m_qq.size(), 2);
    `checkh(a.m_qq[0][1], 4'h2);
    `checkh(a.m_qq[1].size(), 1);
    `checkh(a.m_eq[1].m_sub, 4'h9);
    `checkh(a.m_eq[1].m_arr[0], 4'ha);
    `checkh(a.m_ea[0].m_arr[1], 4'he);
    `checkh(a.m_en[0], B);
    `checkh(a.m_en[1], C);
    `checkr(a.m_re[1], 2.5);
    `checkh(a.m_as.num(), 2);
    `checkh(a.m_as["b"], 2);
    `checkh(a.m_ae["k"].m_sub, 4'h9);
    `checkh(a.m_ae["k"].m_arr[1], 4'h2);
    `checkh(a.m_wc.num(), 2);
    `checkh(a.m_wc[5], 50);
    `checkh(a.m_ea[1].m_sub, 4'hf);
    `checkh(a.m_none[1], 4'h0);
  endfunction

  function automatic void check_local_arr();
    arr_t loc;
    check_arr(loc);
  endfunction

  initial begin
    arr_t a;
    arr_t aa[2];
    outer_t o;
    ArrCls c;
    c = new;
    check_arr(a);
    check_arr(aa[1]);
    check_arr(c.m_a);
    check_local_arr();
    `checkh(o.m_in.m_sub, 4'h7);
    `checkh(o.m_in.m_arr[0], 4'h3);
    `checkh(o.m_in.m_arr[1], 4'h4);
  end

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
