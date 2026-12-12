// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

typedef bit [94:0] w_t;
typedef struct {int a;} s_t;
typedef struct {int aa[int];} as_t;
typedef int arr_t[2];

class Cls;
  int n;
  function void inc(ref int x);
    x++;
  endfunction
  function void winc(ref w_t x);
    x++;
  endfunction
  function int peek(const ref int x);
    return x;
  endfunction
  function w_t wpeek(const ref w_t x);
    return x;
  endfunction
  function bit aliased(ref w_t a, const ref w_t b);
    a++;
    return a == b;
  endfunction
  function int fwd_aa(const ref int a[int]);
    return peek(a[1]);
  endfunction
  function Cls self();
    return this;
  endfunction
endclass

module t;
  initial begin
    automatic Cls c = new;
    int aa[int];
    int wc[*];
    w_t waa[int];
    w_t wq[$];
    w_t wwc[*];
    w_t wda[];

    c.inc(aa[1]);
    `checkd(aa[1], 1);
    c.inc(wc[2]);
    `checkd(wc[2], 1);

    c.winc(waa[3]);
    `checkd(waa[3], 1);
    wq.push_back(0);
    c.winc(wq[0]);
    `checkd(wq[0], 1);
    c.winc(wwc[3]);
    `checkd(wwc[3], 1);
    wda = new[2];
    c.winc(wda[1]);
    `checkd(wda[1], 1);
    `checkd(c.peek(aa[4]), 0);
    `checkd(aa.exists(4), 0);
    `checkd(c.peek(wc[4]), 0);
    `checkd(wc.exists(4), 0);
    `checkd(c.aliased(waa[3], waa[3]), 1);
    `checkd(c.aliased(wq[0], wq[0]), 1);
    `checkd(c.fwd_aa(aa), 1);
    c.inc(c.self().n);
    `checkd(c.n, 1);
  end

  initial begin
    automatic Cls c = new;
    w_t wqu[$][2];
    w_t wau[int][2];
    w_t wdu[][2];
    w_t wwu[*] [2];

    wqu.push_back('{0, 0});
    wdu = new[1];
    c.winc(wqu[0][1]);
    `checkd(c.wpeek(wqu[0][1]), 1);
    c.winc(wau[1][1]);
    `checkd(c.wpeek(wau[1][1]), 1);
    c.winc(wdu[0][1]);
    `checkd(c.wpeek(wdu[0][1]), 1);
    c.winc(wwu[1][1]);
    `checkd(c.wpeek(wwu[1][1]), 1);
    `checkd(c.aliased(wqu[0][1], wqu[0][1]), 1);
    `checkd(c.aliased(wau[1][1], wau[1][1]), 1);
    `checkd(c.aliased(wdu[0][1], wdu[0][1]), 1);
    `checkd(c.aliased(wwu[1][1], wwu[1][1]), 1);
  end

  initial begin
    automatic Cls c = new;
    automatic w_t ka = w_t'({$urandom, $urandom, $urandom});
    automatic w_t kb = w_t'({$urandom, $urandom, $urandom});
    w_t wk[*];
    Cls objs[w_t];

    c.winc(wk[ka+kb]);
    `checkd(wk[ka+kb], 1);
    objs[ka+kb] = c;
    `checkd(objs[ka+kb].wpeek(wk[ka+kb]), 1);
  end

  initial begin
    automatic Cls c = new;
    automatic as_t a;
    as_t qa[$];

    qa.push_back(a);
    `checkd(c.peek(qa[0].aa[7]), 0);
    `checkd(qa[0].aa.exists(7), 0);
  end

  function automatic int peek(const ref int x);
    return x;
  endfunction

  function automatic int get_v();
    return 3;
  endfunction
  function automatic arr_t get_arr();
    return '{4, 5};
  endfunction
  function automatic s_t get_s();
    s_t r;
    r.a = 6;
    return r;
  endfunction
  initial begin
    `checkd(peek(get_v()), 3);
    `checkd(peek(get_arr() [1]), 5);
    `checkd(peek(get_s().a), 6);
  end

  int assoc[int];
  int y_aa;
  always @* y_aa = peek(assoc[2]);
  initial begin
    assoc[2] = 6;
  end
  final begin
    `checkd(y_aa, 6);
  end

  initial begin
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
