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
typedef struct {
  int a;
  int sub[$];
} qs_t;
typedef struct {int aa[int];} as_t;
typedef int arr_t[2];

class Cls;
  int m[$];
  function bit getbit(bit b);
    return b;
  endfunction
  function void inc(ref int x);
    x++;
  endfunction
  function void winc(ref w_t x);
    x++;
  endfunction
  function int peek(const ref int x);
    return x;
  endfunction
  function bit aliased(ref w_t a, const ref w_t b);
    a++;
    return a == b;
  endfunction
  function int fwd_aa(const ref int a[int]);
    return peek(a[1]);
  endfunction
  function int fwd_q(const ref int a[$]);
    return peek(a[0]);
  endfunction
endclass

module t;
  // Elements of every array kind bind to a ref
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
    c.m.push_back(0);
    c.inc(c.m[0]);
    `checkd(c.m[0], 1);
    `checkd(c.peek(c.m[0]), 1);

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
    `checkd(c.aliased(waa[3], waa[3]), 1);
    `checkd(c.aliased(wq[0], wq[0]), 1);
    `checkd(c.aliased(wq[0], wq[$]), 1);
    `checkd(c.fwd_aa(aa), 1);
    `checkd(c.fwd_q(c.m), 1);
  end

  // Packed bit selects connected to by-value ports
  initial begin
    automatic Cls c = new;
    automatic w_t pv = 8;
    `checkd(c.getbit(pv[3]), 1);
    `checkd(c.getbit(pv[2]), 0);
  end

  // Elements nested in structs and arrays bind to a const ref
  initial begin
    automatic Cls c = new;
    automatic qs_t s;
    automatic as_t a;
    automatic int t[$] = '{6, 7};
    automatic int u[2] = '{6, 7};
    automatic int offset = -1;
    qs_t qs[$];
    qs_t ds[];
    as_t qa[$];
    int qq[$][$];
    int qu[$][2];
    int uq[2][$];
    int aq[string][$];
    int wq2[*][$];

    s.sub = '{4, 5};
    qs.push_back(s);
    ds = new[1];
    ds[0] = s;
    qa.push_back(a);
    qq.push_back(t);
    qu.push_back(u);
    uq[1] = t;

    `checkd(c.peek(qs[0].sub[1]), 5);
    `checkd(c.peek(ds[0].sub[1]), 5);
    `checkd(c.peek(qa[0].aa[7]), 0);
    `checkd(qa[0].aa.exists(7), 0);
    `checkd(c.peek(qq[0][1]), 7);
    `checkd(c.peek(qu[0][1]), 7);
    `checkd(c.peek(uq[1][1]), 7);
    `checkd(c.peek(qu[$-offset][0]), 0);
    `checkd(qu.size(), 1);
    `checkd(c.peek(t[$-offset]), 0);
    `checkd(t.size(), 2);
    `checkd(c.peek(aq["k"][0]), 0);
    `checkd(aq.exists("k"), 0);
    `checkd(c.peek(wq2[3][0]), 0);
    `checkd(wq2.exists(3), 0);
  end

  function automatic int peek(const ref int x);
    return x;
  endfunction

  // A const ref only reads a function's returned value
  function automatic int get_v();
    return 3;
  endfunction
  function automatic arr_t get_arr();
    return '{4, 5};
  endfunction
  function automatic qs_t get_s();
    qs_t r;
    r.a = 6;
    return r;
  endfunction
  initial begin
    `checkd(peek(get_v()), 3);
    `checkd(peek(get_arr()[1]), 5);
    `checkd(peek(get_s().a), 6);
  end

  // A const ref only reads, so these blocks are sensitive to the argument and don't drive it
  int mem[4];
  int assoc[int];
  qs_t ms;
  int y_mem, y_aa, y_ma, y_msub, idx;
  logic clk;
  always_comb y_mem = peek(mem[1]);
  always @* y_aa = peek(assoc[2]);
  assign y_ma = peek(ms.a);
  assign y_msub = peek(ms.sub[0]);
  always_ff @(posedge clk) mem[idx] <= 1;
  initial begin
    // Checked in the final block, as the blocks above can only react once this block ends
    mem[1] = 5;
    assoc[2] = 6;
    ms.a = 7;
    ms.sub.push_back(8);
  end
  final begin
    `checkd(y_mem, 5);
    `checkd(y_aa, 6);
    `checkd(y_ma, 7);
    `checkd(y_msub, 8);
  end

  initial begin
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
