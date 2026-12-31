// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Verilator Contributors
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

class Plain;
  int v;
endclass

class D #(
    type T = int
);
  T x;
endclass

class C #(
    type T = int
);
  T v;
endclass

typedef C#(byte) byte_c_t;
typedef byte_c_t alias_c_t;
typedef alias_c_t alias_q_t[$];
typedef C#(byte) q_t[$];
typedef C#(byte) dyn_t[];
typedef C#(byte) fix_hi_t[2:1];
typedef C#(byte) fix_lo_t[1:2];
typedef C#(byte) assoc_val_t[string];
typedef int assoc_key_t[C#(byte)];
typedef int assoc_key_def_t[C#(longint)];
typedef C#(byte) wild_t[*];
typedef C#(byte) q2_t[$][$];
typedef C#(D#(byte)) nested_q_t[$];
typedef C#(int) q_int_t[$];
typedef C q_def_t[$];
typedef Plain plain_q_t[$];

typedef struct {
  C#(byte) a;
  C#(byte) b;
} struct_t;

typedef struct {
  C#(shortint) c;
  int x;
} bits_struct_t;

typedef struct {
  q_t q;
} struct_q_t;

class Outer #(
    type T = int
);
  typedef C#(T) q_t[$];
  typedef C c_t;
endclass

typedef struct {
  Outer#(byte)::q_t q;
} struct_outer_q_t;

package pkg;
  localparam int W = 5;

  class P #(
      parameter int N = 1
  );
    bit [N-1:0] v;
  endclass

  typedef P#(W + 2) pq_t[$];
endpackage

class Holder #(
    type U = int
);
  U items;
endclass

class DefHolder #(
    type U = q_t
);
  U items;
endclass

class DefAssocHolder #(
    type U = assoc_key_def_t
);
  U items;
endclass

module Sub #(
    type U = int
);
  U items;
  function automatic void run_check();
    automatic pkg::P#(7) p = new;
    p.v = 7'h5a;
    items.push_back(p);
    `checkd(items.size(), 1);
    `checkd($bits(items[0].v), 7);
    `checkh(items[0].v, 7'h5a);
  endfunction
endmodule

module ModConsumerA #(
    type U = int,
    parameter int EXP = 1
);
  U items;
  function automatic void run_check();
    automatic pkg::P#(EXP) p = new;
    p.v = EXP'(EXP);
    items.push_back(p);
    `checkd(items.size(), 1);
    `checkd($bits(items[0].v), EXP);
    `checkd(items[0].v, EXP'(EXP));
  endfunction
endmodule

module ModConsumerB #(
    type U = int,
    parameter int EXP = 1
);
  U items;
  function automatic void run_check();
    automatic pkg::P#(EXP) p = new;
    p.v = EXP'(EXP + 1);
    items.push_back(p);
    `checkd(items.size(), 1);
    `checkd($bits(items[0].v), EXP);
    `checkd(items[0].v, EXP'(EXP + 1));
  endfunction
endmodule

module ModProducer #(
    parameter int W = 8
);
  typedef pkg::P#(W) local_q_t[$];
  ModConsumerA #(local_q_t, W) ca ();
  ModConsumerB #(local_q_t, W) cb ();
  function automatic void run_check();
    ca.run_check();
    cb.run_check();
  endfunction
endmodule

module t;
  Sub #(pkg::pq_t) sub ();
  ModProducer #(5) mp5 ();
  ModProducer #(9) mp9 ();

  localparam int SBITS = $bits(bits_struct_t);

  initial begin
    begin
      automatic Holder #(alias_q_t) ha = new;
      automatic Holder #(q_t) hq = ha;
      automatic C#(byte) cb = new;
      cb.v = 8'h42;
      hq.items.push_back(cb);
      `checkd(hq.items.size(), 1);
      `checkh(ha.items[0].v, 8'h42);
    end

    begin
      automatic Holder #(dyn_t) hd = new;
      hd.items = new[2];
      hd.items[1] = new;
      hd.items[1].v = 8'h19;
      `checkd(hd.items.size(), 2);
      `checkh(hd.items[1].v, 8'h19);
    end

    begin
      automatic Holder #(fix_hi_t) hf_hi = new;
      automatic Holder #(fix_lo_t) hf_lo = new;
      hf_hi.items[2] = new;
      hf_hi.items[2].v = 8'h21;
      hf_lo.items[1] = new;
      hf_lo.items[1].v = 8'h22;
      `checkd($size(hf_hi.items), 2);
      `checkh(hf_hi.items[2].v, 8'h21);
      `checkh(hf_lo.items[1].v, 8'h22);
    end

    begin
      automatic Holder #(assoc_val_t) hav = new;
      automatic Holder #(assoc_key_t) hak = new;
      automatic Holder #(wild_t) hw = new;
      automatic C#(byte) k = new;
      automatic string sk = "k";
      hav.items[sk] = new;
      hav.items[sk].v = 8'h33;
      hak.items[k] = 77;
      hw.items[3] = new;
      hw.items[3].v = 8'h44;
      `checkh(hav.items[sk].v, 8'h33);
      `checkd(hak.items[k], 77);
      `checkh(hw.items[3].v, 8'h44);
    end

    begin
      automatic Holder #(q2_t) hq2 = new;
      automatic Holder #(nested_q_t) hnq = new;
      automatic C#(D#(byte)) cd = new;
      cd.v = new;
      cd.v.x = 8'h55;
      hnq.items.push_back(cd);
      `checkd(hq2.items.size(), 0);
      `checkh(hnq.items[0].v.x, 8'h55);
    end

    begin
      automatic Holder #(struct_t) hs = new;
      automatic Holder #(struct_q_t) hsq = new;
      automatic Holder #(struct_outer_q_t) hsoq = new;
      automatic C#(byte) c = new;
      hs.items.a = new;
      hs.items.a.v = 8'h61;
      hs.items.b = new;
      hs.items.b.v = 8'h62;
      c.v = 8'h63;
      hsq.items.q.push_back(c);
      hsoq.items.q.push_back(c);
      `checkh(hs.items.a.v, 8'h61);
      `checkh(hs.items.b.v, 8'h62);
      `checkh(hsq.items.q[0].v, 8'h63);
      `checkh(hsoq.items.q[0].v, 8'h63);
    end

    begin
      automatic Holder #(q_int_t) hi = new;
      automatic Holder #(q_def_t) hd = hi;
      automatic Holder #(C) hbare = new;
      automatic Holder #(C#(int)) hbare_int = hbare;
      automatic Holder #(Outer#(byte)::c_t) hbare_outer = hbare_int;
      automatic Holder #(plain_q_t) hp = new;
      automatic Holder #(pkg::pq_t) hpkg = new;
      automatic Holder #(Outer#(byte)::q_t) ho = new;
      automatic DefHolder hdef = new;
      automatic DefAssocHolder hdef_assoc = new;
      automatic C#(longint) cl = new;
      automatic Plain pl = new;
      automatic C#(byte) c = new;
      pl.v = 91;
      hp.items.push_back(pl);
      c.v = 8'h71;
      ho.items.push_back(c);
      hdef.items.push_back(c);
      `checkd(hd.items.size(), 0);
      hbare_outer.items = new;
      hbare_outer.items.v = 123;
      `checkd(hbare.items.v, 123);
      `checkd(hp.items[0].v, 91);
      `checkd(hpkg.items.size(), 0);
      `checkh(ho.items[0].v, 8'h71);
      `checkh(hdef.items[0].v, 8'h71);
      cl.v = 64'h1122;
      hdef_assoc.items[cl] = 88;
      `checkd(hdef_assoc.items[cl], 88);
    end

    begin
      automatic bits_struct_t bs;
      bs.c = new;
      bs.c.v = 16'h1234;
      bs.x = SBITS;
      `checkh(bs.c.v, 16'h1234);
      `checkd(bs.x > 0, 1);
    end

    sub.run_check();
    mp5.run_check();
    mp9.run_check();
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
