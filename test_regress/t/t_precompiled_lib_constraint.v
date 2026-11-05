// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class rand_derived extends libp::Base;
  rand int z;
  constraint c_z {z == x + 1;}
  constraint c_u {u == 7;}
endclass

// Only randomized by the library
class leaf_derived extends libp::Leaf;
  constraint c_derived {y == 12;}
endclass

// Adds nothing, so the library's randomize() is used
class same_leaf extends libp::Leaf;
endclass

// Needs a generator its library base does not have
class plain_derived extends libp::Plain;
  constraint c_v {v inside {[5 : 6]};}
endclass

// Only randomized by the library, so pre_randomize is called from the consumer's randomize
class pre_derived extends libp::PreMid;
  rand int k;
endclass

class dump_derived extends dumppkg::base;
  virtual function int get();
    return 2;
  endfunction
  constraint c_derived {m_a > 10;}
endclass

module t;

  localparam int ITERS = 20;

  // Module member rather than automatic on purpose
  dumppkg::base db;

  libp::Base b;
  rand_derived d;

  initial begin
    automatic dumppkg::holder h = new;
    automatic dump_derived dd = new;
    automatic leaf_derived ld = new;
    automatic pre_derived pd = new;
    automatic plain_derived pld = new;
    automatic same_leaf sl = new;
    automatic int ok;

    b = new;
    d = new;
    for (int i = 0; i < ITERS; ++i) begin
      // Via a variable, as checkd evaluates its argument twice
      ok = b.randomize();
      `checkd(ok, 1);
      `checkd(b.x inside {[10 : 19]}, 1'b1);
      ok = d.randomize();
      `checkd(ok, 1);
      `checkd(d.x inside {[10 : 19]}, 1'b1);
      `checkd(d.z, d.x + 1);
      `checkd(d.u, 7);
      ok = libp::Gen::run(ld);
      `checkd(ok, 1);
      `checkd(ld.y, 12);
      ok = libp::Gen::run(sl);
      `checkd(ok, 1);
      `checkd(sl.y inside {[10 : 14]}, 1'b1);
      ok = pld.randomize();
      `checkd(ok, 1);
      `checkd(pld.v inside {[5 : 6]}, 1'b1);
      ok = libp::Gen::runPre(pd);
      `checkd(ok, 1);
      `checkd(pd.pre_count, i + 1);
    end

    db = new;
    `checkd(dd.get(), 2);
    `checkd(db.get(), 1);
    `checkd(dumppkg::base::stat(), 2);
    `checkd(h.m_b.get(), 1);
    db.plain();
    ok = dd.randomize();
    `checkd(ok, 1);
    `checkd(dd.m_a > 10 && dd.m_a < 100 && dd.m_a != 7, 1'b1);

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
