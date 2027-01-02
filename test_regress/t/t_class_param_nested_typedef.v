// DESCRIPTION: Verilator: Verilog Test module
//
// Regression test for a parameterized-class typedef-chain bug.
//
// A parameterized class M re-typedefs a nested type from another
// parameterized class D (M::beat_t = M::driver_t::beat_t). When M and D
// are each instantiated with two distinct parameter values, the type of
// an M::beat_t local must resolve to the matching specialization of beat
// for the enclosing M instantiation.
//
// Reduced from axi_test::axi_rand_master usage in pulp-platform/axi
// (tb_axi_xbar with NumMasters>1 or NumSlaves>1).
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

package pkg;

  class beat #(
      parameter int IW = 8
  );
    logic [IW-1:0] id;
  endclass

  class driver #(
      parameter int IW = 8
  );
    typedef beat#(.IW(IW)) beat_t;
    // Verify the beat handed to us has the IW we were specialized for.
    task send(input beat_t b);
      `checkd($bits(b.id), IW);
      `checkd(b.id, IW'(IW));
    endtask
  endclass

  class master #(
      parameter int IW = 8
  );
    typedef driver#(.IW(IW)) driver_t;
    typedef driver_t::beat_t beat_t;

    driver_t drv;
    function new(driver_t d);
      drv = d;
    endfunction

    task run();
      automatic beat_t b = new;
      // The width of beat_t.id must follow this master's IW.
      `checkd($bits(b.id), IW);
      b.id = IW'(IW);
      drv.send(b);
    endtask
  endclass

  class sized #(
      parameter int IW = 8
  );
    localparam int WIDTH = IW;
    typedef logic [WIDTH-1:0] id_t;
  endclass

  // A type of a specialization other than the one a typedef names keeps its own parameters.
  class user #(
      type T = int
  );
    typedef sized#(.IW(6)) sized_t;
    typedef sized#(.IW(7))::id_t id7_t;
    localparam int SUM = sized_t::WIDTH + $bits(T);
    logic [SUM-1:0] sum;
    T param;
    id7_t id7;
    sized #()::id_t id8;
    sized_t::id_t id6;
  endclass

  // The same for a type of another specialization of the class it is in.
  class same #(
      parameter int IW = 8
  );
    typedef logic [IW-1:0] id_t;
    typedef same#(.IW(6)) same6_t;
    typedef same#(.IW(7))::id_t id7_t;
    typedef same default_t;  // The default specialization, not this one
    // The types of localparams have the width of the specialization they name, too
    localparam same::id_t ONES = '1;
    localparam same#()::id_t ONES8 = '1;
    localparam same6_t::id_t ONES6 = '1;
    localparam same::id_t [1:0] TWICE = '1;
    same #(.IW(5))::id_t id5;
    same6_t::id_t id6;
    id7_t id7;
    same #()::id_t id8;
    default_t::id_t default8;
    same #(.IW(IW))::id_t id_iw;
    same::id_t this_iw;
    function same6_t::id_t ones6(same#(.IW(5))::id_t in5);
      `checkd($bits(in5), 5);
      return '1;
    endfunction
    task check();
      `checkd($bits(id5), 5);
      `checkd($bits(id6), 6);
      `checkd($bits(id7), 7);
      `checkd($bits(id8), 8);
      `checkd($bits(default8), 8);
      `checkd($bits(id_iw), IW);
      `checkd($bits(this_iw), IW);
      `checkd($bits(ones6(0)), 6);
      `checkd(ones6(0), 63);
      `checkd($bits(ONES), IW);
      `checkd(ONES, (1 << IW) - 1);
      `checkd(ONES8, 255);
      `checkd(ONES6, 63);
      `checkd($bits(TWICE), 2 * IW);
    endtask
  endclass

  // The same for an inherited type.
  class derived #(
      parameter int IW = 8
  ) extends sized #(IW + 1);
    localparam derived::id_t ONES = '1;
    localparam derived#(.IW(5))::id_t ONES6 = '1;
    task check();
      `checkd($bits(ONES), IW + 1);
      `checkd($bits(ONES6), 6);
    endtask
  endclass

  // The same for static variables, static functions and parameters, own and inherited.
  class counter_base #(
      parameter int BW = 8
  );
    static int base_count;
    static function int base_width();
      return BW;
    endfunction
  endclass
  class counter #(
      parameter int IW = 8
  ) extends counter_base #(IW + 1);
    static int count;
    static counter #(IW) inst;
    static function counter#(IW) get();
      if (counter::inst == null) counter::inst = new;
      return counter::inst;
    endfunction
    static function int width();
      return counter::IW;
    endfunction
    static function void add(int n);
      counter::count += n;
      counter::base_count += counter::BW;
    endfunction
    task check();
      counter::add(IW);
      counter::count += 1;
      `checkd(counter::count, IW + 1);
      `checkd(counter::width(), IW);
      `checkd(counter::IW, IW);
      `checkd(counter::base_count, IW + 1);
      `checkd(counter::base_width(), IW + 1);
      `checkd(counter::BW, IW + 1);
      `checkd(counter::get() != null, 1);
      `checkd(counter::get().width(), IW);
      `checkd(counter#()::inst == null, 1);
      `checkd(counter#()::count, 0);
      `checkd(counter#()::width(), 8);
      `checkd(counter#()::IW, 8);
    endtask
  endclass

  // A class without parameters has only one version of its types.
  class plain;
    typedef logic [4:0] id_t;
    localparam plain::id_t ONES = '1;
  endclass

endpackage

// The same in a package, where the typedef of one specialization is beside the other types.
package types_pkg;
  typedef pkg::sized#() sized_t;
  typedef pkg::sized#(.IW(9))::id_t id9_t;
  id9_t id9 = 9'h1ff;
endpackage

// The same in an interface.
interface user_if #(
    type T = int
);
  typedef pkg::sized#() sized_t;
  T param;
  pkg::sized #(.IW(9))::id_t id9;
  sized_t::id_t id8;
endinterface

// The same in a module.
module user #(
    type T = int
);
  typedef pkg::sized#() sized_t;
  T param;
  pkg::sized #(.IW(9))::id_t id9;
  sized_t::id_t id8;
endmodule

module t;
  pkg::user #(pkg::sized #(.IW(5))::id_t) cu = new;
  user #(pkg::sized #(.IW(5))::id_t) mu ();
  user_if #(pkg::sized #(.IW(5))::id_t) iu ();
  pkg::same #() same8 = new;
  pkg::same #(.IW(3)) same3 = new;
  pkg::derived #() derived8 = new;
  pkg::derived #(.IW(3)) derived3 = new;
  pkg::counter #(.IW(3)) counter3 = new;
  pkg::counter #(.IW(5)) counter5 = new;
  initial begin
    same8.check();
    same3.check();
    derived8.check();
    derived3.check();
    counter3.check();
    counter5.check();
    `checkd(pkg::counter#(.IW(3))::count, 4);
    `checkd(pkg::counter#(.IW(5))::count, 6);
    `checkd(pkg::plain::ONES, 31);
    `checkd($bits(cu.sum), 11);
    `checkd($bits(cu.param), 5);
    `checkd($bits(cu.id7), 7);
    `checkd($bits(cu.id8), 8);
    `checkd($bits(cu.id6), 6);
    `checkd($bits(mu.param), 5);
    `checkd($bits(mu.id9), 9);
    `checkd($bits(mu.id8), 8);
    mu.id9 = 9'h1ff;
    `checkd(mu.id9, 9'h1ff);
    `checkd($bits(iu.param), 5);
    `checkd($bits(iu.id9), 9);
    `checkd($bits(iu.id8), 8);
    `checkd($bits(types_pkg::id9_t), 9);
    `checkd(types_pkg::id9, 9'h1ff);
  end

  pkg::master #(.IW(5)) ma;
  pkg::master #(.IW(6)) mb;
  pkg::driver #(.IW(5)) da;
  pkg::driver #(.IW(6)) db;
  initial begin
    da = new;
    ma = new(da);
    ma.run();
    db = new;
    mb = new(db);
    mb.run();
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
