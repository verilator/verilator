// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// The names of packages, classes and arrays that are not random are protected

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

package secret_pkg;
  bit [3:0] secret_pkg_arr[2];
endpackage

class secret_base;
  bit [3:0] secret_arr[2];
  rand bit [3:0] x;
  constraint c {
    unique {secret_arr};
    unique {secret_pkg::secret_pkg_arr};
  }
  function int with_local(bit [3:0] a, bit [3:0] b);
    bit [3:0] secret_local[2];
    secret_local = '{a, b};
    return this.randomize() with {
      unique {local::secret_local};
      x == 3;
    };
  endfunction
endclass

class secret_derived extends secret_base;
  constraint c_derived {unique {secret_arr};}
endclass

module t;
  initial begin
    automatic secret_derived o = new;
    int ok;

    o.secret_arr = '{1, 2};
    secret_pkg::secret_pkg_arr = '{1, 2};
    ok = o.randomize();
    `checkd(ok, 1);
    ok = o.with_local(1, 2);
    `checkd(ok, 1);
    `checkd(o.x, 4'd3);
    ok = o.with_local(1, 1);
    `checkd(ok, 0);
    ok = o.randomize() with {
      unique {secret_arr};
      x == 4;
    };
    `checkd(ok, 1);
    `checkd(o.x, 4'd4);

    secret_pkg::secret_pkg_arr[1] = 1;
    ok = o.randomize();
    `checkd(ok, 0);
    secret_pkg::secret_pkg_arr[1] = 2;
    o.secret_arr[1] = 1;
    ok = o.randomize();
    `checkd(ok, 0);
    ok = o.randomize() with {unique {secret_arr};};
    `checkd(ok, 0);
    ok = o.with_local(1, 2);
    `checkd(ok, 0);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
