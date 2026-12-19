// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package libp;

  class Base;
    rand int x;
    rand int u;  // Constrained only by the consumer

    constraint c_x {x inside {[10 : 19]};}

    function int get_x();
      return x;
    endfunction
  endclass

  // Never randomized by the consumer itself
  class Leaf;
    rand int y;
    constraint c_leaf {y inside {[10 : 14]};}
  endclass

  // No constraint in its hierarchy, so the library compiles it without a generator
  class Plain;
    rand int v;
  endclass

  // No pre_randomize, so super.pre_randomize() below gets an internal one
  class PreBase;
    rand int w;
  endclass
  class PreMid extends PreBase;
    int pre_count;
    function void pre_randomize();
      super.pre_randomize();
      ++pre_count;
    endfunction
  endclass

  // Randomizes in library code, which the consumer does not see
  class Gen;
    static function int run(Leaf l);
      return l.randomize();
    endfunction
    static function int runPre(PreMid p);
      return p.randomize();
    endfunction
  endclass

endpackage
