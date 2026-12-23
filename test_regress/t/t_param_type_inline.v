// DESCRIPTION: Verilator: Enum and struct types declared where they are used
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module sub #(
    parameter type T = int
);
  int bits = $bits(T);
endmodule

class Cls #(
    type T = int
);
  static function int bits();
    return $bits(T);
  endfunction
endclass

class ClsExtNested extends Cls #(struct packed {
  enum logic [2:0] {EXTN_A, EXTN_B} e;
  logic [8:0] f;
});
endclass

module t;
  // An enum inside of the struct
  initial begin
    `checkd(ClsExtNested::bits(), 12);
    `checkd(Cls#(struct packed {enum logic [3:0] {ARG_A, ARG_B} e; logic [8:0] f;})::bits(), 13);
    `checkd($bits(struct packed {enum logic [4:0] {BITS_A, BITS_B} e; logic [8:0] f;}), 14);
  end

  // Each generate block has its own names
  if (1) begin : gen_a
    sub #(.T(enum logic [1:0] {GEN_A, GEN_B})) u ();
    initial begin
      `checkd(u.bits, 2);
      `checkd(GEN_B, 1);
    end
  end
  if (1) begin : gen_b
    sub #(.T(enum logic [3:0] {GEN_B, GEN_A})) u ();
    initial begin
      `checkd(u.bits, 4);
      `checkd(GEN_B, 0);
    end
  end

  // Each procedural block has its own names
  initial begin
    begin
      `checkd(Cls#(enum logic [14:0] {BLK_A, BLK_B})::bits(), 15);
      `checkd(BLK_B, 1);
    end
    begin
      `checkd(Cls#(enum logic [15:0] {BLK_B, BLK_A})::bits(), 16);
      `checkd(BLK_B, 0);
    end
  end

  // The loop control is outside of the generate blocks
  int gen_for_last;
  for (genvar i = 0; i < $bits(struct packed {logic [6:0] f;}); ++i) begin : gen_for
    if (i == 6) assign gen_for_last = i;
  end
  initial begin
    #1;
    `checkd(gen_for_last, 6);
  end

  // Types of a fork, declared where used and by a typedef
  int forked;
  int forked_typedef;
  initial begin
    fork
      typedef logic [13:0] forked_t;
      forked = $bits(struct packed {logic [11:0] f;});
      forked_typedef = $bits(forked_t);
    join
    `checkd(forked, 12);
    `checkd(forked_typedef, 14);
  end

  // A fork that outlives its task, also with a variable of the fork
  int forked_later;
  task automatic fork_later(int arg);
    fork
      localparam int W = 3;
      int from_arg = arg;
      enum logic [1:0] {LATER_A, LATER_B} e = LATER_B;
      begin
        #1;
        forked_later = from_arg + int'(e) + $bits(struct packed {logic [W-1:0] f;});
      end
    join_none
    arg = 100;
  endtask
  initial begin
    fork_later(20);
    #2;
    `checkd(forked_later, 24);
  end

  initial begin
    #3;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
