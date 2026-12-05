// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2024 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package coverage_pkg;
  localparam int LIMIT = 3;
endpackage

// verilog_format: off
`define stop $stop
`define COVER_PAIR(a, b) ((a) && \
                         (b))
// verilog_format: on

class cls;
  rand int x;
endclass

module t (
    input clk
);

  integer cyc;
  initial cyc = 1;

  logic [63:32] cyc2;
  always_comb cyc2 = cyc;

  integer some_int;
  integer other_int;
  logic some_bool;
  logic [1:0] assign_lhs;

  wire t1 = cyc[0];
  wire t2 = cyc[1];
  wire t3 = cyc[2];
  wire t4 = cyc[3];

  localparam bit ONE = 1'b1;
  localparam bit ZERO = 1'b0;

  function automatic bit invert(bit x);
    return ~x;
  endfunction

  function automatic bit and_oper(bit a, bit b);
    return a & b;
  endfunction

  localparam int NUM_INTFS = 4;
  intf the_intfs[NUM_INTFS-1:0] ();
  genvar intf_i;
  for (intf_i = 0; intf_i < NUM_INTFS; intf_i++) begin
    always_comb the_intfs[intf_i].t = cyc[intf_i];
  end

  logic case_bool;  // Assigned in a case item below
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if ((~cyc[0] && cyc[1]) || (~cyc[2] && cyc[3])) $write("");
    if ((~cyc2[32] && cyc2[33]) || (~cyc2[34] && cyc2[35])) $write("");
    if ((~the_intfs[0].t && the_intfs[1].t) || (~the_intfs[2].t && the_intfs[3].t)) $write("");
    if ((~t1 && t2) || (~t3 && t4)) $write("");
    if (t3 && (t1 == t2)) $write("");
    if (123 == (124 - 32'(t1 || t2))) $write("");
    some_int <= (t2 || t3) ? 345 : 567;
    some_bool <= t1 && t2;
    if (t1 & t2) $write("");
    if ((!t1 && t2) | (~t3 && t4)) $write("");
    if (t1 ^ t2) $write("");
    if (~(t1 & t2)) $write("");
    if (t1 -> t2) $write("");
    if (t1 <-> t2) $write("");
    if (&cyc[2:0]) $write("");
    if (&cyc[3:2]) $write("");
    if (|cyc[2:0]) $write("");
    if (^cyc[2:0]) $write("");
    if (|cyc[2:0] || cyc[3]) $write("");
    if (t1 & t2 & 1'b1) $write("");
    if (t1 & t2 & 1'b0) $write("");
    if (t1 & t2 & ONE) $write("");
    if (t1 & t2 & ZERO) $write("");
    if (t1 && t2) begin
      $write("");
    end
    else if (t1 || t2) begin
      $write("");
    end
    if (invert(t1) && t2) $write("");
    if (and_oper(t1, t2)) $write("");
    if (t2 && t3) begin
      if (t1 && t2) $write("");
    end
    // expressions in case items, counted only when their item runs
    case (cyc[3:2])
      2'b00: if (t1 && t2) $write("");
      2'b01: case_bool <= t1 || t2;
      2'b11: if (t1 || t2) $write("");  // cyc stops at 9, so never runs
      default: ;
    endcase
    // nothing after a $stop is covered, including inside case items
    if (cyc == 100) begin
      `stop;
      case (cyc[0])
        1'b0: if (t1 && t2) $write("");
        default: ;
      endcase
    end
    if (0 == 1) begin
      for (int loop_var = 0; loop_var < 1; loop_var++) begin
        if (cyc[loop_var] && t2) $write("");
      end
    end
    for (int loop_var_2 = 0; loop_var_2 < 32; loop_var_2 += 2) begin
      if (cyc[loop_var_2] | cyc[loop_var_2+1]) $write("");
    end
    // stop at the first layer even if there's more to find
    if ((cyc[3+32'(t1&&t2)+:2] == cyc[5+32'(t3||t4)+:2]) || cyc[31]) $write("");
    // impossible branches and redundant terms
    if ((t1 && t2) && ~(t1 && t3) && (t1 || t4)) $write("");
    if ((cyc[0] && cyc[1]) && ~(cyc[0] && cyc[2]) && (cyc[0] || cyc[3])) $write("");
    // demonstrate current limitations of term matching scheme
    if ((cyc[0] && cyc[1]) && ~(cyc[1-1] && cyc[2]) && (cyc[2-2] || cyc[3])) $write("");
    //verilator coverage_off
    if (t1 && t2) $write("");
    //verilator coverage_on
    if ((~t1 && t2) || (~t3 && t4)) $write("");
    // intentionally testing wonkified expression terms
    if (cyc[0] & cyc[1]) $write("");
    // for now each ternary condition is considered in isolation
    other_int <= t1 ? t2 ? 1 : 2 : 3;
    // no expression coverage for multi-bit expressions
    if ((cyc[1:0] & cyc[3:2]) == 2'b11) $write("");
    // truth table is too large
    if (^cyc[6:0]) $write("");
    // this one is too big even for t_cover_expr_max
    if (^cyc) $write("");
    if (cyc == 9) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  always_comb begin
    if (t1 && t2) $write("");
  end

  assign assign_lhs[0] = t1 && t2;
  assign assign_lhs[1] = (t1 && t2) || (t3 && t4);

  logic ta, tb, tc;
  initial begin
    automatic cls obj = new;
    automatic cls null_obj = null;
    automatic int q[5];
    automatic int qv[$];

    q = '{1, 2, 2, 4, 3};
    // lambas not handled
    // NB: there is a bug w/ tracing find_first (maybe lambdas in general?)
    //     tracing_off does not work around the bug
    qv = q.find_first with (item[0] & item[1]);
    ta = '1;
    tb = '0;
    tc = '0;
    while (ta || tb || tc) begin
      tc = tb;
      tb = ta;
      ta = '0;
    end
    if (!bit'(obj.randomize() with {x < 100;})) $write("");
    if (null_obj != null && null_obj.x == 5) $write("");
  end

  sub the_sub_1 (
      .p(t1),
      .q(t2)
  );
  sub the_sub_2 (
      .p(t3),
      .q(t4)
  );
  // TODO -- non-process expressions
  sub the_sub_3 (
      .p(t1 ? t2 : t3),
      .q(t4)
  );

  typedef struct packed {
    logic flag;
    logic [2:0] value;
  } payload_t;
  typedef struct packed {
    logic [2:0] padding;
    payload_t payload;
  } record_t;
  typedef union packed {
    payload_t primary;
    payload_t alternate;
    logic [3:0] raw;
  } overlay_t;

  record_t record;
  record_t records[2];
  overlay_t overlay;
  always_comb begin
    record = record_t'(cyc);
    records[0] = record_t'(cyc);
    records[1] = record_t'(~cyc);
    overlay = overlay_t'(cyc);
  end
  always @(posedge clk) begin
    if (record.payload.flag && record.payload.value == 3'b001) $write("");
    if (records[t1].payload.flag || records[t2].payload.value[1]) $write("");
    if (overlay.primary.flag && t1) $write("");
    if (overlay.alternate.flag && t1) $write("");
    if (overlay.primary.flag && !overlay.alternate.flag) $write("");
    if (overlay.raw[3] && !overlay.primary.flag) $write("");
    if (records[cyc % 2].payload.flag && 32'(cyc[2:0]) <= coverage_pkg::LIMIT) $write("");
    if ((record.payload.flag && t1) || (record.payload.flag && t2)) $write("");
    if (`COVER_PAIR(record.payload.flag, record.payload.value == 3'b001)) $write("");
    // verilog_format: off
    if ((record.payload.value ==
         3'b010) && t1) $write("");
    if ($test$plusargs("a string continued onto the following line \
with an expression after it")) $write(""); if ($unsigned(t2) && t4) $write("");
    // verilog_format: on
  end

  expr_params #(.LIMIT(3)) params_3 (clk, cyc);
  expr_params #(.LIMIT(5)) params_5 (clk, cyc);

  // TODO
  // pragma for expr coverage off / on
  // investigate cover point sorting in annotated source
  // consider reporting don't care terms
  //
  // Branches which are statically impossible to reach are still reported.
  // E.g.
  // -000000  point: type=expr comment=(t1=1 && t2=1 && 1'h0=1) result=1 hier=top.t
  // These could potentially be pruned, but they currently follow suit for
  // what branch coverage does.  Perhaps a switch should be added to not
  // count statically impossible things.

endmodule

module sub (
    input p,
    input q
);

  always_comb begin
    if (p && q) $write("");
  end

endmodule

interface intf ();
  logic t;
endinterface

module expr_params #(
    parameter int LIMIT = 2
) (
    input clk,
    input int value
);
  localparam int ALIAS = LIMIT;
  localparam string LABEL = "active";
  localparam real SCALE = 0.5;
  for (genvar lane = 0; lane < 2; lane++) begin : g_lane
    always @(posedge clk) begin
      if (lane == 0 && value < LIMIT) $write("");
      if (value == lane && value == ALIAS) $write("");
      if (value == lane && value == 0) $write("");
    end
  end
  always @(posedge clk) begin
    if (value < LIMIT && value < ALIAS) $write("");
    if (LABEL == "active" && value < LIMIT) $write("");
    if (SCALE < real'(value) && value < LIMIT) $write("");
  end
  let low_bits = value[0] && value[1];
  always @(posedge clk) begin
    if (low_bits && value[2]) $write("");
  end
endmodule
