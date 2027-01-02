// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Types of a hierarchical block that are not set by the instance, but derived from the block's
// other parameters, must be elaborated separately for each set of parameter values.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class vec #(
    parameter int N = 1
);
  typedef logic [N-1:0] vec_t;
endclass

module t (
    input clk
);
  // Library models: d5, d9, s5, s9, b5, b9, c0, l5, l9, n5, n9, and in each of n5 and n9 two
  // leaves
  localparam int LIBRARY_MODELS = 15;

  int cyc = 0;
  logic [31:0] data;
  assign data = 32'h9e3779b9 * (cyc + 1);

  // Port expressions are as wide as the ports should be, or else there is a width warning
  logic [4:0] d5_out;
  logic [8:0] d9_out;
  logic [5:0] s5_out;
  logic [9:0] s9_out;
  logic [31:0] b5_out;
  logic [31:0] b9_out;
  logic [4:0] c0_out;
  logic [4:0] l5_out;
  logic [8:0] l9_out;
  logic [11:0] n5_out;
  logic [19:0] n9_out;

  param_default #(.W(5)) d5 (.clk, .in(data[4:0]), .out(d5_out));
  param_default #(.W(9)) d9 (.clk, .in(data[8:0]), .out(d9_out));
  lparam_struct #(.W(5)) s5 (.clk, .in(data[5:0]), .out(s5_out));
  lparam_struct #(.W(9)) s9 (.clk, .in(data[9:0]), .out(s9_out));
  lparam_body #(.W(5)) b5 (.clk, .in(data), .out(b5_out));
  lparam_body #(.W(9)) b9 (.clk, .in(data), .out(b9_out));
  lparam_const c0 (.clk, .in(data[4:0]), .out(c0_out));
  late_linked #(.W(5)) l5 (.clk, .in(data[4:0]), .out(l5_out));
  late_linked #(.W(9)) l9 (.clk, .in(data[8:0]), .out(l9_out));
  nested #(.W(5)) n5 (.clk, .in(data[11:0]), .out(n5_out));
  nested #(.W(9)) n9 (.clk, .in(data[19:0]), .out(n9_out));

  logic [31:0] prev;
  always @(posedge clk) prev <= data;

  always @(negedge clk) begin
    cyc <= cyc + 1;
    if (cyc > 0) begin
      `checkh(d5_out, ~prev[4:0]);
      `checkh(d9_out, ~prev[8:0]);
      // The low bit moves above the W bits, which are inverted
      `checkh(s5_out, {prev[0], ~prev[5:1]});
      `checkh(s9_out, {prev[0], ~prev[9:1]});
      // {$bits(pair_t), $bits(elem_t), W bits of data}
      `checkh(b5_out, {8'd13, 8'd5, 11'd0, prev[4:0]});
      `checkh(b9_out, {8'd21, 8'd9, 7'd0, prev[8:0]});
      `checkh(c0_out, {prev[0], prev[4:1]});
      `checkh(l5_out, ~prev[4:0]);
      `checkh(l9_out, ~prev[8:0]);
      // Two lparam_struct, exchanged
      `checkh(n5_out, {prev[0], ~prev[5:1], prev[6], ~prev[11:7]});
      `checkh(n9_out, {prev[0], ~prev[9:1], prev[10], ~prev[19:11]});
    end
    if (cyc == 20) begin
`ifdef VERILATOR
`ifdef TEST_HIER
      // Every block instance is a library model, with its own thread
      `checkh($c32("Verilated::threadContextp()->threadsInModels()"), 1 + LIBRARY_MODELS);
`endif
`endif
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

// Type parameter left at its default
module param_default #(
    parameter int W = 4,
    parameter type T = logic [W-1:0]
) (
    input clk,
    input T in,
    output T out
);
  /*verilator hier_block*/
  always_ff @(posedge clk) out <= ~in;
endmodule

// Structure in the parameter port list, used by the ports
module lparam_struct #(
    parameter int W = 4,
    localparam type IN_T = struct packed {
      logic [W-1:0] value;
      logic flag;
    },
    localparam type OUT_T = struct packed {
      logic flag;
      logic [W-1:0] value;
    }
) (
    input clk,
    input IN_T in,
    output OUT_T out
);
  /*verilator hier_block*/
  always_ff @(posedge clk) begin
    out.flag <= in.flag;
    out.value <= ~in.value;
  end
endmodule

// Types in the body, that depend on each other
module lparam_body #(
    parameter int W = 4
) (
    input clk,
    input [31:0] in,
    output logic [31:0] out
);
  /*verilator hier_block*/
  localparam type elem_t = logic [W-1:0];
  localparam type pair_t = struct packed {
    elem_t high;
    logic [2:0] pad;
    elem_t low;
  };
  pair_t pair;
  always_ff @(posedge clk) begin
    pair.high <= elem_t'(in);
    pair.pad <= '1;
    pair.low <= '1;
  end
  assign out = {8'($bits(pair_t)), 8'($bits(elem_t)), 16'(pair.high)};
endmodule

// Structure that does not depend on any parameter
module lparam_const #(
    localparam type T = struct packed {
      logic [3:0] value;
      logic flag;
    }
) (
    input clk,
    input T in,
    output logic [4:0] out
);
  /*verilator hier_block*/
  always_ff @(posedge clk) out <= {in.flag, in.value};
endmodule

// Types that are only known once expressions and classes of the block are resolved
module late_linked #(
    parameter int W = 4,
    parameter type PARAM_T = vec#(W)::vec_t,
    localparam type LPARAM_T = vec#(W)::vec_t,
    localparam type VECTOR_T = logic [W-1:0]
) (
    input clk,
    input PARAM_T in,
    output VECTOR_T out
);
  /*verilator hier_block*/
  localparam type port_t = type(in);
  localparam type expr_t = type(in + 1'b1);
  LPARAM_T tmp;
  port_t tmp_port;
  expr_t tmp_expr;
  assign tmp = in;
  assign tmp_port = tmp;
  assign tmp_expr = tmp_port;
  always_ff @(posedge clk) out <= ~tmp_expr;
endmodule

// Hierarchical block with derived types, that passes a derived width to other such blocks
module nested #(
    parameter int W = 4,
    localparam type HALF_T = struct packed {logic [W:0] bits;},
    localparam type BOTH_T = struct packed {
      HALF_T high;
      HALF_T low;
    }
) (
    input clk,
    input BOTH_T in,
    output BOTH_T out
);
  /*verilator hier_block*/
  lparam_struct #(.W($bits(HALF_T) - 1)) low (.clk, .in(in.high), .out(out.low));
  lparam_struct #(.W($bits(HALF_T) - 1)) high (.clk, .in(in.low), .out(out.high));
endmodule
