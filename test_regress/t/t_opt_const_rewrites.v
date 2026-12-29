// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  logic [6:0] cmp_operand;
  logic cmp_no_one_x_eq;
  logic cmp_no_one_x_neq;
  logic cmp_no_one_x_gt;
  logic cmp_no_one_x_gte;
  logic cmp_no_one_x_lt;
  logic cmp_no_one_x_lte;
  logic cmp_one_x_eq;
  logic cmp_one_x_neq;
  logic cmp_one_x_gt;
  logic cmp_one_x_gte;
  logic cmp_one_x_lt;
  logic cmp_one_x_lte;
  logic cmp_known_eq;
  logic cmp_known_neq;
  logic cmp_known_gt;
  logic cmp_known_gte;
  logic cmp_known_lt;
  logic cmp_known_lte;

  assign cmp_no_one_x_eq = 15'bx000_0000_0000_000 == 15'(cmp_operand);
  assign cmp_no_one_x_neq = 15'bx000_0000_0000_000 != 15'(cmp_operand);
  assign cmp_no_one_x_gt = 15'bx000_0000_0000_000 > 15'(cmp_operand);
  assign cmp_no_one_x_gte = 15'bx000_0000_0000_000 >= 15'(cmp_operand);
  assign cmp_no_one_x_lt = 15'bx000_0000_0000_000 < 15'(cmp_operand);
  assign cmp_no_one_x_lte = 15'bx000_0000_0000_000 <= 15'(cmp_operand);
  assign cmp_one_x_eq = 15'b0100_0000_0000_00x == 15'(cmp_operand);
  assign cmp_one_x_neq = 15'b0100_0000_0000_00x != 15'(cmp_operand);
  assign cmp_one_x_gt = 15'b0100_0000_0000_00x > 15'(cmp_operand);
  assign cmp_one_x_gte = 15'b0100_0000_0000_00x >= 15'(cmp_operand);
  assign cmp_one_x_lt = 15'b0100_0000_0000_00x < 15'(cmp_operand);
  assign cmp_one_x_lte = 15'b0100_0000_0000_00x <= 15'(cmp_operand);
  assign cmp_known_eq = 15'h2000 == 15'(cmp_operand);
  assign cmp_known_neq = 15'h2000 != 15'(cmp_operand);
  assign cmp_known_gt = 15'h2000 > 15'(cmp_operand);
  assign cmp_known_gte = 15'h2000 >= 15'(cmp_operand);
  assign cmp_known_lt = 15'h2000 < 15'(cmp_operand);
  assign cmp_known_lte = 15'h2000 <= 15'(cmp_operand);

  initial begin
    cmp_operand = '0;
    #1;
    `checkh({cmp_no_one_x_eq, cmp_no_one_x_neq, cmp_no_one_x_gt,
             cmp_no_one_x_gte, cmp_no_one_x_lt, cmp_no_one_x_lte}, 6'b100101);
    `checkh({cmp_one_x_eq, cmp_one_x_neq, cmp_one_x_gt, cmp_one_x_gte,
             cmp_one_x_lt, cmp_one_x_lte}, 6'b011100);
    `checkh({cmp_known_eq, cmp_known_neq, cmp_known_gt, cmp_known_gte,
             cmp_known_lt, cmp_known_lte}, 6'b011100);

    cmp_operand = 7'h7f;
    #1;
    `checkh({cmp_no_one_x_eq, cmp_no_one_x_neq, cmp_no_one_x_gt,
             cmp_no_one_x_gte, cmp_no_one_x_lt, cmp_no_one_x_lte}, 6'b010011);
    `checkh({cmp_one_x_eq, cmp_one_x_neq, cmp_one_x_gt, cmp_one_x_gte,
             cmp_one_x_lt, cmp_one_x_lte}, 6'b011100);
    `checkh({cmp_known_eq, cmp_known_neq, cmp_known_gt, cmp_known_gte,
             cmp_known_lt, cmp_known_lte}, 6'b011100);
  end

  logic [1:0] cmp_module_operand;
  logic cmp_module_gt;
  logic cmp_module_eq;
  logic [6:0] cmp_z_operand;

  assign cmp_module_gt = 3'b1z0 > 3'(cmp_module_operand);
  assign cmp_module_eq = 3'(cmp_module_operand) == 3'bz11;

  function automatic logic [11:0] cmp_z(input logic [6:0] value);
    return {
      15'bz000_0000_0000_000 == 15'(value),
      15'bz000_0000_0000_000 != 15'(value),
      15'bz000_0000_0000_000 > 15'(value),
      15'bz000_0000_0000_000 >= 15'(value),
      15'bz000_0000_0000_000 < 15'(value),
      15'bz000_0000_0000_000 <= 15'(value),
      15'b0100_0000_0000_00z == 15'(value),
      15'b0100_0000_0000_00z != 15'(value),
      15'b0100_0000_0000_00z > 15'(value),
      15'b0100_0000_0000_00z >= 15'(value),
      15'b0100_0000_0000_00z < 15'(value),
      15'b0100_0000_0000_00z <= 15'(value)
    };
  endfunction

  initial begin
    cmp_module_operand = 2'b00;
    #1;
    `checkh({cmp_module_gt, cmp_module_eq}, 2'b10);
    cmp_module_operand = 2'b11;
    #1;
    `checkh({cmp_module_gt, cmp_module_eq}, 2'b11);

    cmp_z_operand = '0;
    #1;
    `checkh(cmp_z(cmp_z_operand), {6'b100101, 6'b011100});
    cmp_z_operand = 7'h7f;
    #1;
    `checkh(cmp_z(cmp_z_operand), {6'b010011, 6'b011100});
  end

  bit [7:0] fmt_p;
  bit [7:0] fmt_q;
  wire fmt_a = fmt_p < fmt_q;
  wire fmt_y = ^{fmt_a, ~fmt_a, ~fmt_a, 1'b1};

  // A one bit expression formats as one digit
  initial begin
    string fmt_s;
    string fmt_exp;
    for (int i = 0; i < 100; ++i) begin
      fmt_p = 8'(i * 3);
      fmt_q = 8'(i * 7);
      #1;
      fmt_exp = fmt_a ? "0" : "1";
      fmt_s = $sformatf("%b", fmt_y);
      `checks(fmt_s, fmt_exp);
      fmt_s = $sformatf("%h", fmt_y);
      `checks(fmt_s, fmt_exp);
      fmt_s = $sformatf("%o", fmt_y);
      `checks(fmt_s, fmt_exp);
    end
  end

  bit red_done;

  bit [6:0] mask_a;
  bit [6:0] mask_b;
  logic [6:0] mask_logic_value;
  bit [6:0] mask_left;
  bit [6:0] mask_right;
  bit [6:0] mask_no_const;
  logic [6:0] mask_fourstate;
  bit [6:0] mask_unknown;

  assign mask_left = 7'h2d & (mask_a ^ 7'h53);
  assign mask_right = (mask_b ^ 7'h53) & 7'h2d;
  assign mask_no_const = (mask_a ^ mask_b) & 7'h2d;
  assign mask_fourstate = 7'h2d & (mask_logic_value ^ 7'h53);
  assign mask_unknown = (mask_a ^ 7'h53) & 7'b01x_1101;

  initial begin
    for (int i = 0; i < 128; ++i) begin
      mask_a = i[6:0];
      mask_b = {i[5:0], i[6]};
      mask_logic_value = i[6:0];
      #1;
      `checkh(mask_left, {1'b0, mask_a[5], 1'b0, mask_a[3], mask_a[2], 1'b0,
                          ~mask_a[0]});
      `checkh(mask_right, {1'b0, mask_b[5], 1'b0, mask_b[3], mask_b[2], 1'b0,
                           ~mask_b[0]});
      `checkh(mask_no_const, {1'b0, mask_a[5] ^ mask_b[5], 1'b0,
                              mask_a[3] ^ mask_b[3], mask_a[2] ^ mask_b[2], 1'b0,
                              mask_a[0] ^ mask_b[0]});
      `checkh(mask_fourstate, {1'b0, mask_logic_value[5], 1'b0, mask_logic_value[3],
                                mask_logic_value[2], 1'b0, ~mask_logic_value[0]});
      `checkh(mask_unknown, {1'b0, mask_a[5], 1'b0, mask_a[3], mask_a[2], 1'b0,
                             ~mask_a[0]});
    end

    wait (red_done);
    $write("*-* All Finished *-*\n");
    $finish;
  end

  bit [6:0] red_a;
  bit [6:0] red_b;
  bit [6:0] red_onehot_a;
  bit [6:0] red_onehot_b;
  bit [6:0] red_x_a;
  logic red_dynamic;
  logic red_onehot_dynamic;
  logic red_x;

  assign red_dynamic = |(red_a ^ red_b);
  assign red_onehot_dynamic = |(red_onehot_a ^ red_onehot_b);
  assign red_x = |(red_x_a ^ 7'bx00_0000);

  initial begin
    red_done = 1'b0;
    for (int i = 0; i < 128; ++i) begin
      red_a = i[6:0];
      red_b = {i[5:0], i[6]};
      if (i < 14) begin
        red_onehot_a = '0;
        red_onehot_b = i[0] ? 7'b1 << (i >> 1) : '0;
      end
      if (i < 2) red_x_a = i[6:0];
      #1;
      `checkh(red_dynamic, (red_a != red_b));
      if (i < 14) `checkh(red_onehot_dynamic, i[0]);
      if (i < 2) `checkh(red_x, i[0]);
    end
    red_done = 1'b1;
  end
endmodule
