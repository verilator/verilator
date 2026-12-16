// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2009 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;

  // See also t_math_width

  // This shows the uglyness in width warnings across param modules
  // TODO: Would be nice to also show relevant parameter settings
  p #(.WIDTH(4)) p4 (.in(4'd0));
  p #(.WIDTH(5)) p5 (.in(5'd0));

  //====
  localparam [3:0] XS = 'hx;  // User presumably intended to use 'x

  //====
  wire [4:0] c = 1'b1 << 2;  // No width warning, as is common syntax
  wire [4:0] d = (1'b1 << 2) + 5'b1;  // Has warning as not obvious what expression width is

  //====
  localparam WIDTH = 6;
  wire one_bit;
  wire [2:0] shifter = 1;
  wire [WIDTH-1:0] masked = (({{(WIDTH) {1'b0}}, one_bit}) << shifter);

  //====
  // We presently warn here, in theory we could detect if the number of one bit additions could overflow the LHS
  wire one = 1;
  wire [2:0] cnt = (one + one + one + one);

  // Not harmless > or >= compared with something wider (as different results if "a" wider)
  localparam [40:0] THREE = 3;
  int a;
  initial for (a = 0; a > THREE; ++a) $display(a);
  initial for (a = 0; a >= THREE; ++a) $display(a);

  initial if (THREE) $stop;

  // A cast of a call or reference must not suppress warnings in its definition.
  int cast_value = 6'd45 + 5'd25;
  initial begin
    $display("%0d", int'(cast_add(6'd45, 5'd25)));
    $display("%0d", int'(cast_value));
    $display("%0d", int'(CAST_ENUM_VALUE));
  end
  function automatic int cast_add(input logic [5:0] lhs, input logic [4:0] rhs);
    return lhs + rhs;
  endfunction
  typedef enum int { CAST_ENUM_VALUE = 6'd45 + 5'd25 } cast_enum_t;

  // A non-integral cast does not suppress operand width warnings, even when nested.
  initial begin
    $display("%f", real'(6'd45 == 5'd25));
    $display("%0d", int'(real'(6'd45 == 5'd25)));
    $display("%0d", 32'(real'(6'd45 == 5'd25)));
  end

  // Casting the result does not change the argument or lambda width checks.
  initial begin
    logic [4:0] values[$];
    $display("%0d", int'(cast_add(7'd100, 4'd3)));
    $display("%0d", int'(values.sum() with (item == 7'd100)));
  end

  // A nested cast's type expression is checked independently of its operand.
  initial $display("%0d", int'(type(6'd45 == 5'd25)'(1'b1)));

  // An associative array index of a different width than an integral or enum key is
  // truncated or extended.
  initial begin
    typedef enum bit [1:0] {ASSOC_A} assoc_enum_t;
    int by_byte[bit [7:0]];
    int by_enum[assoc_enum_t];
    bit [15:0] wide_index;
    bit narrow_index;
    wide_index = 16'h1234;
    narrow_index = 1'b1;
    by_byte[narrow_index] = 1;
    by_byte.exists(narrow_index);
    by_byte.delete(narrow_index);
    by_enum[narrow_index] = 1;
    by_enum.exists(narrow_index);
    by_enum.delete(narrow_index);
    by_byte[wide_index] = 1;
    by_byte.exists(wide_index);
    by_byte.delete(wide_index);
    by_enum[wide_index] = 1;
    by_enum.exists(wide_index);
    by_enum.delete(wide_index);
  end

endmodule

module p #(
    parameter WIDTH = 64
) (
    input [WIDTH-1:0] in
);
  wire [4:0] out = in;
endmodule
