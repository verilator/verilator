// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2009 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package testpackage;
  localparam PARAM = 1024 >> 3;
endpackage
import testpackage::*;

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%0x exp='h%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;

  localparam P3 = 3;
  localparam P4 = f_add(P3, 1);
  localparam P8 = f_add2(P3, P3, f_add(1, 1));
  localparam P5 = f_while(7);
  localparam P16 = f_for(P4);
  localparam P18 = f_case(P4);
  localparam P6 = f_return(P4);
  localparam P128 = f_package();
  localparam [15:0] PSEL = f_concat_sel(16'h4321);
  localparam P0 = f_out_of_bounds(3);
  localparam P1 = f_desc_out_of_bounds(5);
  localparam P0_ABOVE = f_desc_out_of_bounds(6);
  localparam P0_BELOW = f_desc_out_of_bounds(2);
  localparam P44 = f_local_typedef(5);

  typedef struct packed {logic [7:0] data;} type_t;
  typedef type_t [1:0] flist;
  localparam flist PLIST = {8'd4, 8'd8};
  localparam flist PARR = f_list_swap_2(PLIST);
  typedef struct packed {
    logic first;
    logic second;
    logic [31:0] data;
  } bigstruct_t;
  localparam bigstruct_t bigparam = f_return_struct(1'b1, 1'b0, 32'hfff12fff);

  // Packed selects of unpacked array elements and structure members
  typedef bit [6:0] bytes_t[3:0];

  function automatic bytes_t f_array_select(input bit set_lsb);
    for (int i = 0; i < 4; ++i) begin
      f_array_select[i] = 7'(16 * (i + 1));
      f_array_select[i][0] = set_lsb;
      f_array_select[i][6:5] = i[1:0];
    end
  endfunction

  localparam bytes_t ARRAY_A = f_array_select(1'b0);
  localparam bytes_t ARRAY_B = f_array_select(1'b1);
  localparam bytes_t ARRAY_A2 = f_array_select(1'b0);

  // A packed select makes only the written default element explicit
  function automatic bytes_t f_default_select();
    bytes_t a;
    a[1][0] = 1'b1;
    a[2][5:4] = 2'b10;
    return a;
  endfunction

  localparam bytes_t DEFAULT_SELECT = f_default_select();

  typedef bit [1:0][2:0] packed2_t;
  typedef packed2_t nested_t[2:0];

  function automatic nested_t f_nested();
    for (int i = 0; i < 3; ++i) begin
      f_nested[i] = '0;
      f_nested[i][0] = 3'(i + 1);
      f_nested[i][1][0] = 1'b1;
      f_nested[i][1][2] = i[0];
    end
  endfunction

  localparam nested_t NESTED = f_nested();

  typedef bit [4:0] grid_t[0:1][2:4];

  function automatic grid_t f_grid();
    for (int i = 0; i < 2; ++i) begin
      for (int j = 2; j <= 4; ++j) begin
        f_grid[i][j] = '0;
        f_grid[i][j][2:0] = 3'(i * 3 + j);
        f_grid[i][j][4] = 1'((i ^ j) & 1);
      end
    end
  endfunction

  localparam grid_t GRID = f_grid();

  typedef struct {
    bit [6:0] data;
    bit [2:0] flags;
  } unpacked_struct_t;

  function automatic unpacked_struct_t f_struct();
    f_struct.data = 7'h7f;
    f_struct.flags = 3'b011;
    f_struct.data[3:0] = 4'hx;
    f_struct.data[6] = 1'bx;
    f_struct.flags[1] = 1'b0;
  endfunction

  localparam unpacked_struct_t STRUCT = f_struct();

  typedef unpacked_struct_t struct_array_t[1:0];

  function automatic struct_array_t f_struct_array();
    f_struct_array[0].data = 7'h7f;
    f_struct_array[0].flags = 3'h7;
    f_struct_array[0].data[2:0] = 3'b010;
    f_struct_array[1] = f_struct_array[0];
    f_struct_array[1].flags[0] = 1'b0;
  endfunction

  localparam struct_array_t STRUCT_ARRAY = f_struct_array();

  typedef logic [6:0] four_state_t[1:0];

  function automatic four_state_t f_four_state();
    f_four_state[0] = 7'hx5;
    f_four_state[1] = 7'h7f;
    f_four_state[0][3:0] = 4'ha;
    f_four_state[1][3:0] = 4'hx;
  endfunction

  localparam four_state_t FOUR_STATE = f_four_state();

  typedef bit [7:0] indexed_t[2:0];

  // Exercise wide indices without making the width warning fatal.
  // verilator lint_off WIDTHTRUNC
  function automatic indexed_t f_indices(input logic [63:0] index);
    f_indices[0] = 8'h10;
    f_indices[1] = 8'h20;
    f_indices[2] = 8'h30;
    f_indices[index][7:4] = 4'hf;
  endfunction

  localparam indexed_t INDEX_1 = f_indices(64'd1);
  localparam indexed_t INDEX_X = f_indices(64'hx);
  localparam indexed_t INDEX_Z = f_indices(64'hz);
  localparam indexed_t INDEX_OOB = f_indices(64'd3);
  localparam indexed_t INDEX_HIGH = f_indices(64'hffff_ffff);

  function automatic integer f_wide_index(input logic [63:0] index);
    indexed_t a;
    a[0] = 8'h10;
    a[1] = 8'h20;
    a[2] = 8'h30;
    a[index][7:4] = 4'hf;
    return {8'd0, a[2], a[1], a[0]};
  endfunction
  // verilator lint_on WIDTHTRUNC

  // A generate condition keeps the full index width
  if (f_wide_index(64'h1_0000_0000) != 32'h0030_2010) $error;

  initial begin
`ifdef TEST_VERBOSE
    $display("P5=%0d P8=%0d P16=%0d P18=%0d", P5, P8, P16, P18);
`endif
    if (P3 !== 3) $stop;
    if (P4 !== 4) $stop;
    if (P5 !== 5) $stop;
    if (P6 !== 6) $stop;
    if (P8 !== 8) $stop;
    if (P16 !== 16) $stop;
    if (P18 !== 18) $stop;
    if (PARR[0] != PLIST[1]) $stop;
    if (PARR[1] != PLIST[0]) $stop;
    if (bigparam.first != 1'b1) $stop;
    if (bigparam.second != 1'b0) $stop;
    if (bigparam.data != 32'hfff12fff) $stop;
    if (P128 != 128) $stop;
    if (PSEL != 16'h1234) $stop;
    if (P0 !== 0) $stop;
    if (P1 !== 1) $stop;
    if (P0_ABOVE !== 0) $stop;
    if (P0_BELOW !== 0) $stop;
    if (P44 !== 44) $stop;
    `checkh(ARRAY_A[0], 7'h10);
    `checkh(ARRAY_A[1], 7'h20);
    `checkh(ARRAY_A[2], 7'h50);
    `checkh(ARRAY_A[3], 7'h60);
    `checkh(ARRAY_B[0], 7'h11);
    `checkh(ARRAY_B[1], 7'h21);
    `checkh(ARRAY_B[2], 7'h51);
    `checkh(ARRAY_B[3], 7'h61);
    `checkh(ARRAY_A2[0], ARRAY_A[0]);
    `checkh(ARRAY_A2[1], ARRAY_A[1]);
    `checkh(ARRAY_A2[2], ARRAY_A[2]);
    `checkh(ARRAY_A2[3], ARRAY_A[3]);

    `checkh(DEFAULT_SELECT[0], 7'h00);
    `checkh(DEFAULT_SELECT[1], 7'h01);
    `checkh(DEFAULT_SELECT[2], 7'h20);
    `checkh(DEFAULT_SELECT[3], 7'h00);

    `checkh(NESTED[0], 6'h09);
    `checkh(NESTED[1], 6'h2a);
    `checkh(NESTED[2], 6'h0b);

    `checkh(GRID[0][2], 5'h02);
    `checkh(GRID[0][3], 5'h13);
    `checkh(GRID[0][4], 5'h04);
    `checkh(GRID[1][2], 5'h15);
    `checkh(GRID[1][3], 5'h06);
    `checkh(GRID[1][4], 5'h17);

    // Untouched four-state bits retain X, and four-state writes retain X too.
    // Writes to two-state struct members instead clean X to 0.
    `checkh(STRUCT.data, 7'h30);
    `checkh(STRUCT.flags, 3'h1);
    `checkh(STRUCT_ARRAY[0].data, 7'h7a);
    `checkh(STRUCT_ARRAY[0].flags, 3'h7);
    `checkh(STRUCT_ARRAY[1].data, 7'h7a);
    `checkh(STRUCT_ARRAY[1].flags, 3'h6);
    `checkh(FOUR_STATE[0], 7'hxa);
    `checkh(FOUR_STATE[1], 7'h7x);

    `checkh(INDEX_1[0], 8'h10);
    `checkh(INDEX_1[1], 8'hf0);
    `checkh(INDEX_1[2], 8'h30);
    `checkh(INDEX_X[0], 8'h10);
    `checkh(INDEX_X[1], 8'h20);
    `checkh(INDEX_X[2], 8'h30);
    `checkh(INDEX_Z[0], 8'h10);
    `checkh(INDEX_Z[1], 8'h20);
    `checkh(INDEX_Z[2], 8'h30);
    `checkh(INDEX_OOB[0], 8'h10);
    `checkh(INDEX_OOB[1], 8'h20);
    `checkh(INDEX_OOB[2], 8'h30);
    `checkh(INDEX_HIGH[0], 8'h10);
    `checkh(INDEX_HIGH[1], 8'h20);
    `checkh(INDEX_HIGH[2], 8'h30);

    $display("RESULT array_a=%0x,%0x,%0x,%0x array_b=%0x,%0x,%0x,%0x", ARRAY_A[0], ARRAY_A[1],
             ARRAY_A[2], ARRAY_A[3], ARRAY_B[0], ARRAY_B[1], ARRAY_B[2], ARRAY_B[3]);
    $display("RESULT default=%0x,%0x,%0x,%0x nested=%0x,%0x,%0x", DEFAULT_SELECT[0],
             DEFAULT_SELECT[1], DEFAULT_SELECT[2], DEFAULT_SELECT[3], NESTED[0], NESTED[1],
             NESTED[2]);
    $display("RESULT grid=%0x,%0x,%0x,%0x,%0x,%0x struct=%0x,%0x four_state=%0x,%0x", GRID[0][2],
             GRID[0][3], GRID[0][4], GRID[1][2], GRID[1][3], GRID[1][4], STRUCT.data, STRUCT.flags,
             FOUR_STATE[0], FOUR_STATE[1]);
    $display("RESULT struct_array=%0x,%0x,%0x,%0x", STRUCT_ARRAY[0].data, STRUCT_ARRAY[0].flags,
             STRUCT_ARRAY[1].data, STRUCT_ARRAY[1].flags);
    $display("RESULT indices=%0x,%0x,%0x x=%0x,%0x,%0x z=%0x,%0x,%0x", INDEX_1[0], INDEX_1[1],
             INDEX_1[2], INDEX_X[0], INDEX_X[1], INDEX_X[2], INDEX_Z[0], INDEX_Z[1], INDEX_Z[2]);
    $display("RESULT invalid=%0x,%0x,%0x high=%0x,%0x,%0x", INDEX_OOB[0], INDEX_OOB[1],
             INDEX_OOB[2], INDEX_HIGH[0], INDEX_HIGH[1], INDEX_HIGH[2]);
    $write("*-* All Finished *-*\n");
    $finish;
  end

  function integer f_package();
    return PARAM;
  endfunction

  // Array read out of bounds gives the default value of the element type
  function automatic integer f_out_of_bounds(input [31:0] i);
    int a[3] = '{default: 7};
    return a[i];
  endfunction

  // Likewise of a typedef'd array, indexed from 5 down to 3
  typedef int desc_t[5:3];
  function automatic integer f_desc_out_of_bounds(input integer i);
    desc_t a;
    a[5] = 1;
    return a[i];
  endfunction

  // An out-of-bounds index wider than 32 bits, read and written; in a generate condition, where
  // the index keeps its full width
  if (f_wide_out_of_bounds(64'h1_0000_0000) != 21) $error;
  // verilator lint_off WIDTHTRUNC
  function automatic integer f_wide_out_of_bounds(input [63:0] i);
    int a[3] = '{default: 7};
    a[i] = 5;
    return a[i] + a[0] + a[1] + a[2];
  endfunction
  // verilator lint_on WIDTHTRUNC

  // Typedefs local to the function and to a nested block
  function automatic integer f_local_typedef(input integer n);
    typedef struct packed {
      integer a;
      logic [6:0] b;
    } local_t;
    local_t s;
    s.a = n;
    begin
      typedef integer inner_t;
      inner_t i;
      i = s.a + $bits(local_t);
      return i;
    end
  endfunction

  function integer f_add(input [31:0] a, input [31:0] b);
    f_add = a + b;
  endfunction

  // Speced ok: function called from function
  function integer f_add2(input [31:0] a, input [31:0] b, input [31:0] c);
    f_add2 = f_add(a, b) + c;
  endfunction

  // Speced ok: local variables
  function integer f_for(input [31:0] a);
    integer i;
    integer times;
    begin
      times = 1;
      for (i = 0; i < a; i = i + 1) times = times * 2;
      f_for = times;
    end
  endfunction

  function integer f_while(input [31:0] a);
    integer i;
    begin
      i = 0;
      begin : named
        f_while = 1;
      end : named
      while (i <= a) begin
        if (i[0]) f_while = f_while + 1;
        i = i + 1;
      end
    end
  endfunction

  // Speced ok: local variables
  function integer f_case(input [31:0] a);
    case (a)
      32'd1: f_case = 1;
      32'd0, 32'd4: f_case = 18;
      32'd1234: begin
        $display("never get here");
        $stop;
      end
      default: f_case = 99;
    endcase
  endfunction

  function automatic integer f_return(input [31:0] a);
    integer out = 2;
    while (1) begin
      out = out + 1;
      if (a > 1) break;
    end
    while (1) begin
      out = out + 1;
      if (a > 1) return 2 + out;
    end
    f_return = 0;
  endfunction

  function flist f_list_swap_2(input flist in_list);
    f_list_swap_2[0].data = in_list[1].data;
    f_list_swap_2[1].data = in_list[0].data;
  endfunction

  function bigstruct_t f_return_struct(input first, input second, input [31:0] data);
    bigstruct_t result;
    result.data = data;
    result.first = first;
    result.second = second;
    return result;
  endfunction

  function [15:0] f_concat_sel(input [15:0] in);
    reg [3:0] tmp1, tmp2, tmp3, tmp4;
    {tmp4, tmp3, tmp2, tmp1} = in;
    f_concat_sel = {tmp1, tmp2, tmp3, tmp4};
  endfunction

endmodule
