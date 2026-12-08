// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2012 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (/*AUTOARG*/
  // Outputs
  out1, out2, out3, out4, out5, out6, out7, out8,
  // Inputs
  clk, d
  );

  input clk;
  input d;
  output reg out1;
  output reg out2;
  output reg out3;
  output reg out4;
  output reg out5;
  output reg out6;
  output reg out7;
  output reg out8;

  assign out1 = 1'b0;
  always_comb out1 = d;  // <--- Warning

  assign out2 = d;
  always_comb out2 = 1'b0;  // <--- Warning

  always_comb out3 = d;
  assign out3 = 1'b0;  // <--- Warning

  always_comb out4 = 1'b0;
  assign out4 = d;  // <--- Warning

  always_comb out5 = 1'b0;
  always_comb out5 = d;  // <--- Warning

  always_comb out6 = d;
  always_comb out6 = 1'b0;  // <--- Warning

  always_comb begin
    out7 = 1'b0;
    out7 = d;
  end

  always_comb begin
    out8 = d;
    out8 = 1'b0;
  end

  reg [1:0] arr_packed;
  reg arr_unpacked [0:1];
  reg [1:0] gen_arr_packed;
  reg gen_arr_unpacked [0:1];
  genvar g;

  always_comb begin
    arr_packed[0] = d;
    arr_packed[1] = d;
  end

  always_comb begin
    arr_unpacked[0] = d;
    arr_unpacked[1] = d;
  end

  generate
    for (g=0; g<2; ++g) begin
      always_comb gen_arr_packed[g] = d;
      always_comb gen_arr_unpacked[g] = d;
    end
  endgenerate

  typedef struct {
    logic val1;
    logic val2;
  } str_t;

  typedef union {
    logic val1;
    logic val2;
  } union_t;

  typedef struct {
    str_t sub1;
    str_t sub2;
    logic [3:0] vec;
    logic arr[3];
    str_t subarr[2];
    union_t un;
  } nest_t;

  // Different members of an unpacked struct written by each, which is fine
  str_t str_ok;
  always_comb str_ok.val1 = d;
  always_comb str_ok.val2 = 1'b0;

  nest_t nest_ok;
  always_comb nest_ok.sub1.val1 = d;
  always_comb nest_ok.sub1.val2 = d;
  always_comb nest_ok.sub2 = '{d, d};
  always_comb nest_ok.vec[1:0] = {d, d};
  always_comb nest_ok.vec[3:2] = {d, d};
  always_comb nest_ok.arr[0] = d;
  always_comb nest_ok.arr[1:2] = '{d, d};
  always_comb nest_ok.subarr[0].val2 = d;
  always_comb nest_ok.subarr[1].val2 = d;
  always_comb nest_ok.un.val1 = d;

  // Elements of an array member are not tracked, as with unpacked array variables
  nest_t nest_elem_ok;
  always_comb nest_elem_ok.arr[0] = d;
  always_comb nest_elem_ok.arr[0] = 1'b0;

  // Different bits of a member written by each
  nest_t nest_bits_ok;
  always_comb nest_bits_ok.vec[0] = d;
  always_comb nest_bits_ok.vec[1] = d;

  // A write to an element or to some bits is not itself checked
  nest_t nest_elem_last_ok;
  always_comb nest_elem_last_ok = nest_ok;
  always_comb nest_elem_last_ok.arr[0] = d;

  // A function writing one member, and a process another
  str_t call_ok;
  function void func_member();
    call_ok.val1 = d;
  endfunction
  always_comb func_member();
  always_comb call_ok.val2 = d;

  // A struct written through a function output, under a member select of the result
  function automatic nest_t func_out(output str_t o);
    o = '{d, d};
    func_out.vec = 4'd0;
  endfunction
  str_t out_ok;
  logic sel_ok;
  always_comb sel_ok = func_out(out_ok).un.val1;

  // Same or overlapping members of an unpacked struct written by each
  str_t str_same;
  always_comb str_same.val1 = d;
  always_comb str_same.val1 = 1'b0;  // <--- Warning

  str_t str_whole;
  always_comb str_whole = '{d, d};
  always_comb str_whole.val2 = 1'b0;  // <--- Warning

  str_t str_member;
  always_comb str_member.val2 = 1'b0;
  always_comb str_member = '{d, d};  // <--- Warning

  nest_t nest_sub;
  always_comb nest_sub.sub2.val1 = d;
  always_comb nest_sub.sub2 = '{d, d};  // <--- Warning

  // A whole write conflicting with several members warns once
  nest_t nest_whole;
  always_comb begin
    nest_whole.sub1 = '{d, d};
    nest_whole.sub2 = '{d, d};
  end
  always_comb nest_whole = nest_ok;  // <--- Warning

  // A whole write after a write to some bits or an element of a member
  nest_t nest_bit_member;
  always_comb nest_bit_member.vec[0] = d;
  always_comb nest_bit_member.vec = {4{d}};  // <--- Warning

  nest_t nest_bit_whole;
  always_comb nest_bit_whole.vec[0] = d;
  always_comb nest_bit_whole = nest_ok;  // <--- Warning

  nest_t nest_elem_whole;
  always_comb nest_elem_whole.arr[0] = d;
  always_comb nest_elem_whole = nest_ok;  // <--- Warning

  // A write through a call is a write to every member
  str_t call_first;
  always_comb func_first();
  always_comb call_first.val1 = d;  // <--- Warning

  str_t call_later;
  always_comb call_later.val1 = d;
  always_comb func_later();
  always_comb call_later.val2 = d;  // <--- Warning

  function void func_first();
    call_first = '{d, d};
  endfunction
  function void func_later();
    call_later = '{d, d};
  endfunction

  nest_t nest_union;
  always_comb nest_union.un.val1 = d;
  always_comb nest_union.un.val2 = d;  // <--- Warning

endmodule
