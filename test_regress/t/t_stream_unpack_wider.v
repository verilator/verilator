// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkp(gotv,expv) do begin string gotv_s, expv_s; gotv_s = $sformatf("%p", gotv); expv_s = $sformatf("%p", expv); if ((gotv_s) != (expv_s)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv_s), (expv_s)); `stop; end end while(0);
// verilog_format: on

module sub #(
    parameter int W = 1
) (
    input logic [W-1:0] x,
    output logic [W-1:0] y
);
  assign y = x;
endmodule

class Holder;
  logic [32:0] v;
  function new(logic [32:0] x);
    v = x;
  endfunction
endclass

module t;
  initial begin
    automatic logic [7:0] src_1 = 8'b1010_0011;  // 8 bits wide source
    automatic logic [1:0] dst_1[3];  // 6 bits wide target
    automatic logic [1:0] exp_1[3];  // 6 bits wide target

    automatic logic [1:0] src_2[3] = '{2'b10, 2'b10, 2'b10};  // 6 bits wide source
    automatic logic [7:0] dst_2;  // 8 bits wide target
    automatic logic [7:0] exp_2;  // 8 bits wide target

    automatic logic [7:0] src_3 = 8'hA5;  // 8 bits wide source
    automatic logic [27:0] dst_3;  // 28 bits wide target
    automatic logic [27:0] exp_3;  // 28 bits wide target

    automatic logic [31:0] src_4[2] = '{32'h11223344, 32'h55667788};  // 64 bits wide source
    automatic logic [95:0] dst_4;  // 96 bits wide target
    automatic logic [95:0] exp_4;  // 96 bits wide target

    automatic logic [31:0] src_5[3] = '{32'h11223344, 32'h55667788, 32'h99aabbcc};  // 96 bits
    automatic logic [39:0] dst_5;  // 40 bits wide target

    automatic string expv;
    automatic string gotv;

    // Unpack as target, StreamR
    {>>{dst_1}} = src_1;
    exp_1 = '{2'b10, 2'b10, 2'b00};
    `checkp(dst_1, exp_1);

    // Unpack as target, StreamL
    {<<{dst_1}} = src_1;
    exp_1 = '{2'b00, 2'b01, 2'b01};  // One other sim agrees, three others: {2'b11, 2'b00, 2'b01}
    `checkp(dst_1, exp_1);

    // Unpack as source, StreamR
    dst_2 = {>>{src_2}};
    exp_2 = 8'b10101000;
    `checkp(dst_2, exp_2);

    // Unpack as source, StreamL
    dst_2 = {<<{src_2}};
    exp_2 = 8'b01010100;
    `checkp(dst_2, exp_2);

    // Unpack as source, StreamL
    // verilator lint_off WIDTHEXPAND
    dst_3 = {<<{src_3}};
    // verilator lint_on WIDTHEXPAND
    exp_3 = 28'hA500000;
    `checkp(dst_3, exp_3);

    // Unpack as source, StreamR
    // verilator lint_off WIDTHEXPAND
    dst_3 = {>>{src_3}};
    // verilator lint_on WIDTHEXPAND
    exp_3 = 28'hA500000;
    `checkp(dst_3, exp_3);

    // Unpack as source, StreamR, wider target (#8907)
    dst_4 = {>>{src_4}};
    exp_4 = 96'h112233445566778800000000;
    `checkh(dst_4, exp_4);

`ifdef VERILATOR  // Hard width error on most simulators
    // Unpack as source, StreamR, narrower target
    // verilator lint_off WIDTHTRUNC
    dst_5 = {>>{src_5}};
    // verilator lint_on WIDTHTRUNC
    `checkh(dst_5, 40'h8899aabbcc);
`endif
  end

  // Stream as source of a wider argument, port connection or constant is left-justified
  // (#9727)
  // verilator lint_off WIDTHEXPAND
  localparam logic [32:0] LP_33 = {>>{7'h35}};
  // verilator lint_on WIDTHEXPAND

  function automatic logic [6:0] rev_7(input logic [6:0] x);
    for (int i = 0; i < 7; ++i) rev_7[i] = x[6-i];
  endfunction

  function automatic logic [32:0] rev_33(input logic [32:0] x);
    for (int i = 0; i < 33; ++i) rev_33[i] = x[32-i];
  endfunction

  function automatic logic [32:0] id_33(input logic [32:0] x);
    return x;
  endfunction

  function automatic logic [94:0] id_95(input logic [94:0] x);
    return x;
  endfunction

  // verilator lint_off WIDTHEXPAND
  function automatic logic [32:0] default_33(input logic [32:0] x = {>>{7'h35}});
    return x;
  endfunction
  // verilator lint_on WIDTHEXPAND

  task automatic copy_33(input logic [32:0] x, output logic [32:0] o);
    o = x;
  endtask

  task automatic fill_33(output logic [32:0] x);
    x = 33'h1_2345_6789;
  endtask

  logic [6:0] src_7 = 7'h35;
  logic [32:0] src_33 = 33'h1_89ab_cdef;
  logic [32:0] port_r, port_l;
  logic [94:0] wide_port_r, wide_port_l;

  // verilator lint_off WIDTHEXPAND
  sub #(.W(33)) u_port_r (
      .x({>>{src_7}}),
      .y(port_r)
  );
  sub #(.W(33)) u_port_l (
      .x({<<{src_7}}),
      .y(port_l)
  );
  sub #(.W(95)) u_wide_port_r (
      .x({>>{src_33}}),
      .y(wide_port_r)
  );
  sub #(.W(95)) u_wide_port_l (
      .x({<<{src_33}}),
      .y(wide_port_l)
  );
  // verilator lint_on WIDTHEXPAND

  initial begin
    automatic logic [32:0] exp_l, arg_r, arg_l, task_r, task_l;
    automatic logic [94:0] wide_arg_r, wide_arg_l, wide_exp_l;
    automatic logic [32:0] pattern_33[2];
    automatic Holder holder_r, holder_l;
    `checkh(LP_33, 33'h0d4000000);
    `checkh(default_33(), 33'h0d4000000);
    for (int i = 0; i < 4; ++i) begin
      // verilator lint_off WIDTHEXPAND
      arg_r = id_33({>>{src_7}});
      arg_l = id_33({<<{src_7}});
      wide_arg_r = id_95({>>{src_33}});
      wide_arg_l = id_95({<<{src_33}});
      copy_33({>>{src_7}}, task_r);
      copy_33({<<{src_7}}, task_l);
      holder_r = new({>>{src_7}});
      holder_l = new({<<{src_7}});
      pattern_33 = '{{>>{src_7}}, {<<{src_7}}};
      // verilator lint_on WIDTHEXPAND
      #1;
      exp_l = 33'(rev_7(src_7)) << 26;
      wide_exp_l = 95'(rev_33(src_33)) << 62;
      `checkh(arg_r, 33'(src_7) << 26);
      `checkh(arg_l, exp_l);
      `checkh(task_r, 33'(src_7) << 26);
      `checkh(task_l, exp_l);
      `checkh(holder_r.v, 33'(src_7) << 26);
      `checkh(holder_l.v, exp_l);
      `checkh(pattern_33[0], 33'(src_7) << 26);
      `checkh(pattern_33[1], exp_l);
      `checkh(port_r, 33'(src_7) << 26);
      `checkh(port_l, exp_l);
      `checkh(wide_arg_r, 95'(src_33) << 62);
      `checkh(wide_arg_l, wide_exp_l);
      `checkh(wide_port_r, 95'(src_33) << 62);
      `checkh(wide_port_l, wide_exp_l);
      src_7 = src_7 * 7'd5 + 7'd3;
      src_33 = src_33 * 33'd5 + 33'd3;
    end
    // Stream as output argument elaborates
    // verilator lint_off WIDTHEXPAND
    fill_33({>>{src_7}});
    // verilator lint_on WIDTHEXPAND

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
