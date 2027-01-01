// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2011 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

interface intf;
  typedef logic [7:0] octet;
  typedef octet [1:0] word;
  octet [1:0] octets;
  word [1:0] words;
endinterface

module t;

  typedef logic [3:0] mc_t;
  typedef mc_t tocast_t;
  typedef logic [2:0] [7:0] two_dee_t;

  typedef struct packed {
    logic [15:0] data;
  } packed_t;
  typedef struct packed {
    logic [31:0] data;
  } packed2_t;

  typedef enum [15:0] {
    ONE = 1
  } enum_t;

  typedef enum_t [3:0] enums_t;

  typedef enum {
    A,
    B,
    C
  } abc_t;
  typedef int int_t;
  typedef logic idx_t;
  typedef logic [7:0] u8_t;
  typedef logic [15:0] u16_t;
  typedef logic signed [7:0] s8_t;
  typedef logic [1:0][7:0] arr2x8_t;

  packed_t pdata;
  packed_t pdata_reg;
  packed2_t pdata2_reg;
  assign pdata.data = 16'h1234;
  logic [7:0] logic8bit;
  assign logic8bit = $bits(logic8bit)'(pdata >> 8);

  mc_t o;
  enum_t e;
  enums_t es;

  intf the_intf();

  logic [15:0] allones = 16'hffff;
  parameter FOUR = 4;

  localparam two_dee_t two_dee = two_dee_t'(32'habcdef);

  // bug925
  localparam [6:0] RESULT = 7'((6*9+92)%96);

  logic signed [14:0] samp0 = 15'h0000;
  logic signed [14:0] samp1 = 15'h0000;
  logic signed [14:0] samp2 = 15'h6000;
  logic signed [11:0] coeff0 = 12'h009;
  logic signed [11:0] coeff1 = 12'h280;
  logic signed [11:0] coeff2 = 12'h4C5;
  logic signed [26:0] mida =   ((27'(coeff2 * samp2) >>> 11));
  // verilator lint_off WIDTH
  logic signed [26:0] midb = 15'((27'(coeff2 * samp2) >>> 11));
  // verilator lint_on WIDTH
  logic signed [14:0] outa = 15'((27'(coeff0 * samp0) >>> 11) + // 27' size casting in order for intermediate result to not be truncated to the width of LHS vector
                       (27'(coeff1 * samp1) >>> 11) +
                       (27'(coeff2 * samp2) >>> 11)); // 15' size casting to avoid synthesis/simulator warnings

  logic one = 1'b1;
  logic [32:0] b33 = {32'(0), one};
  logic [31:0] b32 = {31'(0), one};

  logic [31:0] thirty_two_bits;
  two_dee_t two_dee_sig;

  int i;
  real r;
  initial begin
    if (logic8bit != 8'h12) $stop;
    if (4'shf > 4'sh0) $stop;
    if (signed'(4'hf) > 4'sh0) $stop;
    if (4'hf < 4'h0) $stop;
    if (unsigned'(4'shf) < 4'h0) $stop;
    if (const'(4'shf) !== 4'shf) $stop;
    if (4'(allones) !== 4'hf) $stop;
    if (6'(allones) !== 6'h3f) $stop;
    if ((4)'(allones) !== 4'hf) $stop;
    if ((4+2)'(allones) !== 6'h3f) $stop;
    if ((4-2)'(allones) !== 2'h3) $stop;
    if ((FOUR+2)'(allones) !== 6'h3f) $stop;
    if (50 !== RESULT) $stop;

    e = ONE;
    if (e != 1) $stop;
    if (e != ONE) $stop;
    e = enum_t'(ONE);
    if (e != ONE) $stop;
    e = enum_t'(16'h1);
    if (e != ONE) $stop;
    pdata_reg.data = 1;
    e = enum_t'(pdata_reg);
    if (e != ONE) $stop;

    es = {ONE, ONE, ONE, ONE};
    for (i = 0; i < 4; i++) if (es[i] != ONE) $stop;
    es = enums_t'(64'h0001_0001_0001_0001);
    for (i = 0; i < 4; i++) if (es[i] != ONE) $stop;

    o = tocast_t'(4'b1);
    if (o != 4'b1) $stop;

    the_intf.octets = 16'd1;
    pdata_reg = packed_t'(the_intf.octets);
    if (pdata_reg.data != 16'd1) $stop;

    the_intf.words = 32'd1;
    pdata2_reg = packed2_t'(the_intf.words);
    if (pdata2_reg.data != 32'd1) $stop;

    if (15'h6cec != outa) $stop;
    if (27'h7ffecec != mida) $stop;
    if (27'h7ffecec != midb) $stop;

    if (b33 != 33'b1) $stop;
    if (b32 != 32'b1) $stop;

    if (two_dee[0] != 8'hef) $stop;
    if (two_dee[1] != 8'hcd) $stop;
    if (two_dee[2] != 8'hab) $stop;

    thirty_two_bits = 32'h123456;
    two_dee_sig = two_dee_t'(thirty_two_bits);

    if (two_dee_sig[0] != 8'h56) $stop;
    if (two_dee_sig[1] != 8'h34) $stop;
    if (two_dee_sig[2] != 8'h12) $stop;

    // Method call and member select on a cast
    i = 1;
    if (abc_t'(i).name() != "B") $stop;
    if (abc_t'(i).next().name() != "C") $stop;
    if (packed_t'(16'h1234).data != 16'h1234) $stop;
    // Cast in a function-call argument and in an index within a dotted expression
    if (abc_t'(i).next(int_t'(2)) != A) $stop;
    the_intf.octets = 16'habcd;
    if (the_intf.octets[idx_t'(1)] != 8'hab) $stop;

    // Integral cast as operand of a real operator (issue #9205)
    r = int'(allones[7:0]) * 0.5;
    if (r != 127.5) $stop;
    r = 2.0 / int'(i + 1);
    if (r != 1.0) $stop;

    // Size and type casts of multi-dimensional packed arrays (IEEE 1800-2023 6.24.1, 7.4.1)
    begin
      automatic logic [23:0][127:0] arr2d;
      automatic logic [23:0][15:0] arr16;
      automatic logic [1:0][1:0][7:0] arr3d;
      automatic arr2x8_t arr_td;
      automatic logic [3:2][7:0] arr_nz;
      // verilator lint_off ASCRANGE
      automatic logic [0:2][7:0] arr_asc;
      // verilator lint_on ASCRANGE
      automatic bit [2:0][7:0] arr_bit;
      automatic logic [4:0][4:0] arr25;
      automatic s8_t [1:0] arr_u;
      automatic logic signed [1:0][7:0] arr_s;
      automatic int sh;

      for (int idx = 0; idx < 24; idx++) begin
        arr2d[idx] = {16{8'(idx + 1)}};
        arr16[idx] = {2{8'(idx + 1)}};
      end
      `checkh(8'(arr2d >> 128), 8'h02);
      `checkh(8'(arr2d >> 512), 8'h05);
      `checkh(16'(arr2d >> 1024), 16'h0909);
      `checkh(8'(arr16 >> 16), 8'h02);
      `checkh(256'(arr2d >> 128), {{16{8'h03}}, {16{8'h02}}});
      `checkh(8'(arr2d >> 8), 8'h01);
      `checkh(16'(arr2d >> 112), 16'h0101);
      `checkh(u8_t'(arr2d >> 128), 8'h02);
      `checkh(u16_t'(arr2d >> 1024), 16'h0909);

      arr3d = 32'h11223344;
      `checkh(8'(arr3d >> 16), 8'h22);
      arr_td = 16'habcd;
      `checkh(8'(arr_td >> 8), 8'hab);
      arr_nz = 16'h5a3c;
      `checkh(8'(arr_nz >> 8), 8'h5a);
      arr_asc = 24'h345678;
      `checkh(8'(arr_asc >> 16), 8'h34);
      arr_bit = 24'h123456;
      `checkh(8'(arr_bit >> 16), 8'h12);

      // Non-power-of-2 packed array with variable shift count
      arr25 = 25'h0004100;
      for (sh = 6; sh <= 8; sh++) begin
        `checkh(9'(arr25 >> sh), 9'(25'h0004100 >> sh));
      end

      // Unsigned packed array of signed elements vs signed packed array
      arr_u = 16'hff00;
      arr_s = 16'hff00;
      `checkh(8'(arr_u >>> 12), 8'h0f);
      `checkh(8'(arr_s >>> 12), 8'hff);
      `checkh(24'(16'(arr_u)), 24'h00ff00);
      `checkh(24'(16'(arr_s)), 24'hffff00);
      `checkh(24'(arr_u), 24'h00ff00);
      `checkh(24'(arr_s), 24'hffff00);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
