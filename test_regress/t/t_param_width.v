// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2016 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Cls #(
    parameter P = 1
);
  localparam int NBITS = $bits(P);
endclass

class ClsSigned #(
    parameter signed P = 32'd1
);
endclass

class ClsByte #(
    parameter byte P = 0
);
endclass

// See issue #1991

module t (
    input clk
);

  socket #(3'b000) s0 ();
  socket #(3'b010) s1 ();
  socket #(2'b10) s2 ();
  socket #(2'b11) s3 ();

  always_ff @(posedge clk) begin
    if (s0.ADDR != 0) $stop;
    if (s1.ADDR != 2) $stop;
    if (s2.ADDR != 2) $stop;
    if (s3.ADDR != 3) $stop;
    if ($bits(s0.ADDR) != 3) $stop;
    if ($bits(s1.ADDR) != 3) $stop;
    if ($bits(s2.ADDR) != 2) $stop;
    if ($bits(s3.ADDR) != 2) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end

  // An untyped parameter takes the width of its override, even when the values compare equal
  sub #(.P(1'b1)) u_lone ();
  sub #(.P(1), .Q(5)) u_int_first ();
  sub #(.P(1'b1), .Q(5)) u_bit_second ();
  sub #(.P(1'b1), .Q(6)) u_bit_first ();
  sub #(.P(1), .Q(6)) u_int_second ();
  initial begin
    `checkd($bits(u_lone.P), 1);
    `checkd($bits(u_int_first.P), 32);
    `checkd($bits(u_bit_second.P), 1);
    `checkd($bits(u_bit_first.P), 1);
    `checkd($bits(u_int_second.P), 32);
    `checkd(Cls#(1'b1)::NBITS, 1);
    `checkd(Cls#(1)::NBITS, 32);
  end

  // An untyped parameter takes the signedness of its override, seen in sign extension
  sub #(.S(32'hffff_ffff)) u_unsigned_default ();
  sub #(.S(-2)) u_signed ();
  sub #(.S(32'hffff_fffe)) u_unsigned ();
  sub #(.S($signed(8'hf5))) u_signed8 ();
  sub #(.S(8'hf5)) u_unsigned8 ();
  initial begin
    `checkh(33'(u_unsigned_default.S), 33'h0_ffff_ffff);
    `checkh(33'(u_signed.S), 33'h1_ffff_fffe);
    `checkh(33'(u_unsigned.S), 33'h0_ffff_fffe);
    `checkh(33'(u_signed8.S), 33'h1_ffff_fff5);
    `checkh(33'(u_unsigned8.S), 33'h0_0000_00f5);
  end

  // A 'signed' parameter takes only its width from its value, so overrides equal to the default
  // give the same type, and the assignments are legal (IEEE 1800-2023 8.25)
  initial begin
    ClsSigned #(32'd1) cs_unsigned;
    ClsSigned #(1) cs_signed;
    ClsSigned cs_default;
    cs_default = new;
    cs_unsigned = cs_default;
    cs_signed = cs_default;
  end

  // A typed parameter takes the declared type, so overrides differing only in signedness give
  // the same type, and the assignments are legal (IEEE 1800-2023 8.25)
  initial begin
    ClsByte #(8'sd5) cb_signed;
    ClsByte #(8'd5) cb_unsigned;
    ClsByte #($signed(8'd5)) cb_cast;
    cb_signed = new;
    cb_unsigned = cb_signed;
    cb_cast = cb_signed;
  end

endmodule

module socket #(
    ADDR
) ();
  initial $display("bits %0d, addr %b", $bits(ADDR), ADDR);
endmodule

module sub #(
    parameter P = 1,
    parameter Q = 8,
    parameter S = 32'shffff_ffff
) ();
endmodule
