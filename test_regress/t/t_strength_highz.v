// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkb(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='b%b exp='b%b\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module open_drain (
    inout wire io,
    input wire d,
    output wire q
);
  assign (strong0, highz1) io = d;
  // Reads the net as resolved outside of this module
  assign (highz0, strong1) q = io;
endmodule

// Ports without a net type are also nets
module open_drain_no_kind (
    inout io,
    input d,
    output q
);
  assign (strong0, highz1) io = d;
  buf (highz0, strong1) (q, d);
endmodule

interface bus_if;
  wire open;
  tri1 up;
endinterface

module t;

  logic [63:0] crc = 64'h5aef0c8d_d70a4497;
  bit check;
  wire a = crc[0];
  wire b = crc[9];
  wire en = crc[18];
  wire [6:0] vec = crc[33:27];

  initial begin
    repeat (100) begin
      #2;
      check = 1;
      #2;
      check = 0;
      crc = {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end

  // Constants
  wire (weak0, highz1) const_a = 1;
  wire (strong1, highz0) const_b = 0;
  wire (highz0, pull1) const_c = 0;
  wire (highz1, supply0) const_d = 1;
  always @(posedge check) begin
    `checkb(const_a === 1'bz, 1'b1);
    `checkb(const_b === 1'bz, 1'b1);
    `checkb(const_c === 1'bz, 1'b1);
    `checkb(const_d === 1'bz, 1'b1);
  end

  // Net declarations, each order of the strengths
  wire (highz0, strong1) decl_h0s1 = a;
  wire (strong1, highz0) decl_s1h0 = a;
  wire (highz1, strong0) decl_h1s0 = a;
  wire (strong0, highz1) decl_s0h1 = a;
  always @(posedge check) begin
    `checkb(decl_h0s1 === 1'bz, !a);
    if (a) `checkb(decl_h0s1, 1'b1);
    `checkb(decl_s1h0 === 1'bz, !a);
    if (a) `checkb(decl_s1h0, 1'b1);
    `checkb(decl_h1s0 === 1'bz, a);
    if (!a) `checkb(decl_h1s0, 1'b0);
    `checkb(decl_s0h1 === 1'bz, a);
    if (!a) `checkb(decl_s0h1, 1'b0);
  end

  // The undriven value comes from the net
  tri1 (highz1, strong0) [6:0] vec_h1 = vec;
  tri0 (highz0, strong1) [6:0] vec_h0 = vec;
  always @(posedge check) begin
    `checkb(vec_h1, vec);
    `checkb(vec_h0, vec);
  end

  // Several drivers of one net
  tri1 bus_and;
  assign (highz1, strong0) bus_and = a;
  assign (highz1, strong0) bus_and = b;
  always @(posedge check) `checkb(bus_and, a & b);

  tri0 bus_or;
  assign (highz0, strong1) bus_or = a;
  assign (highz0, strong1) bus_or = b;
  always @(posedge check) `checkb(bus_or, a | b);

  tri1 bus_mix;
  assign (highz0, strong1) bus_mix = a & b;
  assign (highz1, strong0) bus_mix = a | b;
  always @(posedge check) `checkb(bus_mix, a | b);

  // Drivers in several instances
  tri1 bus_inst;
  tri0 bus_inst_qa;
  tri0 bus_inst_qb;
  open_drain od_a (
      .io(bus_inst),
      .d(a),
      .q(bus_inst_qa)
  );
  open_drain od_b (
      .io(bus_inst),
      .d(b),
      .q(bus_inst_qb)
  );
  always @(posedge check) begin
    `checkb(bus_inst, a & b);
    `checkb(bus_inst_qa, a & b);
    `checkb(bus_inst_qb, a & b);
  end

  tri1 bus_no_kind;
  tri0 bus_no_kind_q;
  open_drain_no_kind odn_a (
      .io(bus_no_kind),
      .d(a),
      .q(bus_no_kind_q)
  );
  open_drain_no_kind odn_b (
      .io(bus_no_kind),
      .d(b),
      .q(bus_no_kind_q)
  );
  always @(posedge check) begin
    `checkb(bus_no_kind, a & b);
    `checkb(bus_no_kind_q, a | b);
  end

  // The highz value never overrides a weaker driver
  wire over_h1;
  assign (weak0, weak1) over_h1 = b;
  assign (highz1, pull0) over_h1 = a;
  always @(posedge check) `checkb(over_h1, a & b);

  wire over_h0;
  assign (strong0, strong1) over_h0 = b;
  assign (highz0, supply1) over_h0 = a;
  always @(posedge check) `checkb(over_h0, a | b);

  wire over_const;
  assign (weak0, weak1) over_const = b;
  assign (highz1, strong0) over_const = 1;
  always @(posedge check) `checkb(over_const, b);

  // The other value is overridden by a stronger driver
  wire under;
  assign (strong0, strong1) under = b;
  assign (highz0, weak1) under = a;
  assign (highz1, weak0) under = a;
  always @(posedge check) `checkb(under, b);

  wire under_tri;
  assign (strong0, strong1) under_tri = en ? b : 1'bz;
  assign (highz0, weak1) under_tri = a;
  always @(posedge check) if (en | a) `checkb(under_tri, en ? b : 1'b1);

  // Gates
  tri0 gate_buf;
  buf (highz0, strong1) (gate_buf, a);
  tri1 gate_not;
  not (strong0, highz1) (gate_not, a);
  tri1 gate_nand;
  nand (strong0, highz1) (gate_nand, a, b);
  tri1 [6:0] gate_array;
  buf (highz1, strong0) gate_array_g[6:0] (gate_array, vec);
  always @(posedge check) begin
    `checkb(gate_buf, a);
    `checkb(gate_not, !a);
    `checkb(gate_nand, !(a & b));
    `checkb(gate_array, vec);
  end

  // Right-hand sides that may be z
  tri0 gate_bufif;
  bufif1 (highz0, strong1) (gate_bufif, a, en);
  tri1 gate_notif;
  notif0 (highz1, strong0) (gate_notif, a, en);
  tri1 cond_h1;
  assign (highz1, strong0) cond_h1 = en ? a : 1'bz;
  tri0 cond_h0;
  assign (highz0, strong1) cond_h0 = en ? a : 1'bz;
  always @(posedge check) begin
    `checkb(gate_bufif, en & a);
    `checkb(gate_notif, en | !a);
    `checkb(cond_h1, a | !en);
    `checkb(cond_h0, a & en);
  end

  // Right-hand side pulled when not driven, with the pulls after their use
  tri1 up;
  wire down;
  wire [2:0] bits;
  tri0 from_up;
  assign (highz0, strong1) from_up = up;
  tri1 from_down;
  assign (highz1, strong0) from_down = down;
  tri0 [2:0] from_bits_h0;
  assign (highz0, strong1) from_bits_h0 = bits;
  tri1 [2:0] from_bits_h1;
  assign (highz1, strong0) from_bits_h1 = bits;
  assign up = en ? a : 1'bz;
  assign down = en ? a : 1'bz;
  pulldown (down);
  assign bits = {b, en ? vec[1:0] : 2'bz};
  pullup (bits[1]);
  pulldown (bits[0]);
  always @(posedge check) begin
    `checkb(from_up, a | !en);
    `checkb(from_down, a & en);
    `checkb(from_bits_h0, {b, vec[1] | !en, vec[0] & en});
    `checkb(from_bits_h1, {b, vec[1] | !en, vec[0] & en});
  end

  // Likewise without strengths
  tri0 plain_from_up;
  assign plain_from_up = up;
  tri1 plain_from_down;
  assign plain_from_down = down;
  tri0 [2:0] plain_from_bits;
  assign plain_from_bits = bits;
  always @(posedge check) begin
    `checkb(plain_from_up, a | !en);
    `checkb(plain_from_down, a & en);
    `checkb(plain_from_bits, {b, vec[1] | !en, vec[0] & en});
  end

  // Nets of an interface, read into other tristate nets
  bus_if bus ();
  assign bus.open = en ? a : 1'bz;
  assign bus.up = en ? a : 1'bz;
  tri0 if_open_h0;
  assign (highz0, strong1) if_open_h0 = bus.open;
  tri1 if_open_h1;
  assign (highz1, strong0) if_open_h1 = bus.open;
  tri0 if_up;
  assign (highz0, strong1) if_up = bus.up;
  always @(posedge check) begin
    `checkb(if_open_h0, a & en);
    `checkb(if_open_h1, a | !en);
    `checkb(if_up, a | !en);
  end

  // Wide
  wire [69:0] wide_in = {crc[5:0], crc};
  tri1 [69:0] wide_h1;
  assign (highz1, strong0) wide_h1 = wide_in;
  tri0 [69:0] wide_h0;
  assign (highz0, strong1) wide_h0 = wide_in;
  always @(posedge check) begin
    `checkb(wide_h1, wide_in);
    `checkb(wide_h0, wide_in);
  end

  // Selected and concatenated left-hand sides
  tri1 [6:0] sel;
  assign (highz1, strong0) sel[2:0] = vec[2:0];
  assign (strong0, highz1) sel[6:3] = vec[6:3];
  tri1 concat_hi;
  tri1 [5:0] concat_lo;
  assign (highz1, strong0) {concat_hi, concat_lo} = vec;
  always @(posedge check) begin
    `checkb(sel, vec);
    `checkb({concat_hi, concat_lo}, vec);
  end

  // Delayed
  wire (highz0, strong1) #1 delayed_net = a;
  tri1 delayed;
  assign (highz1, strong0) #1 delayed = a;
  always @(posedge check) begin
    `checkb(delayed_net === 1'bz, !a);
    `checkb(delayed, a);
  end
endmodule
