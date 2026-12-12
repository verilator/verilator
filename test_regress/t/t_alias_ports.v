// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);
  int cyc = 0;
  reg [63:0] crc = 64'h5aef0c8d_d70a4497;

  wire [31:0] a = crc[31:0];
  wire [31:0] b;
  sub s (.a(a), .b(b));

  // Non-inout child port alias (rewritten output pin disconnected in parent)
  wire [14:0] d_in = crc[14:0];
  wire [14:0] d_out;
  dir_bswap u_dir (.a(d_in), .b(d_out));

  // Bare multi-net alias chained onto a child port alias
  wire [6:0] ch_a = crc[22:16];
  wire [6:0] ch_b, ch_c, ch_d;
  pass_io u_pass (.p(ch_a), .q(ch_b));
  alias ch_b = ch_c = ch_d;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    `checkh(a, crc[31:0]);
    `checkh(b, crc[31:0]);
    `checkh(d_out, {crc[6:0], crc[14:7]});
    `checkh(ch_b, crc[22:16]);
    `checkh(ch_c, crc[22:16]);
    `checkh(ch_d, crc[22:16]);
    if (cyc == 16) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module sub (
    inout wire [31:0] a,
    inout wire [31:0] b
);
  alias a = b;
endmodule

module dir_bswap (
    input wire [14:0] a,
    output wire [14:0] b
);
  // verilator lint_off ASSIGNIN
  alias {a[6:0], a[14:7]} = b;
  // verilator lint_on ASSIGNIN
endmodule

module pass_io (
    inout wire [6:0] p,
    inout wire [6:0] q
);
  alias p = q;
endmodule
