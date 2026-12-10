// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;

  logic clk = 0;
  always #5 clk = ~clk;
  int cyc = 0;
  logic [31:0] rng = 32'h1234_5678;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    rng <= {rng[30:0], rng[31] ^ rng[21] ^ rng[1] ^ rng[0]};
    if (cyc == 100) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // Function result built from an all-ones constant has clean upper bits
  function automatic logic [64:0] funcCat();
    return 65'({64'hffff_ffff_ffff_ffff, 32'h8000_0000 / 32'(rng[7:0] | 8'h1)});
  endfunction

  logic [126:0] wide;
  logic [31:0] prevRng;

  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(wide, 127'({33'h1_ffff_ffff, 32'h8000_0000 / 32'(prevRng[7:0] | 8'h1)}));
    end
    wide <= 127'(funcCat());
    prevRng <= rng;
  end

endmodule
