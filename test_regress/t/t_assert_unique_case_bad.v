// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2024 Yutetsu TAKATSUKASA
// SPDX-License-Identifier: CC0-1.0

module t (  /*AUTOARG*/
    // Outputs
    hit,
    // Inputs
    clk
);

  input clk;
  output logic hit;

  logic [31:0] addr;
  logic [11:0] match_item0, match_item1;
  int cyc;
  string s;

  initial addr = 32'h380;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    addr <= 32'h380 + cyc;
    match_item0 = 12'h380 + cyc[11:0];
    match_item1 = 12'h390 - cyc[11:0];
    $sformat(s, "%1d", cyc);
    if (cyc == 9) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  always_comb begin
    hit = 1;
    unique case (addr[11:0])
      match_item0: $display("[%0t] match_item0", $time);
      match_item1: $display("[%0t] match_item1", $time);
      default: hit = 0;
    endcase
  end

`ifdef NO_STOP_FAIL
  always_comb begin
    unique case (s)
      "": ;
      "0": ;
      "2": ;
      "4": ;
      "6": ;
    endcase
  end
  always_comb begin
    priority case (s)
      $sformatf("%1d", cyc - 1): ;
      "0": ;
      "6": ;
    endcase
  end

  typedef enum logic [1:0] {
    E0,
    E1,
    E2
  } enum3_t;

  // Value 3 is not an E0..E2 encoding, so unique without a default must report it unmatched
  always_comb begin
    enum3_t e;
    e = enum3_t'(cyc[1:0]);
    unique case (e)
      E0: ;
      E1: ;
      E2: ;
    endcase
  end
  // unique0 allows no match
  always_comb begin
    enum3_t e;
    e = enum3_t'(cyc[1:0]);
    unique0 case (e)
      E0: ;
      E1: ;
      E2: ;
    endcase
  end
  // A default handles value 3
  always_comb begin
    enum3_t e;
    e = enum3_t'(cyc[1:0]);
    unique case (e)
      E0: ;
      E1: ;
      E2: ;
      default: ;
    endcase
  end
  // Every encoding is a named enum value, so unique reports no error
  always_comb begin
    typedef enum logic [1:0] {
      F0,
      F1,
      F2,
      F3
    } enum4_t;
    enum4_t e;
    e = enum4_t'(cyc[1:0]);
    unique case (e)
      F0: ;
      F1: ;
      F2: ;
      F3: ;
    endcase
  end

  typedef enum logic [95:0] {
    W0 = 96'h0000_0000_0000_0000_0000_0000,
    W1 = 96'h4000_0000_0000_0000_0000_0000,
    W2 = 96'h8000_0000_0000_0000_0000_0000
  } enumw_t;

  // Wide enum, value 3 in the top bits is not a W0..W2 encoding, so unique without a default
  // must report it unmatched
  always_comb begin
    enumw_t e;
    e = enumw_t'({cyc[1:0], 94'b0});
    unique case (e)
      W0: ;
      W1: ;
      W2: ;
    endcase
  end
  // A default handles value 3
  always_comb begin
    enumw_t e;
    e = enumw_t'({cyc[1:0], 94'b0});
    unique case (e)
      W0: ;
      W1: ;
      W2: ;
      default: ;
    endcase
  end
`endif

endmodule
