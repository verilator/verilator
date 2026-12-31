// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  int cyc = 0;

  typedef struct packed {
    logic [4:0] hi;
    logic [4:0] mid;
    logic [2:0] lo;
  } sdata_str_t;  // 13 bits -> SLICE_SDATA
  sdata_str_t v_sdata = '0;

  typedef struct packed {
    logic [3:0] top;
    logic [39:0] mid40;
    logic [3:0] lo;
  } qdata_str_t;  // 48 bits -> SLICE_QDATA with QDATA slice
  qdata_str_t v_qdata = '0;

  typedef struct packed {
    logic [4:0] top_hi;
    logic [63:0] whole_mid;
    logic [28:0] mid_un;
    logic [2:0] lo;
  } wdata_top_t;  // 101 bits -> SLICE_WDATA touching top word
  wdata_top_t v_wtop = '0;

  typedef struct packed {
    logic [63:0] hi_whole;
    logic [4:0] s_hi;
    logic [133:0] pad_un;
    logic [71:0] w_unaligned;
    logic [39:0] q_unaligned;
    logic [4:0] s_lo;
    logic [63:0] lo_whole;
  } wdata_sparse_t;  // 384 bits -> SLICE_WDATA on interior words [2..9]
  wdata_sparse_t v_wsparse = '0;

  // >64 distinct activity flags via separate generated sub-clocks
  logic [69:0] subclk = '0;
  genvar g;
  generate
    for (g = 0; g < 70; ++g) begin : gen_act
      logic [7:0] cnt = '0;
      always @(posedge subclk[g]) cnt <= cnt + 8'd1;
    end
  endgenerate

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 0) begin
      v_sdata <= '{hi: 5'h1, mid: 5'h2, lo: 3'h3};
      v_qdata <= '{top: 4'h1, mid40: 40'h123456789a, lo: 4'h2};
      v_wtop <= '{top_hi: 5'h1, whole_mid: 64'hdeadbeef_cafebabe, mid_un: 29'h55, lo: 3'h1};
      v_wsparse <= '{
          hi_whole: 64'h1111222233334444,
          s_hi: 5'h3,
          pad_un: 134'h12345,
          w_unaligned: 72'hfedcba9876543210,
          q_unaligned: 40'habcdef0123,
          s_lo: 5'h7,
          lo_whole: 64'h5555666677778888
      };
      subclk[34:0] <= ~subclk[34:0];
    end else if (cyc == 1) begin
      v_sdata.hi <= 5'h1f;
      v_qdata.mid40 <= 40'h0fedcba987;
      // Change only the top word of v_wtop while lower words remain unchanged
      v_wtop.top_hi <= 5'h1a;
      // Change only s_lo in v_wsparse while w_unaligned remains unchanged
      v_wsparse.s_lo <= 5'h11;
      subclk[69:35] <= ~subclk[69:35];
    end else if (cyc == 2) begin
      v_sdata.lo <= 3'h5;
      v_qdata.top <= 4'ha;
      v_wtop.lo <= 3'h4;
      // Change only whole members outside [minWord..maxWord]
      v_wsparse.hi_whole <= v_wsparse.hi_whole + 64'd1;
      v_wsparse.lo_whole <= v_wsparse.lo_whole + 64'd1;
      subclk[0] <= ~subclk[0];
    end else if (cyc == 3) begin
      // Change w_unaligned and q_unaligned
      v_wsparse.w_unaligned <= 72'h010203040506070809;
      v_wsparse.q_unaligned <= 40'h1122334455;
      subclk[69:0] <= ~subclk[69:0];
    end else if (cyc == 5) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
