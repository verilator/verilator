// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2014 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  typedef enum logic [59:0] {
    E01 = 60'h1,
    ELARGE = 60'h1234_4567_abcd
  } my_t;

  typedef enum logic [159:0] {
    W01 = 160'h1,
    WLARGE = 160'h1234_4567_abcd_1234_4567_abcd,
    WTOP = {32'h8000_0000, 128'h4}
  } wide_t;

  typedef enum logic [64:0] {
    N01 = 65'h1,
    NTOP = {1'b1, 64'h5a5a_5a5a_5a5a_5a5a}
  } narrow_t;

  typedef enum logic [94:0] {
    X01 = 95'h1,
    XX = 95'bx,
    X03 = {1'b1, 94'h3}
  } x_t;

  int name_calls = 0;
  function wide_t next_wide();
    ++name_calls;
    return WTOP;
  endfunction

  integer cyc = 0;
  my_t e;
  wide_t w;
  narrow_t n;
  x_t x;
  int w_cast;

  string s;
  int i_cast;

  // Check runtime
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 0) begin
      // Setup
      e <= E01;
    end
    else if (cyc == 1) begin
      `checks(e.name, "E01");
      `checkh(e.next, ELARGE);
      `checkh(e.next(0), E01);
      `checkh(e.prev(0), E01);
      e <= ELARGE;
    end
    else if (cyc == 3) begin
      `checks(e.name, "ELARGE");
      `checkh(e.next, E01);
      `checkh(e.prev, E01);
      `checkh(e.next(0), ELARGE);
      `checkh(e.prev(0), ELARGE);
      s = $sformatf("%p", e);
      `checks(s, "ELARGE");
      s = $sformatf("%s", e);  // Non-standard but majority
      `checks(s, "ELARGE");
      e <= E01;
    end
    //
    else if (cyc == 10) begin
      i_cast <= $cast(e, 60'h1234);
    end
    else if (cyc == 11) begin
      `checkh(i_cast, 0);
      i_cast <= $cast(e, 60'h1);
    end
    else if (cyc == 12) begin
      `checkh(i_cast, 1);
      i_cast <= $cast(e, 60'h1234_4567_abcd);
    end
    else if (cyc == 13) begin
      `checkh(i_cast, 1);
    end
    //
    else if (cyc == 20) begin
      e <= my_t'('h11);  // Unknown
    end
    else if (cyc == 21) begin
      `checks(e.name, "");  // Unknown
      s = $sformatf("%p", e);
      `checks(s, "17");
    end
    //
    else if (cyc == 30) begin
      `checkd(w.num, 3);
      `checkh(w.first, W01);
      `checkh(w.last, WTOP);
      w <= W01;
    end
    else if (cyc == 31) begin
      `checks(w.name, "W01");
      `checkh(w.next, WLARGE);
      `checkh(w.next(2), WTOP);
      `checkh(w.next(3), W01);
      `checkh(w.prev, WTOP);
      `checkh(w.prev(2), WLARGE);
      w <= WLARGE;
    end
    else if (cyc == 32) begin
      `checks(w.name, "WLARGE");
      `checkh(w.next, WTOP);
      `checkh(w.prev, W01);
      w <= WTOP;
    end
    else if (cyc == 33) begin
      `checks(w.name, "WTOP");
      `checkh(w.next, W01);
      `checkh(w.prev, WLARGE);
      s = $sformatf("%p", w);
      `checks(s, "WTOP");
      w <= wide_t'(160'h2);  // Unknown
    end
    else if (cyc == 34) begin
      `checks(w.name, "");
      w_cast <= $cast(w, 160'h2);
    end
    else if (cyc == 35) begin
      `checkh(w_cast, 0);
      w_cast <= $cast(w, {32'h8000_0000, 128'h4});
    end
    else if (cyc == 36) begin
      `checkh(w_cast, 1);
      `checkh(w, WTOP);
      w_cast <= $cast(w, {32'h8000_0000, 128'h5});
    end
    else if (cyc == 37) begin
      `checkh(w_cast, 0);
    end
    //
    else if (cyc == 40) begin
      n <= N01;
    end
    else if (cyc == 41) begin
      `checks(n.name, "N01");
      `checkh(n.next, NTOP);
      `checkh(n.prev, NTOP);
      n <= NTOP;
    end
    else if (cyc == 42) begin
      `checks(n.name, "NTOP");
      `checkh(n.next, N01);
      `checkh(n.prev, N01);
      w_cast <= $cast(n, {1'b1, 64'h5a5a_5a5a_5a5a_5a5b});
    end
    else if (cyc == 43) begin
      `checkh(w_cast, 0);
      `checks(wide_t'(WLARGE).name, "WLARGE");
      `checks(next_wide().name, "WTOP");
      `checkd(name_calls, 1);
      `checkh(w.next(8), WLARGE);
      `checkh(w.prev(4), WLARGE);
    end
    else if (cyc == 44) begin
      x <= X03;
    end
    else if (cyc == 45) begin
      `checks(x.name, "X03");
      `checkh(x.next, X01);
      x <= X01;
    end
    else if (cyc == 46) begin
      `checks(x.name, "X01");
      `checkh(x.prev, X03);
      w_cast <= $cast(x, {1'b1, 94'h3});
    end
    else if (cyc == 47) begin
      `checkh(w_cast, 1);
      `checkh(x, X03);
    end
    else if (cyc == 99) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
