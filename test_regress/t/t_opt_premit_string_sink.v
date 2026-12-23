// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (/*AUTOARG*/
  // Inputs
  clk
);
  input clk;

  typedef enum logic [1:0] {
    ST_IDLE = 2'd0,
    ST_RUN = 2'd1,
    ST_ERR = 2'd2
  } state_e;

  typedef string str_t;

  int cyc = 0;
  int then_hits = 0;
  int else_hits = 0;
  int limit = 3;
  int top_limit = 2;
  int jump_hits = 0;
  int cond_hits = 0;
  int with_hits = 0;
  int top_with_hits = 0;
  int nest_hits = 0;
  str_t pfx = "P";
  state_e st = ST_IDLE;
  state_e st2 = ST_RUN;

  function automatic bit match_with(int x);
    if (x == 1) begin
      return ($sformatf("%s!", st.name()) == "ST_RUN!");
    end
    return 0;
  endfunction

  always @(posedge clk) begin
    cyc <= cyc + 1;
    st <= state_e'(cyc[1:0] % 3);
    st2 <= state_e'((cyc[1:0] + 2'd1) % 3);
    pfx <= cyc[0] ? "Q" : "P";
    limit <= (cyc == 0) ? 3 : limit;
    top_limit <= (cyc == 0) ? 2 : top_limit;

    // Direct if/else branches formatting strings (including a typedef string).
    if (cyc == 3) begin
      $display("then: %s %s", st.name(), st2.name());
      then_hits <= then_hits + 1;
    end else begin
      $display("else: %s %s", str_t'(st.name()), pfx);
      else_hits <= else_hits + 1;
    end

    // Loop nested inside a conditional branch.
    if (cyc == 5) begin
      for (int i = 0; i < limit; ++i) begin
        if (i == 1) begin
          $display("loop: %s", st.name());
        end
      end
    end

    // Top-level loop with an inner conditional.
    for (int j = 0; j < top_limit; ++j) begin
      if (cyc == 1 && j == 1) begin
        $display("top_loop: %s", st.name());
      end
    end

    // Named block with early exit formatting two string arguments.
    begin : blk_jump
      if (cyc != 2) disable blk_jump;
      $display("jump: %s %s", st.name(), st2.name());
      jump_hits <= jump_hits + 1;
    end

    // Conditional nested inside a conditional, each formatting a string.
    if (cyc == 4) begin
      $display("outer: %s", st.name());
      if (st2 == ST_RUN) begin
        $display("inner: %s", st2.name());
        nest_hits <= nest_hits + 1;
      end
    end

    // Condition itself formats a string argument.
    if (($sformatf("%s!", st.name()) == "ST_RUN!") && (cyc == 2)) begin
      $display("cond_ok");
      cond_hits <= cond_hits + 1;
    end

    // Top-level queue with-clause containing a conditional formatting helper.
    begin
      int tq[$];
      int tfound[$];
      tq = '{0, 1, 2};
      tfound = tq.find(x) with (match_with(x));
      top_with_hits <= top_with_hits + tfound.size();
    end

    // Queue with-clause nested inside a conditional branch.
    if (cyc == 2) begin
      int q[$];
      int found[$];
      q = '{0, 1, 2};
      found = q.find(x) with (match_with(x));
      with_hits <= found.size();
    end

    if (cyc == 6) begin
      `checkd(then_hits, 1)
      `checkd(else_hits, 5)
      `checkd(jump_hits, 1)
      `checkd(cond_hits, 1)
      `checkd(with_hits, 1)
      `checkd(top_with_hits, 1)
      `checkd(nest_hits, 1)
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
