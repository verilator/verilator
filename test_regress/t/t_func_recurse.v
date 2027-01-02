// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2003 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  function automatic int recurse_self;
    input int i;
    if (i == 0) recurse_self = 0;
    else recurse_self = i + recurse_self(i - 1) * 2;
  endfunction

  initial begin
    `checkd(recurse_self(0), 0);

    `checkd(recurse_self(3), (3 + 2 * (2 + 2 * (1))));
  end

  // Recursive call from clocked logic, scheduled by the multithreaded scheduler
  int cyc = 0;
  int result;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    result <= recurse_self(cyc);

    if (cyc == 3) `checkd(result, 4);

    if (cyc == 4) `checkd(result, 11);

    // Complete after the submodule's cycle-4 check, regardless of process order.
    if (cyc == 5) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  sub u_sub (.clk);

  recursive_access #(0) u_comb (
      .clk,
      .cyc
  );
  recursive_access #(1) u_assign (
      .clk,
      .cyc
  );
  recursive_access #(2) u_star (
      .clk,
      .cyc
  );
  recursive_access #(3) u_ff (
      .clk,
      .cyc
  );

  recursive_sched_edges u_sched_edges (
      .clk,
      .cyc
  );

endmodule

// Hierarchical block (with --hierarchical) holding a recursive call
module sub (
    input clk
);  /*verilator hier_block*/

  function automatic int fact(int n);
    if (n <= 1) return 1;
    return n * fact(n - 1);
  endfunction

  int cyc = 0;
  int result;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    result <= fact(cyc);

    if (cyc == 4) `checkd(result, 6);
  end

endmodule

// Each instance has its own state written by a recursive call.
module recursive_access #(
    int MODE = 0
) (
    input clk,
    input int cyc
);
  int source;
  int observed;
  assign source = cyc + 17;

  function automatic int fetch(int depth);
    if (depth > 0) return fetch(depth - 1);
    return source;
  endfunction

  if (MODE == 0) begin : gen_comb_read
    always_comb observed = fetch(2);
  end
  else if (MODE == 1) begin : gen_assign_read
    assign observed = fetch(2);
  end
  else if (MODE == 2) begin : gen_star_read
    // Keep a constant variable argument so re-evaluation depends only on callee read 'source'.
    int dummy = 1;
    always @* observed = fetch(dummy);
  end
  else begin : gen_ff_read
    always_ff @(posedge clk) observed <= fetch(2);
  end

  always @(negedge clk) begin
    if (cyc > 0) `checkd(observed, cyc + (MODE == 3 ? 16 : 17));
  end

  int data;
  int shared_v;
  int sink;
  int result;
  assign data = cyc * 3 + 7;

  function automatic int read_back(int depth);
    if (depth > 0) return read_back(depth - 1);
    return shared_v;
  endfunction

  function automatic int store(int depth, int value);
    if (depth > 0) return store(depth - 1, value);
    shared_v = value;
    return read_back(1) + 1;
  endfunction

  always_comb result = shared_v + 100;

  if (MODE == 0) begin : gen_comb_write
    always_comb sink = store(1, data);
  end
  else if (MODE == 1) begin : gen_assign_write
    assign sink = store(1, data);
  end
  else if (MODE == 2) begin : gen_star_write
    always @* sink = store(1, data);
  end
  else begin : gen_ff_write
    always_ff @(posedge clk) sink <= store(1, data);
  end

  always @(negedge clk) begin
    if (cyc > 0) begin
      int expected;
      expected = data - (MODE == 3 ? 3 : 0);
      `checkd(sink, expected + 1);
      `checkd(result, expected + 100);
    end
  end
endmodule

module recursive_sched_edges (
    input clk,
    input int cyc
);
  // Base-case write followed by read after the recursive call must not report a cycle.
  int zero = 0;
  int fw_v;
  int fw_y;
  function automatic int write_then_read_after_call(input int d);
    int r;
    if (d > 0) begin
      r = write_then_read_after_call(d - 1);
      return fw_v + r;
    end
    fw_v = 7;
    return fw_v;
  endfunction
  assign fw_y = write_then_read_after_call(zero + 1);

  // Conditional write before read leaves the incoming value live across the loop.
  logic cw_en = 0;
  // verilator lint_off UNOPTFLAT
  int cw_yb;
  int cw_vb;
  // verilator lint_on UNOPTFLAT
  function automatic int cond_write_read(input int d, input bit e);
    if (d > 0) return cond_write_read(d - 1, e);
    if (e) cw_vb = 1;
    return cw_vb;
  endfunction
  always @* cw_yb = cond_write_read(1, cw_en);
  always @* cw_vb = (cw_yb < 5) ? cw_yb + 1 : cw_yb;

  // Mutual recursion and multiple combinational callers sharing one recursive callee.
  int mut_src;
  int mut_y1;
  int mut_y2;
  function automatic int mut_b(input int d);
    if (d <= 0) return mut_src;
    return mut_a(d - 1) + 1;
  endfunction
  function automatic int mut_a(input int d);
    if (d <= 0) return mut_src;
    return mut_b(d - 1) + 10;
  endfunction
  always_comb mut_y1 = mut_a(2) + 1;
  always_comb mut_y2 = mut_a(2) + 2;

  // Latch calling a recursive reader updates only while enabled.
  logic latch_en;
  int latch_src;
  int latch_q;
  function automatic int fetch_latch(input int d);
    if (d > 0) return fetch_latch(d - 1);
    return latch_src;
  endfunction
  always_latch begin
    if (latch_en) latch_q = fetch_latch(1);
  end

  // Top-level input read only inside a recursive callee must track both clock edges.
  bit clk_copy;
  function automatic bit read_clk(input int d);
    if (d > 0) return read_clk(d - 1);
    return clk;
  endfunction
  always_comb clk_copy = read_clk(1);
  always @(posedge clk) `checkd(clk_copy, 1);
  always @(negedge clk) `checkd(clk_copy, 0);

  // Caller definitely writes before calling a recursive reader (no cycle).
  int wtr_v;
  int wtr_y;
  int wtr_star_v;
  int wtr_star_y;
  function automatic int read_wtr(input int d);
    if (d > 0) return read_wtr(d - 1);
    return wtr_v;
  endfunction
  function automatic int read_wtr_star(input int d);
    if (d > 0) return read_wtr_star(d - 1);
    return wtr_star_v;
  endfunction
  always_comb begin
    wtr_v = cyc + 5;
    wtr_y = read_wtr(1);
  end
  always @* begin
    wtr_star_v = cyc + 7;
    wtr_star_y = read_wtr_star(1);
  end

  // Caller reads after a recursive callee definitely writes (no cycle).
  int raw_v;
  int raw_y;
  function automatic void set_raw_v(input int d, input int val);
    if (d > 0) set_raw_v(d - 1, val);
    else raw_v = val;
  endfunction
  always_comb begin
    set_raw_v(1, cyc + 9);
    raw_y = raw_v + 1;
  end

  // Same recursive function called from both clocked and combinational logic.
  int shared_src;
  int shared_ff;
  int shared_comb;
  function automatic int fetch_shared(input int d);
    if (d > 0) return fetch_shared(d - 1);
    return shared_src;
  endfunction
  always_ff @(posedge clk) shared_ff <= fetch_shared(1);
  always_comb shared_comb = fetch_shared(1);

  // Write-only force inside a recursive callee must not leave VlForceVec in implicit sensitivities.
  int frc_sig;
  int frc_obs;
  function automatic void rec_force_only(input int d);
    if (d > 0) rec_force_only(d - 1);
    else force frc_sig = 42;
  endfunction
  always_comb begin
    frc_sig = 10;
    rec_force_only(1);
    frc_obs = frc_sig;
  end

  always @(posedge clk) begin
    shared_src <= cyc + 20;
    mut_src <= cyc + 3;
    if (cyc == 0) begin
      latch_en <= 1;
      latch_src <= 11;
    end
    else if (cyc == 1) begin
      latch_src <= 22;
    end
    else if (cyc == 2) begin
      latch_en <= 0;
      latch_src <= 99;
    end
  end

  always @(negedge clk) begin
    if (cyc > 0) begin
      `checkd(fw_v, 7);
      `checkd(fw_y, 14);
      `checkd(cw_vb, 5);
      `checkd(cw_yb, 5);
      `checkd(mut_y1, cyc + 14);
      `checkd(mut_y2, cyc + 15);
      `checkd(wtr_v, cyc + 5);
      `checkd(wtr_y, cyc + 5);
      `checkd(wtr_star_v, cyc + 7);
      `checkd(wtr_star_y, cyc + 7);
      `checkd(raw_v, cyc + 9);
      `checkd(raw_y, cyc + 10);
      `checkd(shared_comb, cyc + 19);
      `checkd(frc_obs, 42);
    end
    if (cyc >= 2) `checkd(shared_ff, cyc + 18);
    if (cyc == 1) `checkd(latch_q, 11);
    if (cyc == 2) `checkd(latch_q, 22);
    if (cyc == 3) `checkd(latch_q, 22);
  end
endmodule
