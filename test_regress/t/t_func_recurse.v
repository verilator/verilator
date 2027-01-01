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
    always @* observed = fetch(cyc & 1);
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
