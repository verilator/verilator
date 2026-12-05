// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andrei Girjoaba
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A clocking block output on an interface signal that the design drives with
// a non-blocking assignment. The generated clocking drive runs at the clocking
// event plus the output skew only, so it is no combinational blocking
// assignment and must not raise BLKANDNBLK. A drive issued between two
// clocking events is applied at the next event plus the skew, after the
// non-blocking assignment of that event (IEEE 1800-2023 14.16).

interface ifc (
    input logic clk
);
  logic valid;
  logic ready;
  logic [7:0] partial = 8'h00;
  clocking cbm @(posedge clk);
    default input #1step output #1;
    input ready;
    output valid;
    output partial;
  endclocking
  clocking cbs @(posedge clk);
    default input #1step output #1;
    input valid;
    output ready;
  endclocking
endinterface

module dut (
    input logic clk,
    input logic rst,
    ifc i
);
  // The design toggles valid every cycle
  always @(posedge clk) begin
    if (rst) i.valid <= 1'b0;
    else i.valid <= ~i.valid;
  end
endmodule

class driver;
  virtual ifc vi;
  function new(virtual ifc vi);
    this.vi = vi;
  endfunction
  task reset_s;
    vi.cbs.ready <= 1'b0;
  endtask
  task drive_m;
    vi.cbm.valid <= 1'b1;
  endtask
  task drive_partial;
    vi.cbm.partial[3:0] <= 4'h3;
  endtask
endclass

module partial_driver #(
    parameter W = 7
) (
    input logic clk
);
  typedef logic [W-1:0] word_t;
  word_t value = '0;
  /* verilator lint_off ASCRANGE */
  logic [0:W-1] ascending = '0;
  /* verilator lint_on ASCRANGE */
  word_t expected;
  int calls = 0;
  int index;
  function int next_index();
    calls++;
    return index;
  endfunction
  clocking cb @(posedge clk);
    output value, ascending;
  endclocking
  initial begin
    #1;
    value = '1;
    ascending = '1;
    expected = '1;
    for (int n = 1; n <= 3; n++) begin
      index = (n % 2) * (W - 3);
      @(posedge clk);
      // Evaluate an index with side effects once, and keep the other packed bits.
      cb.value[next_index()+:3] <= 3'(n);
      cb.ascending[W-1-index-:3] <= 3'(n);
      expected[index+:3] = 3'(n);
      @(negedge clk);
      `checkh(value, expected);
      `checkh(ascending, expected);
      `checkh(calls, n);
    end
    // Accumulate disjoint and overlapping selections in one clocking event.
    @(posedge clk);
    value[W-1:4] <= '0;
    cb.value[3:2] <= 2'b11;
    cb.value[1:0] <= 2'b10;
    cb.value[2] <= 1'b0;
    @(negedge clk);
    `checkh(value, W'('ha));
    // Repeating an unchanged clockvar value must still drive the selected bits.
    value = '1;
    @(posedge clk) cb.value[1:0] <= 2'b10;
    @(negedge clk);
    `checkh(value, word_t'('1) & ~word_t'(1));
  end
endmodule

module partial_skew (
    input logic clk
);
  logic [7:0] value = '0;
  clocking cb @(posedge clk);
    output #12 value;
  endclocking
  initial begin
    #1 value = 8'hf0;
    @(posedge clk) cb.value[1:0] <= 2'b01;  // t=5, applied at t=17
    @(posedge clk) cb.value[3:2] <= 2'b10;  // t=15, applied at t=27
    #1 value[7:4] = 4'ha;  // Must survive the pending t=17 drive
    #2;
    `checkh(value, 8'ha1);
    #8 value[7:4] = 4'hb;
    #2;
    `checkh(value, 8'hb9);
    #10;
    `checkh(value, 8'hb9);  // No drive at t=25
  end
endmodule

module partial_cycle (
    input logic clk
);
  logic [15:0] value = '0;
  int index = 0;
  clocking cb @(posedge clk);
    output value;
  endclocking
  initial begin
    #1 value = 16'hffff;
    // Both pending drives must retain their own target indices and RHS values.
    for (int n = 1; n <= 2; n++) begin
      cb.value[index+:4] <= ##(n + 1) 4'(n);
      index += 4;
    end
    @(negedge clk);
    `checkh(value, 16'hffff);
    @(negedge clk);
    `checkh(value, 16'hfff1);
    value[15:8] = 8'hab;
    @(negedge clk);
    `checkh(value, 16'hab21);
  end
endmodule

module whole_unpacked (
    input logic clk
);
  typedef logic [6:0] word_t;
  typedef word_t array_t[3:1];
  typedef struct {
    word_t hi;
    word_t lo;
  } pair_t;
  array_t immediate_array = '{default: '0};
  array_t delayed_array = '{default: '0};
  pair_t immediate_pair = '{default: '0};
  pair_t delayed_pair = '{default: '0};
  array_t payload;
  pair_t pair_payload;
  clocking cb @(posedge clk);
    output immediate_array, immediate_pair;
    output #12 delayed_array, delayed_pair;
  endclocking
  initial begin
    for (int n = 1; n <= 2; n++) begin
      @(posedge clk);
      payload = '{7'(n), 7'(n + 1), 7'(n + 2)};
      pair_payload = '{7'(n), 7'(n + 1)};
      cb.immediate_array <= payload;
      cb.immediate_pair <= pair_payload;
      cb.delayed_array <= payload;
      cb.delayed_pair <= pair_payload;
      #1;
      payload = '{default: '0};
      pair_payload = '{default: '0};
      `checkh(immediate_array[3], 7'(n));
      `checkh(immediate_array[2], 7'(n + 1));
      `checkh(immediate_array[1], 7'(n + 2));
      `checkh(immediate_pair.hi, 7'(n));
      `checkh(immediate_pair.lo, 7'(n + 1));
      `checkh(delayed_array[3], 7'h00);
      `checkh(delayed_pair.hi, 7'h00);
    end
    // Overlapping whole-value drives retain their own values until their skew expires.
    #2;  // t=18, after the first drive at t=17
    `checkh(delayed_array[3], 7'h01);
    `checkh(delayed_array[2], 7'h02);
    `checkh(delayed_array[1], 7'h03);
    `checkh(delayed_pair.hi, 7'h01);
    `checkh(delayed_pair.lo, 7'h02);
    #8;  // t=26, before the second drive at t=27
    `checkh(delayed_array[3], 7'h01);
    `checkh(delayed_pair.hi, 7'h01);
    #2;
    `checkh(delayed_array[3], 7'h02);
    `checkh(delayed_array[2], 7'h03);
    `checkh(delayed_array[1], 7'h04);
    `checkh(delayed_pair.hi, 7'h02);
    `checkh(delayed_pair.lo, 7'h03);
    #10;  // No drive was issued at t=25
    `checkh(delayed_array[3], 7'h02);
    `checkh(delayed_pair.hi, 7'h02);
  end
endmodule

module t;
  logic clk = 0;
  initial forever #5 clk = ~clk;
  logic rst = 1;
  ifc i (clk);
  dut u (
      .clk,
      .rst,
      .i
  );
  driver drv = new(i);
  partial_driver #(7) p7 (clk);
  partial_driver #(33) p33 (clk);
  partial_driver #(65) p65 (clk);
  partial_driver #(95) p95 (clk);
  partial_skew ps (clk);
  partial_cycle pc (clk);
  whole_unpacked wu (clk);
  logic [7:0] partial = 8'h00;
  clocking partial_cb @(posedge clk);
    output partial;
  endclocking

  typedef struct packed {
    logic [3:0] hi;
    logic [3:0] lo;
  } pair_t;
  pair_t structured = '0;
  logic [1:0][3:0] matrix = '0;
  logic [15:8] based = '0;
  logic [3:0] alias_hi = '0, alias_lo = '0;
  clocking aggregate_cb @(posedge clk);
    output structured, matrix, based;
    output combined = {alias_hi, alias_lo};
  endclocking
  initial begin
    #1;
    structured = 8'hf0;
    matrix = 8'hf0;
    based = 8'hf0;
    alias_hi = 4'hf;
    @(posedge clk);
    aggregate_cb.structured.lo <= 4'h1;
    aggregate_cb.matrix[0][1:0] <= 2'b01;
    aggregate_cb.based[11:8] <= 4'h1;
    aggregate_cb.combined[3:0] <= 4'h1;
    @(negedge clk);
    `checkh(structured, 8'hf1);
    `checkh(matrix, 8'hf1);
    `checkh(based, 8'hf1);
    `checkh({alias_hi, alias_lo}, 8'hf1);
  end

  // A partial clocking drive preserves the other bits of the signal.
  initial begin
    #1 partial = 8'hf0;
    @(posedge clk) partial_cb.partial[3:0] <= 4'h1;
    @(negedge clk);
    `checkh(partial, 8'hf1);
  end

  initial begin
    #1 i.partial = 8'hf0;
    @(posedge clk) drv.drive_partial();
    @(negedge clk);
    `checkh(i.partial, 8'hf3);
  end

  initial begin
    drv.reset_s();  // applied at the clocking event t=5 plus the skew
    @(negedge clk) `checkh(i.ready, 1'b0);  // t=10
    rst = 0;
    @(negedge clk) `checkh(i.valid, 1'b1);  // t=20: toggled at t=15
    @(negedge clk) `checkh(i.valid, 1'b0);  // t=30
    @(negedge clk) `checkh(i.valid, 1'b1);  // t=40
    drv.drive_m();  // applied at the clocking event t=45 plus the skew
    @(negedge clk) `checkh(i.valid, 1'b1);  // t=50: the drive won over the toggle to 0
    @(negedge clk) `checkh(i.valid, 1'b0);  // t=60: toggled 1 -> 0 at t=55
    @(negedge clk) `checkh(i.valid, 1'b1);  // t=70
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
