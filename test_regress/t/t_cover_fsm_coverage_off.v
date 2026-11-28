// DESCRIPTION: Verilator: coverage_off excludes FSM coverage
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  typedef enum logic [1:0] {
    S_IDLE = 2'd0,
    S_RUN = 2'd1,
    S_DONE = 2'd2,
    S_ERR = 2'd3
  } state_t;

  logic rst;
  logic start;
  integer cyc;

  initial begin
    rst = 1'b1;
    start = 1'b0;
    cyc = 0;
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 1) rst <= 1'b0;
    if (cyc == 2) start <= 1'b1;
    if (cyc == 3) start <= 1'b0;
    if (cyc == 8) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  state_t off_state /*verilator fsm_state*/;
  // verilator coverage_off
  always_ff @(posedge clk) begin
    if (rst) begin
      off_state <= S_IDLE;
    end
    else begin
      case (off_state)
        S_IDLE:
        if (start) off_state <= S_RUN;
        else off_state <= S_IDLE;
        S_RUN: off_state <= S_DONE;
        S_DONE: off_state <= S_DONE;
        default: off_state <= S_ERR;
      endcase
    end
  end
  // verilator coverage_on

  state_t inner_off_state /*verilator fsm_state*/;
  always_ff @(posedge clk) begin
    if (rst) begin
      inner_off_state <= S_IDLE;
    end
    else begin
      // verilator coverage_off
      case (inner_off_state)
        S_IDLE:
        if (start) inner_off_state <= S_RUN;
        else inner_off_state <= S_IDLE;
        S_RUN: inner_off_state <= S_DONE;
        S_DONE: inner_off_state <= S_DONE;
        default: inner_off_state <= S_ERR;
      endcase
      // verilator coverage_on
    end
  end

  state_t on_state /*verilator fsm_state*/;
  always_ff @(posedge clk) begin
    if (rst) begin
      on_state <= S_IDLE;
    end
    else begin
      case (on_state)
        S_IDLE:
        if (start) on_state <= S_RUN;
        else on_state <= S_IDLE;
        S_RUN: on_state <= S_DONE;
        S_DONE: on_state <= S_DONE;
        default: on_state <= S_ERR;
      endcase
    end
  end

  typedef enum logic [1:0] {
    I_IDLE = 2'd0,
    I_RUN = 2'd1,
    I_DONE = 2'd2
  } if_state_t;

  if_state_t off_if_state;
  // verilator coverage_off
  always_ff @(posedge clk) begin
    if (rst) off_if_state <= I_IDLE;
    else if (off_if_state == I_IDLE) off_if_state <= start ? I_RUN : I_IDLE;
    else if (off_if_state == I_RUN) off_if_state <= I_DONE;
    else if (off_if_state == I_DONE) off_if_state <= I_IDLE;
  end
  // verilator coverage_on

  if_state_t on_if_state;
  always_ff @(posedge clk) begin
    if (rst) on_if_state <= I_IDLE;
    else if (on_if_state == I_IDLE) on_if_state <= start ? I_RUN : I_IDLE;
    else if (on_if_state == I_RUN) on_if_state <= I_DONE;
    else if (on_if_state == I_DONE) on_if_state <= I_IDLE;
  end

endmodule
