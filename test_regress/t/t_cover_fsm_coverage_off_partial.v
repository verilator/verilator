// DESCRIPTION: Verilator: partial coverage_off for FSM states and arcs
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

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

  // One state declaration is under coverage_off.
  typedef enum logic [1:0] {
    SS_IDLE = 2'd0,
    SS_RUN = 2'd1,
    // verilator coverage_off
    SS_DONE = 2'd2,
    // verilator coverage_on
    SS_ERR = 2'd3
  } state_off_t;

  state_off_t state_off /*verilator fsm_state*/;

  always_ff @(posedge clk) begin
    if (rst) state_off <= SS_IDLE;
    else begin
      case (state_off)
        SS_IDLE: state_off <= SS_RUN;
        SS_RUN: state_off <= SS_DONE;
        SS_DONE: state_off <= SS_ERR;
        SS_ERR: state_off <= SS_IDLE;
      endcase
    end
  end

  // One case item defining an arc is under coverage_off.
  typedef enum logic [1:0] {
    AC_IDLE = 2'd0,
    AC_RUN = 2'd1,
    AC_DONE = 2'd2,
    AC_ERR = 2'd3
  } arc_case_t;

  arc_case_t arc_case /*verilator fsm_state*/;

  always_ff @(posedge clk) begin
    if (rst) arc_case <= AC_IDLE;
    else begin
      case (arc_case)
        AC_IDLE: arc_case <= AC_RUN;
        AC_RUN: arc_case <= AC_DONE;
        // verilator coverage_off
        AC_DONE: arc_case <= AC_ERR;
        // verilator coverage_on
        AC_ERR: arc_case <= AC_IDLE;
      endcase
    end
  end

  // One if-chain branch defining an arc is under coverage_off.
  typedef enum logic [1:0] {
    AI_IDLE = 2'd0,
    AI_RUN = 2'd1,
    AI_DONE = 2'd2
  } arc_if_t;

  arc_if_t arc_if /*verilator fsm_state*/;

  always_ff @(posedge clk) begin
    if (rst) arc_if <= AI_IDLE;
    else if (arc_if == AI_IDLE) arc_if <= start ? AI_RUN : AI_IDLE;
    // verilator coverage_off
    else if (arc_if == AI_RUN) arc_if <= AI_DONE;
    // verilator coverage_on
    else if (arc_if == AI_DONE) arc_if <= AI_IDLE;
  end

  // One off arc targets the expanded reset state, next to an on arc.
  typedef enum logic [1:0] {
    AR_IDLE = 2'd0,
    AR_RUN = 2'd1,
    AR_DONE = 2'd2,
    AR_ERR = 2'd3
  } arc_reset_t;

  arc_reset_t arc_reset /*verilator fsm_state*/;

  always_ff @(posedge clk) begin
    if (rst) arc_reset <= AR_IDLE;
    else begin
      case (arc_reset)
        AR_IDLE: arc_reset <= AR_RUN;
        AR_RUN: arc_reset <= AR_DONE;
        // verilator coverage_off
        AR_DONE: arc_reset <= AR_IDLE;
        // verilator coverage_on
        AR_ERR: arc_reset <= AR_IDLE;
      endcase
    end
  end

endmodule
