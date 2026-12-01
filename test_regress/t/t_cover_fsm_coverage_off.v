// DESCRIPTION: Verilator: coverage_off excludes FSM coverage
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package nonenum_pkg;
  localparam logic [1:0] PK_IDLE = 2'd0;
  localparam logic [1:0] PK_RUN = 2'd1;
  // verilator coverage_off
  localparam logic [1:0] PK_DONE_COVOFF = 2'd2;
  // verilator coverage_on
  localparam logic [1:0] PK_ERR = 2'd3;
endpackage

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

  typedef enum logic [1:0] {
    C_IDLE = 2'd0,
    C_RUN = 2'd1,
    C_DONE = 2'd2,
    C_ERR = 2'd3
  } combo_state_t;

  combo_state_t off_combo_q /*verilator fsm_state*/;
  combo_state_t off_combo_d;
  // verilator coverage_off
  always_comb begin
    off_combo_d = off_combo_q;
    case (off_combo_q)
      C_IDLE: if (start) off_combo_d = C_RUN;
      C_RUN: off_combo_d = C_DONE;
      default: off_combo_d = C_ERR;
    endcase
  end
  // verilator coverage_on
  always_ff @(posedge clk) begin
    if (rst) off_combo_q <= C_IDLE;
    else off_combo_q <= off_combo_d;
  end

  combo_state_t on_combo_q /*verilator fsm_state*/;
  combo_state_t on_combo_d;
  always_comb begin
    on_combo_d = on_combo_q;
    case (on_combo_q)
      C_IDLE: if (start) on_combo_d = C_RUN;
      C_RUN: on_combo_d = C_DONE;
      default: on_combo_d = C_ERR;
    endcase
  end
  always_ff @(posedge clk) begin
    if (rst) on_combo_q <= C_IDLE;
    else on_combo_q <= on_combo_d;
  end

  combo_state_t reg_off_combo_q /*verilator fsm_state*/;
  combo_state_t reg_off_combo_d;
  always_comb begin
    reg_off_combo_d = reg_off_combo_q;
    case (reg_off_combo_q)
      C_IDLE: if (start) reg_off_combo_d = C_RUN;
      C_RUN: reg_off_combo_d = C_DONE;
      default: reg_off_combo_d = C_ERR;
    endcase
  end
  // verilator coverage_off
  always_ff @(posedge clk) begin
    if (rst) reg_off_combo_q <= C_IDLE;
    else reg_off_combo_q <= reg_off_combo_d;
  end
  // verilator coverage_on

  typedef enum logic [1:0] {
    CI_IDLE = 2'd0,
    CI_RUN = 2'd1,
    CI_DONE = 2'd2
  } combo_if_state_t;

  combo_if_state_t off_combo_if_q /*verilator fsm_state*/;
  combo_if_state_t off_combo_if_d;
  // verilator coverage_off
  always_comb begin
    off_combo_if_d = off_combo_if_q;
    if (off_combo_if_q == CI_IDLE) off_combo_if_d = start ? CI_RUN : CI_IDLE;
    else if (off_combo_if_q == CI_RUN) off_combo_if_d = CI_DONE;
    else if (off_combo_if_q == CI_DONE) off_combo_if_d = CI_IDLE;
  end
  // verilator coverage_on
  always_ff @(posedge clk) begin
    if (rst) off_combo_if_q <= CI_IDLE;
    else off_combo_if_q <= off_combo_if_d;
  end

  combo_if_state_t on_combo_if_q /*verilator fsm_state*/;
  combo_if_state_t on_combo_if_d;
  always_comb begin
    on_combo_if_d = on_combo_if_q;
    if (on_combo_if_q == CI_IDLE) on_combo_if_d = start ? CI_RUN : CI_IDLE;
    else if (on_combo_if_q == CI_RUN) on_combo_if_d = CI_DONE;
    else if (on_combo_if_q == CI_DONE) on_combo_if_d = CI_IDLE;
  end
  always_ff @(posedge clk) begin
    if (rst) on_combo_if_q <= CI_IDLE;
    else on_combo_if_q <= on_combo_if_d;
  end

  combo_if_state_t reg_off_combo_if_q /*verilator fsm_state*/;
  combo_if_state_t reg_off_combo_if_d;
  always_comb begin
    reg_off_combo_if_d = reg_off_combo_if_q;
    if (reg_off_combo_if_q == CI_IDLE) reg_off_combo_if_d = start ? CI_RUN : CI_IDLE;
    else if (reg_off_combo_if_q == CI_RUN) reg_off_combo_if_d = CI_DONE;
    else if (reg_off_combo_if_q == CI_DONE) reg_off_combo_if_d = CI_IDLE;
  end
  // verilator coverage_off
  always_ff @(posedge clk) begin
    if (rst) reg_off_combo_if_q <= CI_IDLE;
    else reg_off_combo_if_q <= reg_off_combo_if_d;
  end
  // verilator coverage_on

  typedef enum logic [1:0] {
    M_IDLE = 2'd0,
    M_RUN = 2'd1,
    M_DONE = 2'd2,
    M_ERR = 2'd3
  } multi_state_t;

  multi_state_t multi_off_state /*verilator fsm_state*/;
  multi_state_t multi_on_state /*verilator fsm_state*/;
  always_ff @(posedge clk) begin
    // verilator coverage_off
    case (multi_off_state)
      M_IDLE: if (start) multi_off_state <= M_RUN;
      M_RUN: multi_off_state <= M_DONE;
      default: multi_off_state <= M_ERR;
    endcase
    // verilator coverage_on
    case (multi_on_state)
      M_IDLE: if (start) multi_on_state <= M_RUN;
      M_RUN: multi_on_state <= M_DONE;
      default: multi_on_state <= M_ERR;
    endcase
  end

  // Partial coverage_off: one state declaration is under coverage_off.
  typedef enum logic [1:0] {
    SS_IDLE = 2'd0,
    SS_RUN = 2'd1,
    // verilator coverage_off
    SS_DONE_COVOFF = 2'd2,
    // verilator coverage_on
    SS_ERR = 2'd3
  } state_off_t;

  // Full expansion exercises the expanded handler for the off state.
  state_off_t state_off /*verilator fsm_state_full*/;

  always_ff @(posedge clk) begin
    if (rst) state_off <= SS_IDLE;
    else begin
      case (state_off)
        SS_IDLE: state_off <= SS_RUN;
        SS_RUN: state_off <= SS_DONE_COVOFF;
        SS_DONE_COVOFF: state_off <= SS_ERR;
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

  // Non-enum states come from localparams; one declaration is under coverage_off.
  localparam logic [1:0] NS_IDLE = 2'd0;
  localparam logic [1:0] NS_RUN = 2'd1;
  // verilator coverage_off
  localparam logic [1:0] NS_DONE_COVOFF = 2'd2;
  // verilator coverage_on
  localparam logic [1:0] NS_ERR = 2'd3;

  logic [1:0] nonenum_off /*verilator fsm_state*/;

  always_ff @(posedge clk) begin
    if (rst) nonenum_off <= NS_IDLE;
    else begin
      case (nonenum_off)
        NS_IDLE: nonenum_off <= NS_RUN;
        NS_RUN: nonenum_off <= NS_DONE_COVOFF;
        NS_DONE_COVOFF: nonenum_off <= NS_ERR;
        NS_ERR: nonenum_off <= NS_IDLE;
      endcase
    end
  end

  // Package params are not resolved, so their coverage_off is ignored.
  logic [1:0] pkg_nonenum /*verilator fsm_state*/;

  always_ff @(posedge clk) begin
    if (rst) pkg_nonenum <= nonenum_pkg::PK_IDLE;
    else begin
      case (pkg_nonenum)
        nonenum_pkg::PK_IDLE: pkg_nonenum <= nonenum_pkg::PK_RUN;
        nonenum_pkg::PK_RUN: pkg_nonenum <= nonenum_pkg::PK_DONE_COVOFF;
        nonenum_pkg::PK_DONE_COVOFF: pkg_nonenum <= nonenum_pkg::PK_ERR;
        nonenum_pkg::PK_ERR: pkg_nonenum <= nonenum_pkg::PK_IDLE;
      endcase
    end
  end

endmodule
