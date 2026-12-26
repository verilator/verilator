// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2009 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

bit global_bit;

module t (
    clk
);
  input clk;
  int cyc;

  typedef struct packed {
    bit b1;
    bit b0;
  } strp_t;

  typedef struct packed {
    strp_t x1;
    strp_t x0;
  } strp_strp_t;

  typedef union packed {
    strp_t x1;
    strp_t x0;
  } unip_strp_t;

  typedef bit [2:1] arrp_t;
  typedef arrp_t [4:3] arrp_arrp_t;

  typedef strp_t [4:3] arrp_strp_t;

  typedef bit arru_t[2:1];
  typedef arru_t arru_arru_t[4:3];
  typedef arrp_t arru_arrp_t[4:3];
  typedef strp_t arru_strp_t[4:3];

  strp_t v_strp;
  strp_t v_strp2;
  strp_strp_t v_strp_strp;
  unip_strp_t v_unip_strp;
  arrp_t v_arrp;
  arrp_arrp_t v_arrp_arrp;
  arrp_strp_t v_arrp_strp;
  arru_t v_arru;
  arru_arru_t v_arru_arru;
  arru_arrp_t v_arru_arrp;
  arru_strp_t v_arru_strp;

  real v_real;
  real v_arr_real[2];
  string v_string;
  chandle v_chandle;

  typedef struct {
    string s;
    int i;
  } stru_str_t;
  stru_str_t v_stru_str;

  // Unpacked unions are not traced, nor is anything containing one
  typedef union {
    logic [7:0] b;
    int i;
  } unu_t;
  typedef struct {
    unu_t u;
    int i;
  } stru_unu_t;
  typedef union {
    unu_t u;
    int i;
  } unu_unu_t;
  unu_t v_unu;
  stru_unu_t v_stru_unu;
  unu_t v_arr_unu[2];
  unu_unu_t v_unu_unu;

  string v_assoc[string];
  initial v_assoc["key"] = "value";

  typedef struct packed {logic [31:0] data;} str32_t;
  str32_t [1:0] v_str32x2;  // If no --trace-struct, this packed array is traced as 63:0
  initial v_str32x2[0] = 32'hff;
  initial v_str32x2[1] = 0;

  typedef enum int {
    ZERO = 0,
    ONE,
    TWO,
    THREE
  } enumed_t;
  enumed_t v_enumed;
  enumed_t v_enumed2;
  typedef enum logic [2:0] {
    BZERO = 0,
    BONE,
    BTWO,
    BTHREE
  } enumb_t;
  enumb_t v_enumb;
  typedef struct packed {
    enumb_t a;
    enumb_t b;
  } enumb2_str_t;
  enumb2_str_t v_enumb2_str;

  logic [7:0] unpacked_array[-2:0];

  bit               LONGSTART_a_very_long_name_which_will_get_hashed_a_very_long_name_which_will_get_hashed_a_very_long_name_which_will_get_hashed_a_very_long_name_which_will_get_hashed_LONGEND;

  p #(.PARAM(2)) p2 ();
  p #(.PARAM(3)) p3 ();

  p #(
      .PARAM(4)
  )
      a_module_instantiation_with_a_very_long_name_that_once_its_signals_get_concatenated_and_inlined_will_almost_certainly_result_in_them_getting_hashed
      ();

  // Generate blocks without begin-end are levels of hierarchy (IEEE 1800-2023 27.5)
  if (1) p #(.PARAM(5)) p_if ();  // genblk1
  case (1)  // genblk2
    1: p #(.PARAM(6)) p_case ();
  endcase
  // Except a generate if directly nested in an else, and a generate loop
  if (0) p p_else_if ();  // genblk3
  else if (1) p #(.PARAM(7)) p_else_if ();
  for (genvar i = 0; i < 2; ++i) p #(.PARAM(8 + i)) p_for ();  // genblk4[i]

  always @(posedge clk) begin
    cyc <= cyc + 1;
    v_strp <= ~v_strp;
    v_strp2 <= ~v_strp2;
    v_strp_strp <= ~v_strp_strp;
    v_unip_strp <= ~v_unip_strp;
    v_arrp_strp <= ~v_arrp_strp;
    v_arrp <= ~v_arrp;
    v_arrp_arrp <= ~v_arrp_arrp;
    v_real <= v_real + 0.1;
    v_string <= cyc[0] ? "foo" : "bar";
    v_stru_str.s <= cyc[0] ? "foo" : "bar";
    v_unu.i <= ~v_unu.i;
    v_stru_unu.u.i <= ~v_stru_unu.u.i;
    v_stru_unu.i <= ~v_stru_unu.i;
    v_arr_unu[0].i <= ~v_arr_unu[0].i;
    v_arr_unu[1].i <= ~v_arr_unu[1].i;
    v_unu_unu.u.i <= ~v_unu_unu.u.i;
    v_arr_real[0] <= v_arr_real[0] + 0.2;
    v_arr_real[1] <= v_arr_real[1] + 0.3;
    v_enumed <= enumed_t'(v_enumed + 1);
    v_enumed2 <= enumed_t'(v_enumed2 + 2);
    v_enumb <= enumb_t'(v_enumb - 3'd1);
    v_enumb2_str <= {v_enumb, v_enumb};
    for (integer b = 3; b <= 4; b++) begin
      v_arru[b] <= ~v_arru[b];
      v_arru_strp[b] <= ~v_arru_strp[b];
      v_arru_arrp[b] <= ~v_arru_arrp[b];
      for (integer a = 3; a <= 4; a++) begin
        v_arru_arru[a][b] = ~v_arru_arru[a][b];
      end
    end
    v_str32x2[0] <= v_str32x2[0] - 1;
    v_str32x2[1] <= v_str32x2[1] + 1;
    if (cyc == 5) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module p;
  parameter PARAM = 1;
  initial global_bit = 1;
endmodule
