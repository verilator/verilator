// DESCRIPTION: Verilator: Module specialization uses shared copies, including for defaults
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eric Mejdrich
// SPDX-License-Identifier: CC0-1.0

module leaf #(
    parameter int W = 4,
    parameter int Q[$] = '{1, 2},
    parameter type T = int
) (output int value);
  typedef logic [W-1:0] word_t;
  word_t data;
  function automatic int width_of_data();
    return $bits(data);
  endfunction
  assign value = W + Q[1] + $bits(T);
endmodule

module t #(parameter int N = 4);
  int a, b, c, d, e;
`ifdef OVERRIDE_FIRST
  leaf #(.W(8), .Q('{3, 5}), .T(byte)) changed1 (c);
`endif
  leaf omitted (a);
  leaf #(.W(4), .Q('{1, 2}), .T(int)) explicit_default (b);
`ifndef OVERRIDE_FIRST
  leaf #(.W(8), .Q('{3, 5}), .T(byte)) changed1 (c);
`endif
  leaf #(.W(8), .Q('{3, 5}), .T(byte)) changed2 (d);
  leaf #(.W(N)) scaled (e);

  initial begin
    if (a != 38 || b != 38 || c != 21 || d != 21) $stop;
`ifdef EXPECT_E
    if (e != `EXPECT_E) $stop;
`else
    if (e != N + 34) $stop;
`endif
    // Hierarchical references must resolve inside the selected specialization.
    if (omitted.width_of_data() != 4 || explicit_default.width_of_data() != 4) $stop;
    if (changed1.width_of_data() != 8 || changed2.width_of_data() != 8) $stop;
    if (scaled.width_of_data() != N) $stop;
    if ($bits(omitted.data) != 4 || $bits(explicit_default.data) != 4) $stop;
    if ($bits(changed1.data) != 8 || $bits(changed2.data) != 8) $stop;
    if ($bits(scaled.data) != N) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
