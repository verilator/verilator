// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  localparam int MIN_N = 3;

  logic [63:0] crc = 64'h5aef0c8dd70a4497;
  logic rst_n = 1'b0;
  logic a, b, c, d, e;
  int cyc = 0;

  int hit_simple = 0;
  int hit_clocked = 0;
  int hit_clocked_disable = 0;
  int hit_default_disable = 0;
  int hit_boolean_or = 0;
  int hit_cover_throughout = 0;
  int hit_chained_ring_multiplicity = 0;
  int hit_fixed_ring_multiplicity = 0;
  int hit_guarded_fixed_ring_multiplicity = 0;
  int hit_range_ring_multiplicity = 0;
  int hit_unbounded_ring_multiplicity = 0;
  int hit_seq_throughout_drop = 0;
  int hit_prop_throughout_drop = 0;
  int hit_consrep_1 = 0;
  int hit_consrep_equal_range = 0;
  int hit_consrep_range_0 = 0;
  int hit_consrep_range = 0;
  int hit_consrep_2 = 0;
  int hit_consrep_3 = 0;
  int hit_consrep_unbounded_0 = 0;
  int hit_consrep_star = 0;
  int hit_consrep_unbounded_1 = 0;
  int hit_consrep_plus = 0;
  int hit_consrep_unbounded_2 = 0;
  int hit_consrep_unbounded_2_expanded = 0;
  int hit_consrep_unbounded_param = 0;
  int hit_consrep_unbounded_param_expanded = 0;

  default clocking cb @(posedge clk);
  endclocking

  // Non-adjacent CRC bits to avoid LFSR shift correlation
  assign a = crc[0];
  assign b = crc[5];
  assign c = crc[10];
  assign d = crc[15];
  assign e = crc[20];

  // Form 1: cover sequence ( sexpr ) stmt
  cover sequence (a | b | c | d | e) hit_simple++;

  // Form 2: cover sequence ( clocking_event sexpr ) stmt
  cover sequence (@(posedge clk) (a | b | c | d | e) ##[1:3] b) hit_clocked++;

  // Form 3: cover sequence ( clocking_event disable iff (expr) sexpr ) stmt
  cover sequence (@(posedge clk) disable iff (!rst_n) a ##1 b) hit_clocked_disable++;

  // Form 4: cover sequence ( disable iff (expr) sexpr ) stmt
  cover sequence (disable iff (!rst_n) a ##1 c) hit_default_disable++;

  // Coincident boolean alternatives are one sequence end, not two paths.
  cover sequence ((cyc == 1) or(cyc <= 1)) hit_boolean_or++;

  // Cover-sequence endpoints retain their enclosing throughout guard.
  cover sequence (1'b1 throughout ((cyc <= 1) [* 1: 2])) hit_cover_throughout++;

  // Two prefix matches enter the same fixed-delay ring slot.
  cover sequence (((cyc <= 1) [* 1: 2]) ##0 ((cyc == 1) ##2 (cyc == 3)))
    hit_fixed_ring_multiplicity++;

  // Of those two prefix matches, only the one starting at cycle 1 satisfies the guard.
  cover sequence ((cyc >= 1) throughout (((cyc <= 1) [* 1: 2]) ##0 ((cyc == 1) ##2 (cyc == 3))))
    hit_guarded_fixed_ring_multiplicity++;

  // The same multiplicity occupies each endpoint of a consecutive-repetition range ring.
  cover sequence (((cyc <= 1) [* 1: 2]) ##0 ((cyc >= 1) [* 1: 3])) hit_range_ring_multiplicity++;

  // Multiplicity crosses a fixed-delay ring before entering a range ring.
  cover sequence ((((cyc <= 1) [* 1: 2]) ##0 ((cyc >= 1) ##2 (cyc >= 3))) ##0
                  ((cyc >= 3) [* 1: 2]))
    hit_chained_ring_multiplicity++;

  // A one-slot ring retains both attempts until cycle 4, requiring self-loop feedback.
  cover sequence ((cyc <= 1) ##[2:$] (cyc == 4)) hit_unbounded_ring_multiplicity++;

  // A guard failing on the end tick drops the match: attempts at cycles 4, 10, ..., 94.
  cover sequence ((cyc % 3 != 0) throughout ((cyc % 2 == 0) ##1 1'b1)) hit_seq_throughout_drop++;
  cover property ((cyc % 3 != 0) throughout ((cyc % 2 == 0) ##1 1'b1))
    hit_prop_throughout_drop++;

  // Form 5: consecutive repetition, counted per end-of-match
  cover sequence (a [* 1]) hit_consrep_1++;
  cover sequence (a [* 1: 1]) hit_consrep_equal_range++;
  cover sequence (a [* 0: 1]) hit_consrep_range_0++;
  cover sequence (a [* 2: 3]) hit_consrep_range++;
  cover sequence (a [* 2]) hit_consrep_2++;
  cover sequence (a [* 3]) hit_consrep_3++;

  // Explicit unbounded ranges and their IEEE 1800-2023 equivalents
  cover sequence (a [*0:$]) hit_consrep_unbounded_0++;
  cover sequence (a [*]) hit_consrep_star++;
  cover sequence (a [*1:$]) hit_consrep_unbounded_1++;
  cover sequence (a [+]) hit_consrep_plus++;
  cover sequence (a [*2:$]) hit_consrep_unbounded_2++;
  cover sequence (a ##1 a [+]) hit_consrep_unbounded_2_expanded++;
  cover sequence (a [*MIN_N:$]) hit_consrep_unbounded_param++;
  cover sequence (a [*2] ##1 a [+]) hit_consrep_unbounded_param_expanded++;

  always @(posedge clk) begin
`ifdef TEST_VERBOSE
    $write("[%0t] cyc=%0d crc=%x a=%b b=%b c=%b d=%b e=%b\n", $time, cyc, crc, a, b, c, d, e);
`endif
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[1] ^ crc[0]};
    if (cyc == 2) rst_n <= 1'b1;
    if (cyc == 99) begin
      `checkh(crc, 64'h261a9f1371d7aadf);
      $finish;
    end
  end

  // Read the counters in 'final', not the clocked block: a same-cycle read of a
  // cover counter races the cover's increment under --threads (vltmt). Verilator
  // counts one more end-of-match than others on some forms.
  final begin
`ifdef TEST_VERBOSE
    $write("simple=%0d clocked=%0d clk_dis=%0d def_dis=%0d range=%0d 2=%0d 3=%0d\n", hit_simple,
           hit_clocked, hit_clocked_disable, hit_default_disable, hit_consrep_range, hit_consrep_2,
           hit_consrep_3);
`endif
    `checkd(hit_simple, 96);  // Other sims: 5, 95
    `checkd(hit_clocked, 149);
    `checkd(hit_clocked_disable, 27);
    `checkd(hit_default_disable, 30);
    `checkd(hit_boolean_or, 2);
    `checkd(hit_cover_throughout, 3);
    `checkd(hit_chained_ring_multiplicity, 4);
    `checkd(hit_fixed_ring_multiplicity, 2);
    `checkd(hit_guarded_fixed_ring_multiplicity, 1);
    `checkd(hit_range_ring_multiplicity, 6);
    `checkd(hit_unbounded_ring_multiplicity, 2);
    `checkd(hit_seq_throughout_drop, 16);
    `checkd(hit_prop_throughout_drop, 16);
    // a[*1:1] == a[*1] (IEEE 1800-2023 16.9.2)
    `checkd(hit_consrep_1, 55);
    `checkd(hit_consrep_equal_range, hit_consrep_1);
    `checkd(hit_consrep_range_0, 154);  // Counts both empty and nonempty matches
    `checkd(hit_consrep_2, 30);  // Other sims: 29
    `checkd(hit_consrep_3, 14);  // Other sims: 13
    // a[*2:3] == a[*2] or a[*3] (IEEE 1800-2023 16.9.2)
    `checkd(hit_consrep_range, hit_consrep_2 + hit_consrep_3);
    `checkd(hit_consrep_unbounded_0, hit_consrep_star);
    `checkd(hit_consrep_unbounded_1, hit_consrep_plus);
    `checkd(hit_consrep_unbounded_2, hit_consrep_unbounded_2_expanded);
    `checkd(hit_consrep_unbounded_param, hit_consrep_unbounded_param_expanded);
    $write("*-* All Finished *-*\n");
  end
endmodule
