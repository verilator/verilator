// DESCRIPTION: Verilator: Verilog Test module
//
// Tests bin counts, mixed bin types (single values, lists, ranges), and
// coverage database format (verifies coverage.dat contains covergroup entries).
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Matthew Ballance
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkr(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got=%f exp=%f\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  logic [3:0] data;
  logic [7:0] opcode;
  logic signed [3:0] sdata;
  bit [6:0] named_value;
  bit tag;

  typedef struct packed {bit [7:0] value;} f_t;
  f_t f1;

  // cg: basic bin count tracking
  covergroup cg;
    coverpoint data {
      bins zero = {0};
      bins low = {[1 : 3]};
    }
  endgroup

  // cg_mixed: mixed bin types - single values, multi-value lists, ranges
  covergroup cg_mixed;
    coverpoint opcode {
      bins nop = {8'h00};
      bins load = {8'h01, 8'h02, 8'h03};
      bins store = {8'h04, 8'h05};
      bins arith = {[8'h10 : 8'h1F]};
      bins other = {[8'h20 : 8'hFE]};
    }
  endgroup

  // cg_db: labeled coverpoint - verifies the coverage database records the correct hierarchy path
  covergroup cg_db;
    cp: coverpoint data {
      bins low = {[0 : 3]};
      bins high = {[8 : 15]};
    }
  endgroup

  // cg_unbounded: open-ended bin range - '$' resolves to the coverpoint domain max (15 for 4-bit)
  covergroup cg_unbounded;
    cp: coverpoint data {
      bins lo = {[0 : 9]};  // 1 bin: values 0..9
      bins others = {[10 : $]};  // 1 bin: values 10..15 ($ == domain max)
    }
  endgroup

  // cg_unbounded_lo: open-ended LOWER bound - '$' resolves to the domain min (0)
  covergroup cg_unbounded_lo;
    cp: coverpoint data {
      bins start = {[$ : 5]};  // 1 bin: values 0..5  ($ == domain min) -> expr <= 5
      bins rest = {[6 : 15]};
    }
  endgroup

  // cg_unbounded_all: both bounds open ('[$:$]' covers the entire domain -> always true)
  covergroup cg_unbounded_all;
    cp: coverpoint data {
      bins all = {[$ : $]};  // 1 bin: every value
    }
  endgroup

  // cg_unbounded_signed: signed coverpoint with open-ended bounds in both directions
  covergroup cg_unbounded_signed;
    cp: coverpoint sdata {
      bins hi = {[2 : $]};  // sdata >= 2   (signed >=)
      bins lo = {[$ : -2]};  // sdata <= -2  (signed <=)
    }
  endgroup

  // cg_sel: coverpoint over a struct-member part-select expression (AstSel)
  covergroup cg_sel;
    cp: coverpoint f1.value[3:0] {  // low nibble only; upper bits ignored
      bins lo = {[0 : 7]};
      bins hi = {[8 : 15]};
    }
  endgroup

  covergroup cg_namers;
    cp: coverpoint named_value {
      // Empty groups share a base index with the following nonempty namer.
      bins empty_first[] = {[3 : 1]};
      bins first = {7};
      ignore_bins ignored[] = {8, 9};
      bins middle[] = {20, 21, 22};
      bins empty_middle[] = {[3 : 1]};
      bins empty_next[] = {[5 : 4]};
      illegal_bins illegal = {30};
      bins last = {31};
      bins empty_last[] = {[3 : 1]};
    }
    cp_tag: coverpoint tag {
      bins zero = {0};
    }
    cx: cross cp, cp_tag;
  endgroup

  covergroup cg_empty_namers;
    cp: coverpoint named_value {
      bins first[] = {[3 : 1]};
      bins last[] = {[5 : 4]};
    }
  endgroup

  cg cg_inst;
  cg_mixed cg_mixed_inst;
  cg_db cg_db_inst;
  cg_unbounded cg_unbounded_inst;
  cg_unbounded_lo cg_unbounded_lo_inst;
  cg_unbounded_all cg_unbounded_all_inst;
  cg_unbounded_signed cg_unbounded_signed_inst;
  cg_sel cg_sel_inst;
  cg_namers cg_namers_inst;
  cg_empty_namers cg_empty_namers_inst;

  initial begin
    cg_inst = new;
    cg_mixed_inst = new;
    cg_db_inst = new;
    cg_unbounded_inst = new;
    cg_unbounded_lo_inst = new;
    cg_unbounded_all_inst = new;
    cg_unbounded_signed_inst = new;
    cg_sel_inst = new;
    cg_namers_inst = new;
    cg_empty_namers_inst = new;

    data = 0;
    cg_inst.sample();  // zero: 1
    `checkr(cg_inst.get_inst_coverage(), 50.0);
    data = 1;
    cg_inst.sample();  // low: 1
    `checkr(cg_inst.get_inst_coverage(), 100.0);
    data = 2;
    cg_inst.sample();  // low: 2
    data = 2;
    cg_inst.sample();  // low: 3

    opcode = 8'h00;
    cg_mixed_inst.sample();  // nop
    `checkr(cg_mixed_inst.get_inst_coverage(), 20.0);
    opcode = 8'h02;
    cg_mixed_inst.sample();  // load
    `checkr(cg_mixed_inst.get_inst_coverage(), 40.0);
    opcode = 8'h05;
    cg_mixed_inst.sample();  // store
    `checkr(cg_mixed_inst.get_inst_coverage(), 60.0);
    opcode = 8'h15;
    cg_mixed_inst.sample();  // arith
    `checkr(cg_mixed_inst.get_inst_coverage(), 80.0);
    opcode = 8'h80;
    cg_mixed_inst.sample();  // other
    `checkr(cg_mixed_inst.get_inst_coverage(), 100.0);

    data = 1;
    cg_db_inst.sample();  // low
    `checkr(cg_db_inst.get_inst_coverage(), 50.0);
    data = 10;
    cg_db_inst.sample();  // high
    `checkr(cg_db_inst.get_inst_coverage(), 100.0);

    // Open-ended range: '$' upper bound covers values up to the domain max
    data = 5;
    cg_unbounded_inst.sample();  // lo
    `checkr(cg_unbounded_inst.get_inst_coverage(), 50.0);
    data = 12;
    cg_unbounded_inst.sample();  // others ([10:$] covers 12)
    `checkr(cg_unbounded_inst.get_inst_coverage(), 100.0);

    // Open-ended lower bound: '$' min covers values down to 0
    data = 3;
    cg_unbounded_lo_inst.sample();  // start ([$:5] covers 3)
    `checkr(cg_unbounded_lo_inst.get_inst_coverage(), 50.0);
    data = 10;
    cg_unbounded_lo_inst.sample();  // rest
    `checkr(cg_unbounded_lo_inst.get_inst_coverage(), 100.0);

    // Both-open range '[$:$]' matches any value
    data = 7;
    cg_unbounded_all_inst.sample();  // all
    `checkr(cg_unbounded_all_inst.get_inst_coverage(), 100.0);

    // Signed open-ended bounds: '$' resolves to signed domain max/min
    sdata = 5;
    cg_unbounded_signed_inst.sample();  // hi ([2:$] covers 5)
    `checkr(cg_unbounded_signed_inst.get_inst_coverage(), 50.0);
    sdata = -5;
    cg_unbounded_signed_inst.sample();  // lo ([$:-2] covers -5)
    `checkr(cg_unbounded_signed_inst.get_inst_coverage(), 100.0);

    // Part-select coverpoint: only the low nibble is sampled (upper bits ignored)
    f1.value = 8'h03;
    cg_sel_inst.sample();  // nibble 3 -> lo
    `checkr(cg_sel_inst.get_inst_coverage(), 50.0);
    f1.value = 8'hF9;
    cg_sel_inst.sample();  // nibble 9 -> hi (upper bits F ignored)
    `checkr(cg_sel_inst.get_inst_coverage(), 100.0);

    for (int i = 0; i < 5; ++i) begin
      case (i)
        0: named_value = 7;
        1: named_value = 20;
        2: named_value = 21;
        3: named_value = 22;
        default: named_value = 31;
      endcase
      repeat (i + 1) cg_namers_inst.sample();
    end
    named_value = 8;
    cg_namers_inst.sample();
    named_value = 9;
    cg_namers_inst.sample();
    cg_empty_namers_inst.sample();
    `checkr(cg_namers_inst.get_inst_coverage(), 100.0);
    // Only empty bins: nothing contributes, so a nonzero weight gives 0 (IEEE 1800-2023 19.11)
    `checkr(cg_empty_namers_inst.get_inst_coverage(), 0.0);

    $write("*-* All Finished *-*\n");
    $finish;
  end

  // Single-value bins of consecutive values: each bin counts only its own value
  typedef enum logic [2:0] {
    EA,
    EB,
    EC,
    ED,
    EF = 5,
    EG
  } run_e_t;
  logic [6:0] run_u;
  logic signed [6:0] run_s;
  logic [64:0] run_w;
  run_e_t run_e;
  bit run_en;
  covergroup cg_single_runs;
    cp_u: coverpoint run_u {
      bins b126 = {126};
      bins b127 = {127};  // Maximum value, not followed by 0
      bins b0 = {0};
      bins b1 = {1};
      bins b3 = {3};
      bins b4 = {4} iff (run_en);
      bins b5 = {5};
      bins b67 = {6, 7};
      bins b8 = {8};
      bins b8_again = {8};
      bins b9 = {9};
    }
    cp_s: coverpoint run_s {
      bins p62 = {62};
      bins p63 = {63};
      bins m64 = {-64};
      bins m1 = {-1};
      bins z = {0};
      bins p1 = {1};
    }
    cp_w: coverpoint run_w {
      bins w0 = {65'h1_0000_0000_0000_0000};
      bins w1 = {65'h1_0000_0000_0000_0001};
      bins w2 = {65'h1_0000_0000_0000_0002};
    }
    cp_e: coverpoint run_e;
    cp_en: coverpoint run_en {
      bins off = {0};
      bins on = {1};
    }
    cr_e_en: cross cp_e, cp_en;
  endgroup

  initial begin
    cg_single_runs cg_single_runs_inst;
    cg_single_runs_inst = new;
    for (int i = 0; i < 16; ++i) begin
      run_u = 7'(i);
      run_s = 7'(i);
      run_w = 65'h1_0000_0000_0000_0000 + 65'(i) - 65'd2;
      run_e = run_e_t'(3'(i));
      run_en = i != 4;
      repeat (i % 3 + 1) cg_single_runs_inst.sample();
    end
  end

endmodule
