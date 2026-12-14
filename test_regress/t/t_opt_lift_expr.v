// DESCRIPTION: Verilator: Verilog Test module
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;

  import "DPI-C" function logic impure_0();
  import "DPI-C" function logic impure_1();

  function automatic int one();
    return 1;
  endfunction

  function automatic int two();
    /* verilator no_inline_task */
    return 2;
  endfunction

  int cnt, hit, x;
  function automatic int count(int v);
    ++cnt;
    return v;
  endfunction

  class C;
    static int i = one() + 1;
    static int j = two() + 1;
  endclass

  initial begin
    `checkh(C::i, 2);
    `checkh(C::j, 3);
    // Expr
    `checkh(|$urandom_range(2, 1), 1'b1);
    // LogAnd
    `checkh(impure_0() && 1'b0, 1'b0);
    `checkh(impure_0() && 1'b1, 1'b0);
    `checkh(impure_1() && 1'b0, 1'b0);
    `checkh(impure_1() && 1'b1, 1'b1);
    `checkh(1'b0 && impure_0(), 1'b0);
    `checkh(1'b0 && impure_1(), 1'b0);
    `checkh(1'b1 && impure_0(), 1'b0);
    `checkh(1'b1 && impure_1(), 1'b1);
    `checkh(impure_0() && impure_0(), 1'b0);
    `checkh(impure_0() && impure_1(), 1'b0);
    `checkh(impure_1() && impure_0(), 1'b0);
    `checkh(impure_1() && impure_1(), 1'b1);
    // LogOr
    `checkh(impure_0() || 1'b0, 1'b0);
    `checkh(impure_0() || 1'b1, 1'b1);
    `checkh(impure_1() || 1'b0, 1'b1);
    `checkh(impure_1() || 1'b1, 1'b1);
    `checkh(1'b0 || impure_0(), 1'b0);
    `checkh(1'b0 || impure_1(), 1'b1);
    `checkh(1'b1 || impure_0(), 1'b1);
    `checkh(1'b1 || impure_1(), 1'b1);
    `checkh(impure_0() || impure_0(), 1'b0);
    `checkh(impure_0() || impure_1(), 1'b1);
    `checkh(impure_1() || impure_0(), 1'b1);
    `checkh(impure_1() || impure_1(), 1'b1);
    // LogIf
    `checkh(impure_0() -> 1'b0, 1'b1);
    `checkh(impure_0() -> 1'b1, 1'b1);
    `checkh(impure_1() -> 1'b0, 1'b0);
    `checkh(impure_1() -> 1'b1, 1'b1);
    `checkh(1'b0 -> impure_0(), 1'b1);
    `checkh(1'b0 -> impure_1(), 1'b1);
    `checkh(1'b1 -> impure_0(), 1'b0);
    `checkh(1'b1 -> impure_1(), 1'b1);
    `checkh(impure_0() -> impure_0(), 1'b1);
    `checkh(impure_0() -> impure_1(), 1'b1);
    `checkh(impure_1() -> impure_0(), 1'b0);
    `checkh(impure_1() -> impure_1(), 1'b1);
    // Cond
    `checkh(impure_0() ? 1'b0 : 1'b0, 1'b0);
    `checkh(impure_0() ? 1'b0 : 1'b1, 1'b1);
    `checkh(impure_0() ? 1'b1 : 1'b0, 1'b0);
    `checkh(impure_0() ? 1'b1 : 1'b1, 1'b1);
    `checkh(impure_1() ? 1'b0 : 1'b0, 1'b0);
    `checkh(impure_1() ? 1'b0 : 1'b1, 1'b0);
    `checkh(impure_1() ? 1'b1 : 1'b0, 1'b1);
    `checkh(impure_1() ? 1'b1 : 1'b1, 1'b1);
    `checkh(impure_0() ? impure_0() : 1'b0, 1'b0);
    `checkh(impure_0() ? impure_0() : 1'b1, 1'b1);
    `checkh(impure_0() ? impure_1() : 1'b0, 1'b0);
    `checkh(impure_0() ? impure_1() : 1'b1, 1'b1);
    `checkh(impure_1() ? impure_0() : 1'b0, 1'b0);
    `checkh(impure_1() ? impure_0() : 1'b1, 1'b0);
    `checkh(impure_1() ? impure_1() : 1'b0, 1'b1);
    `checkh(impure_1() ? impure_1() : 1'b1, 1'b1);
    `checkh(impure_0() ? 1'b0 : impure_0(), 1'b0);
    `checkh(impure_0() ? 1'b0 : impure_1(), 1'b1);
    `checkh(impure_0() ? 1'b1 : impure_0(), 1'b0);
    `checkh(impure_0() ? 1'b1 : impure_1(), 1'b1);
    `checkh(impure_1() ? 1'b0 : impure_0(), 1'b0);
    `checkh(impure_1() ? 1'b0 : impure_1(), 1'b0);
    `checkh(impure_1() ? 1'b1 : impure_0(), 1'b1);
    `checkh(impure_1() ? 1'b1 : impure_1(), 1'b1);
    // Case conditions are evaluated in order, until the first match
    cnt = 0;
    x = 1;
    case (x)
      count(0): hit = 1;
      count(1): hit = 2;
      count(2): hit = 3;
      default: hit = 4;
    endcase
    `checkh(hit, 2);
    `checkh(cnt, 2);
    cnt = 0;
    x = 5;
    case (x)
      count(0), count(5), count(6): hit = 1;
      count(5): hit = 2;
      default: hit = 3;
    endcase
    `checkh(hit, 1);
    `checkh(cnt, 2);
    cnt = 0;
    x = 7;
    case (x)
      count(0): hit = 1;
      count(1): hit = 2;
      default: hit = 3;
    endcase
    `checkh(hit, 3);
    `checkh(cnt, 2);
    case (impure_1())
      impure_0(): hit = 1;
      impure_1(): hit = 2;
      default: hit = 3;
    endcase
    `checkh(hit, 2);
    begin : case_cond_hard_method
      int q[$];
      q.push_back(1);
      q.push_back(7);
      for (int i = 0; i < 2; ++i) begin
        case (i)
          0: hit = 10;
          q.pop_front(): hit = 20;
          default: hit = 30;
        endcase
        `checkh(hit, i == 0 ? 10 : 20);
        `checkh(q.size(), 2 - i);
      end
      `checkh(q[0], 7);
    end
    begin : casez_urandom_cond
      process p;
      string before_draw;
      string after_draw;
      int reference_draw;
      p = process::self();
      before_draw = p.get_randstate();
      reference_draw = $urandom();
      after_draw = p.get_randstate();
      p.set_randstate(before_draw);
      casez (2'b11)
        (1'($urandom()) ? 2'b11 : 2'b10): hit = 40;
        default: hit = 41;
      endcase
      `checkh(hit, reference_draw[0] ? 40 : 41);
      `checkh(p.get_randstate() == after_draw, 1'b1);
    end
    // End test
    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
