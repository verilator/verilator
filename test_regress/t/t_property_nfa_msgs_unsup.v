// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// Each property exercises one unsupported-diagnostic path of the NFA lowering

module t (
    input clk
);

  bit a = 0, b = 0, c = 0, d = 0, e = 0;

  sequence s_nested; a ##1 b; endsequence

  function automatic bit fbool();
    return a;
  endfunction

  // Property if/else control the fail-only count engine cannot lower
  assert property (@(posedge clk) if (a) 1'b1 ##1 b else 1'b1 ##2 c) $display("pass");
  cover property (@(posedge clk) if (a) 1'b1 ##1 b else 1'b1 ##2 c);
  assert property (@(posedge clk) not (if (a) 1'b1 ##1 b else 1'b1 ##2 c));

  assert property (@(posedge clk) case (a) 1'b0: 1'b1 ##1 b; 1'b1: 1'b1 ##2 c; default: 1'b1 ##1 d;
  endcase)
    $display("pass");

  // An unsupported body under an abort reports itself, not an internal error
  assert property (@(posedge clk) sync_accept_on (a) ((b ##1 c) [* 2]));

  // A body the builder rejects wins over the property if/case message
  assert property (@(posedge clk) if (a) ((b ##1 c)[*2]) else d) $display("pass");

  // A named sequence instance is inlined, not rejected
  assert property (@(posedge clk) s_nested or e);

  // A function call is not a property instance
  assert property (@(posedge clk) fbool() ##1 b);

  // A user-written 'and' of implications is not a property if/case
  assert property (@(posedge clk) (a |-> 1'b1 ##1 b) and(c |-> 1'b1 ##2 d));

  // Property if/else without an action is lowered, not rejected
  assert property (@(posedge clk) if (a) 1'b1 ##1 b else 1'b1 ##2 c);

  // A multi-cycle property with no clocking event is left to later passes
  assert property (a [* 2]);

  // An 'and' operand carrying mid-window sources defers to later passes
  assert property (@(posedge clk) (1'b1 ##[1:2] b) and c);
  assert property (@(posedge clk) c and (1'b1 ##[1:2] b));
  assert property (@(posedge clk) (1'b1 ##[1:300] b) and c);

  // A boolean 'and' operand of a rejected cover-sequence 'or' is freed
  cover sequence (@(posedge clk) ((a and b) or(c ##1 d)));

  // Bounded range prefixes cannot propagate every candidate through a suffix.
  assert property (@(posedge clk) a |-> (1 ##[1:3] b) ##1 c);
  assert property (@(posedge clk) a |-> (##[0:1] b) ##1 c);
  assert property (@(posedge clk) a |-> (1 ##[1:258] b) ##1 c);
  assert property (@(posedge clk)
      a |-> ##[1:2] (a | b | c | d | e) ##1 (a | b | c | d | e));

  // A property operator as an operand of 'and' is unsupported
  assert property (@(posedge clk) a and (not (b ##1 c)));
  assert property (@(posedge clk) a and not (b ##1 c));
  assert property (@(posedge clk) a and s_eventually b);
  assert property (@(posedge clk) a and not (b ##0 c));
  assert property (@(posedge clk) a and not (b[*2]));
  // Likewise of 'or'
  assert property (@(posedge clk) a or not (b ##1 c));
  assert property (@(posedge clk) a or s_eventually b);
  assert property (@(posedge clk) a |=> (not (b ##0 c) or d));
  assert property (@(posedge clk) a |=> (not (b[=1]) or d));
  assert property (@(posedge clk) a |=> (not (b |=> c) or d));
  // Likewise in a property if/case branch, also without an action block
  assert property (@(posedge clk) if (a) (s_eventually b) else c);
  assert property (@(posedge clk) (if (a) s_eventually b else c) and d);
  assert property (@(posedge clk) if (a) not (b ##1 c) else d);
  assert property (@(posedge clk) case (b) 1'b1: s_eventually c; default: d; endcase);
  // Likewise 'until', a multi-cycle 'and' operand or an unbounded delay in a branch
  assert property (@(posedge clk) if (a) (b until c) else d);
  assert property (@(posedge clk) case (a) 1'b1: (b |-> (c until d)); default: d; endcase);
  assert property (@(posedge clk) if (a) (b and (c ##1 d)) else d);
  assert property (@(posedge clk) if (a) (b ##[1:$] c) else d);
  // Likewise a nonconsecutive repetition, 'throughout' or multi-cycle ranged 'always'
  assert property (@(posedge clk) if (a) b[=2] else c);
  assert property (@(posedge clk) a and b[=2]);
  assert property (@(posedge clk) if (a) s_always [0:1] b else c);
  assert property (@(posedge clk) if (a) (b throughout (c ##1 d)) else e);
  // Likewise a goto, zero-minimum repetition, or a multi-cycle operand of 'or' or 'within'
  assert property (@(posedge clk) if (a) b[->2] else c);
  assert property (@(posedge clk) if (a) (b[*0:2] ##1 c) else d);
  assert property (@(posedge clk) if (a) ((b ##1 c) or d) else e);
  assert property (@(posedge clk) if (a) ((b ##1 c) within (d ##3 e)) else b);

endmodule
