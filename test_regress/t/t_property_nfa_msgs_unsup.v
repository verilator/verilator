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

  // A ranged repetition in a procedural assertion that takes the block's clock
  always @(posedge clk) assert property (a |-> b[*1:2]);
  always @(posedge clk) assert property (b[+]);
  always @(posedge clk) assert property (a |-> b[->1:2]);
  always @(posedge clk) assert property (b[->1:2] |-> c);
  // Likewise a ranged repetition in a clocked assertion
  assert property (@(posedge clk) a |-> (b[*1:2] iff c));
  // A goto repetition with no clocking event
  assert property (a |-> b[->2]);

  // A negation passes on its sequence's rejects, which must each be one attempt's
  assert property (@(posedge clk) not (a [-> 2] ##1 b)) $display("pass");
  assert property (@(posedge clk) not (a ##[1:2] (b ##[1:2] c))) $display("pass");
  assert property (@(posedge clk) not ((a ##1 b) or (c ##1 a [*1:$]))) $display("pass");
  assert property (@(posedge clk) not ((a ##1 b) within (c ##3 d))) $display("pass");

  // A repetition range, or an empty match, leaves several threads per attempt
  assert property (@(posedge clk) not (a [*1:2] ##1 b)) $display("pass");
  cover property (@(posedge clk) not (a [*0:1] ##1 b));
  assert property (@(posedge clk) a |-> not (b [*1:2] ##1 c)) $display("pass");
  // Each operand of a variable-length 'and' rejects on its own
  assert property (@(posedge clk) not ((a ##1 b) and (c ##1 d [->1]))) $display("pass");
  // Supported: checks after an unbounded delay never reject, nor do they in IEEE
  assert property (@(posedge clk) not (a [->1] ##[1:$] b)) $display("pass");
  assert property (@(posedge clk) not ((a ##[1:$] b) ##1 c)) $display("pass");
  // Supported: antecedent rejects are not the property's
  assert property (@(posedge clk) (a or (b ##1 c)) |-> not (d ##1 e)) $display("pass");
  // Supported: without a pass action, a negation fails on its sequence's matches
  assert property (@(posedge clk) not ((a ##1 b) or (c ##2 d))) else $display("fail");
  assert property (@(posedge clk) not (a [*1:2] ##1 b));

  // A ranged delay's candidate rejects on its own checks, not only at the range's end
  assert property (@(posedge clk) not (a ##[1:2] b ##1 c)) $display("pass");
  cover property (@(posedge clk) not (a ##[1:3] (b ##1 c)));
  // Supported: a single-cycle check after the range rejects only at the range's end
  assert property (@(posedge clk) not (a ##[1:3] b)) $display("pass");
  assert property (@(posedge clk) not (a ##[1:2] b ##1 c)) else $display("fail");
  // A negation fails on its sequence's matches, which a wait merges across attempts
  assert property (@(posedge clk) a |-> not (b [->1])) else $display("fail");
  assert property (@(posedge clk) a |-> not (b [->1])) $display("pass");
  else $display("fail");
  assert property (@(posedge clk) not (a [-> 1] or b)) else $display("fail");
  assert property (@(posedge clk) not ((a ##[1:$] b) and c)) else $display("fail");
  // Supported: a negation without a fail action, or without a wait
  assert property (@(posedge clk) a |-> not (b [->1]));
  assert property (@(posedge clk) not (b [*1:2])) else $display("fail");

endmodule
