// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Madhusudan Kannan
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
module t (input logic clk);
  logic a, b, c, d;
  localparam int P = 2;

  // Waiting on this sequence event completes when the unbounded sequence matches.
  sequence seq_event;
    @(posedge clk) a [*1:$] ##0 b;
  endsequence
  initial forever begin
    @seq_event;
  end

  // Legal constant and parameterized delay/repetition forms.
  assert property (@(posedge clk) a ##[*] b);
  assert property (@(posedge clk) a ##[+] b);
  assert property (@(posedge clk) a ##[1:$] b);
  assert property (@(posedge clk) a [+] ##0 b);
  assert property (@(posedge clk) a [*] ##0 b);
  assert property (@(posedge clk) ##P a);
  assert property (@(posedge clk) ##(P + 1) a);
  assert property (@(posedge clk) a [*P:$] ##0 b);

  // Match-item subroutine calls are legal.
  /* verilator lint_off SIDEEFFECT */
  assert property (@(posedge clk) a [*1:$] ##0 (b, $display("m")));
  assert property (@(posedge clk) (a, $display("m")) [*1:$] ##0 b);
  assert property (@(posedge clk) (a, $display("m")) ##1 (b [*1:$] ##0 c));
  /* verilator lint_on SIDEEFFECT */

  // Exercise legal zero-minimum, sampled-expression, delayed, disabled, and composite properties.
  assert property (@(posedge clk) a [*0:$] ##0 b);
  assert property (@(posedge clk) 1'b1 [*1:$] ##0 b);
  assert property (@(posedge clk) $past(a) [*1:$] ##0 b);
  assert property (@(posedge clk) ##1 (a [*1:$] ##0 b));
  assert property (@(posedge clk) a [*1:$] ##0 b)
  else begin end
  assert property (@(posedge clk) disable iff (c) a [*1:$] ##0 b)
  else begin end
  assert property (@(posedge clk) disable iff (c) a |-> b);
  assert property (@(posedge clk) disable iff (c) a ##1 b);
  assert property (@(posedge clk) not (a [*1:$] ##0 b));
  assert property (@(posedge clk) (a ##1 b) |-> c [*1:$] ##0 d);
  assert property (@(posedge clk) a |-> b [*1:$] ##0 c);
  assert property (@(posedge clk) a |-> (b [*1:$] ##0 c));
  assert property (@(posedge clk) a |-> b)
    $display("general implication pass");
  else $display("general implication failure");
  assert property (@(posedge clk) a |-> b)
    $display("implication pass only");
  assert property (@(posedge clk) a ##0 b);
  assert property (@(posedge clk) a [*1:$] ##0 (b ##1 c));
  assert property (@(posedge clk) a [*2:$] ##0 b);
  assert property (@(posedge clk) a [*3:$] ##0 b);
  assert property (@(posedge clk) a [*1:3] ##0 b);
  assert property (@(posedge clk) a [*1:$] ##[0:1] b);
  assert property (@(posedge clk) a [*1:$] ##1 b);
  assert property (@(posedge clk) a ##2 (b [*1:$] ##0 c));
  cover property (@(posedge clk) a [*1:$] ##0 b);
  assert property (@(posedge clk) (a [*1:$] ##0 b) or (c [*1:$] ##0 d));
  assert property (@(posedge clk) (a [*1:$] ##0 b) and (c [*1:$] ##0 d));
  assert property (@(posedge clk) (a [*1:$] ##0 b) |-> c [*1:$] ##0 d);
  assert property (@(posedge clk) (a or (a ##2 b)) ##1 c [*1:$] ##0 d);
  assert property (@(posedge clk) c or (a |-> b [*1:$] ##0 d));
  assume property (@(posedge clk) a [*1:$] ##0 b);

endmodule
