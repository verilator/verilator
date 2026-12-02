// DESCRIPTION: Verilator: Reject-sink whitelist shape coverage
//
// verilog_format: off
module t (input logic clk);
  logic a, b, c;
  int side_effects;

  function automatic logic impure(input logic value);
    side_effects++;
    return value;
  endfunction

  // A fixed-delay prefix with an impure expression must stay on the general path.
  /* verilator lint_off SIDEEFFECT */
  assert property (@(posedge clk) impure(a) ##1 (b [*1:$] ##0 c));
  /* verilator lint_on SIDEEFFECT */

  // Sequence events are not assertion directives and cannot use a reject sink.
  sequence seq_event;
    @(posedge clk) a [*1:$] ##0 b;
  endsequence
  initial @seq_event;
endmodule
