// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv, expv) do if ((gotv) !== (expv)) begin \
  $write("%%Error: %s:%0d: got=%0d exp=%0d (%s !== %s)\n", \
         `__FILE__, `__LINE__, (gotv), (expv), `"gotv`", `"expv`"); \
  `stop; \
end while (0)
// verilog_format: on

module t (
    input clk
);

  global clocking @(posedge clk);
  endclocking

  int cyc = 0;
  logic [4:0] val = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    val = ~val;
  end

  property check(cyc_mod_2, untyped expected);
    @(posedge clk) cyc % 2 == cyc_mod_2 |=> val == expected;
  endproperty

  property sampled_values(signal);
    @(posedge clk) ($changed(signal) == $changed(cyc))
    && ($changed_gclk(signal) == $changed_gclk(cyc))
    && ($changing_gclk(signal) == $changing_gclk(cyc))
    && ($falling_gclk(signal) == $falling_gclk(cyc))
    && ($fell(signal) == $fell(cyc))
    && ($fell_gclk(signal) == $fell_gclk(cyc))
    && ($future_gclk(signal) == $future_gclk(cyc))
    && ($past(signal) == $past(cyc))
    && ($past_gclk(signal) == $past_gclk(cyc))
    && ($rising_gclk(signal) == $rising_gclk(cyc))
    && ($rose(signal) == $rose(cyc))
    && ($rose_gclk(signal) == $rose_gclk(cyc))
    && ($sampled(signal) == $sampled(cyc))
    && ($stable(signal) == $stable(cyc))
    && ($stable_gclk(signal) == $stable_gclk(cyc))
    && ($steady_gclk(signal) == $steady_gclk(cyc));
  endproperty

  // Index formals remain untyped until property argument substitution.
  int queue_values[$] = '{0, 1, 2, 3};
  int dynamic_values[] = '{4, 5, 6, 7};

  property queue_index(idx, expected);
    @(posedge clk) queue_values[idx] == expected;
  endproperty

  property dynamic_index(idx, expected);
    @(posedge clk) dynamic_values[idx] == expected;
  endproperty

  assert property (queue_index(cyc % 4, cyc % 4))
  else $stop;

  assert property (dynamic_index(cyc % 4, 4 + cyc % 4))
  else $stop;

  assert property (sampled_values(cyc));

  assert property (check(0, 5'b11111))
  else begin
    // Assertion should pass
    $display("[%0t] Assert failed, but shouldn't", $time);
    $stop;
  end

  // Untyped port of a property declared after a sequence with a typed port
  bit toggle = 0;
  int seq_passes = 0;

  always @(posedge clk) toggle <= ~toggle;

  sequence typed_seq(bit a);
    a ##1 !a;
  endsequence

  property after_typed_seq(x);
    @(posedge clk) 1 |=> x != $past(x);
  endproperty

  assert property (@(posedge clk) toggle |-> typed_seq(toggle));
  assert property (after_typed_seq(toggle)) seq_passes++;

  always @(negedge clk) if (cyc == 9) `checkd(seq_passes, 8);

  bit failure;
  untyped_in_checker check_toggle (toggle, clk, failure);

  always @(posedge clk) begin
    if (cyc == 10) begin
      `checkd(failure, 0);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

checker untyped_in_checker (input bit sig, input bit clk, output bit failure);
  // Untyped port of a property declared in a checker with typed ports
  property flips(x);
    @(posedge clk) x |=> !x;
  endproperty

  assert property (flips(sig)) else failure = 1'b1;
endchecker
