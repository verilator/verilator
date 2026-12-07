// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// Regression test for GitHub issue #7498:
// std::randomize() constraint referencing a static class member of a
// *different* class (accessed via a foreach loop) caused an internal error
// in V3Randomize ("Invalid reference?").

// verilog_format: off
`define stop $stop;
`define check_rand(expr, cond) \
begin \
  automatic int result; \
  automatic int prev_result; \
  automatic bit changed = 0; \
  result = (expr); \
  prev_result = result; \
  if (!(cond)) `stop; \
  repeat (20) begin \
    result = (expr); \
    if (!(cond)) `stop; \
    if (result != prev_result) changed = 1; \
    prev_result = result; \
  end \
  if (!changed) `stop; \
end
// verilog_format: on

package tlogy_m_pkg;
  class v_cfg;
    static int num_of_ds = 0;
  endclass

  class tlogy_m;
    v_cfg v[$];
  endclass
endpackage

package s_pkg;
  import tlogy_m_pkg::*;
  class s_cfg;
    tlogy_m t_m;
    bit t_mode;
    int a_d_idx;

    function void setup_h_iw_cfg();
      if (t_mode) begin
        foreach (t_m.v[i]) begin
          if (std::randomize(
                  a_d_idx
              ) with {
                if (t_m.v[i].num_of_ds > 1) {
                  a_d_idx inside {[0 : (t_m.v[i].num_of_ds - 1)]};
                  a_d_idx != 0;
                }
              } == 0)
            `stop;
        end
      end
    endfunction
  endclass
endpackage

class queue_owner;
  protected static int values[$];
endclass

class queue_picker extends queue_owner;
  function int choose(int value);
    int index;
    values = {value, value + 1, value + 2};
    if (std::randomize(index) with { index >= 0; index < values.size(); } == 0) `stop;
    return values[index];
  endfunction
endclass

module t;
  import tlogy_m_pkg::*;
  import s_pkg::*;

  initial begin
    begin
      automatic s_cfg   cfg = new;
      automatic tlogy_m tm = new;
      automatic v_cfg   vc0 = new;
      automatic v_cfg   vc1 = new;

      // Set up: push two entries in the queue and set num_of_ds = 3
      // so the constraint branch (num_of_ds > 1) is exercised.
      tm.v.push_back(vc0);
      tm.v.push_back(vc1);
      v_cfg::num_of_ds = 3;

      cfg.t_m = tm;
      cfg.t_mode = 1'b1;

      repeat (20) begin
        cfg.setup_h_iw_cfg();
        // When num_of_ds = 3 the constraint is:
        //   a_d_idx inside {[0:2]} && a_d_idx != 0
        // so a_d_idx must be 1 or 2.
        if (cfg.a_d_idx < 1 || cfg.a_d_idx > 2) `stop;
      end

      // Also verify that the "no constraint" branch (num_of_ds <= 1)
      // compiles and runs without crashing.
      v_cfg::num_of_ds = 0;
      cfg.setup_h_iw_cfg();

    end

    begin
      // Test: static field of a base class referenced in `std::randomize() with`
      // from a non-static method
      automatic queue_picker picker = new;

      `check_rand(picker.choose(42), result inside {[42 : 44]});
      `check_rand(picker.choose(17), result inside {[17 : 19]});
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
