// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0

import "DPI-C" function void dpi_disable_asserts();

module sub_cb_fflush (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // A $fflush between the assertions may run a flush callback that turns assertions off
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else begin
        $write("");
        tmp = tmp + 1;
      end
      $fflush;
      assert (b != 8'hff)
      else begin
        $write("");
        tmp = tmp + 10;
      end
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_stop (
  input logic clk,
  input logic en1,
  input logic en2,
  input logic [7:0] a,
  input logic [7:0] b,
  output logic [7:0] out1,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // The first assertion's default failure action stops; when stopping is not fatal the
  // stop may run a flush callback that turns assertions off before the second assertion.
  always @(posedge clk) begin
    int tmp;
    tmp = fail_cnt;
    if (en1) begin
      out1 <= a;
      assert (a != 8'hff);
      tmp = tmp + 1;
    end
    if (en2) begin
      assert (b != 8'hff)
      else tmp = tmp + 10;
    end
    fail_cnt <= tmp;
  end
endmodule

module sub_cb_bq (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  int bq[$:1];
  initial fail_cnt = 0;

  // Overflowing a bounded queue warns, which may run a flush callback that turns
  // assertions off.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else begin
        $write("");
        tmp = tmp + 1;
      end
      bq.push_back(1);
      bq.push_back(2);
      bq.push_back(3);
      assert (b != 8'hff)
      else begin
        $write("");
        tmp = tmp + 10;
      end
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_dpi (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // A DPI import between the assertions turns assertions off
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else begin
        $write("");
        tmp = tmp + 1;
      end
      dpi_disable_asserts();
      assert (b != 8'hff)
      else begin
        $write("");
        tmp = tmp + 10;
      end
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_display (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // A $display between the assertions may run a user print hook, or with --autoflush a
  // flush callback, that turns assertions off.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else tmp = tmp + 1;
      // Depending on tmp keeps the $display between the assertions
      if (tmp >= 0) $display("cb_disp");
      assert (b != 8'hff)
      else tmp = tmp + 10;
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_cold_disp (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // A $display in the first failure action may run a user print hook that turns failure
  // actions off; the second assertion's failure action must then be skipped.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else begin
        $display("cb_cold_disp");
        tmp = tmp + 1;
      end
      assert (b != 8'hff)
      else tmp = tmp + 10;
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_bq_assign (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int bq_size,
  output int fail_cnt
);
  int bq[$:1];
  int uq[$];
  initial begin
    fail_cnt = 0;
    uq = '{1, 2, 3};
  end

  // Assigning a larger queue to a bounded queue warns, which may run a flush callback
  // that turns assertions off.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else begin
        $write("");
        tmp = tmp + 1;
      end
      // Depending on tmp keeps the assignment between the assertions
      if (tmp >= 0) bq = uq;
      assert (b != 8'hff)
      else begin
        $write("");
        tmp = tmp + 10;
      end
      bq_size <= bq.size();
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_bq_nested (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int outer_size,
  output int fail_cnt
);
  typedef int bounded_t[$:1];
  bounded_t outer[$];
  int uq[$];
  initial begin
    fail_cnt = 0;
    uq = '{1, 2, 3};
  end

  // Building a queue of bounded queues from a larger queue applies the element bound, which
  // warns and may run a flush callback that turns assertions off.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else begin
        $write("");
        tmp = tmp + 1;
      end
      // Depending on tmp keeps the assignment between the assertions
      if (tmp >= 0) outer = '{uq};
      assert (b != 8'hff)
      else begin
        $write("");
        tmp = tmp + 10;
      end
      outer_size <= outer.size();
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_stop_failoff (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // A $stop in the first failure action may run a flush callback that turns failure
  // actions off; the second assertion's failure action must then be skipped.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else begin
        tmp = tmp + 1;
        $stop;  // The $stop is under test (stopping is not fatal here)
      end
      assert (b != 8'hff)
      else tmp = tmp + 10;
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_stop_multi (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // Only the second failure action's $stop turns failure actions off, so the first two
  // failure actions run and the third is skipped.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else begin
        tmp = tmp + 1;
        $stop;  // The $stop is under test (stopping is not fatal here)
      end
      assert (b != 8'hff)
      else begin
        tmp = tmp + 10;
        $stop;  // The $stop is under test (stopping is not fatal here)
      end
      assert ((a & b) != 8'hff)
      else tmp = tmp + 100;
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_time (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output logic [63:0] t,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // $time may call the user's sc_time_stamp(), which turns assertions off.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else tmp = tmp + 1;
      // Depending on tmp keeps $time between the assertions
      if (tmp >= 0) t <= $time;
      assert (b != 8'hff)
      else tmp = tmp + 10;
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_realtime (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int rt,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // $realtime may call the user's sc_time_stamp(), which turns assertions off.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else tmp = tmp + 1;
      // Depending on tmp keeps $realtime between the assertions
      if (tmp >= 0) rt <= $rtoi($realtime);
      assert (b != 8'hff)
      else tmp = tmp + 10;
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_hot_disp (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  int fd = 0;
  initial fail_cnt = 0;

  // A $display on the normal path between the assertions (not in a failure action) may
  // run a user print hook, or with --autoflush a flush callback, that turns assertions
  // off. Depending on tmp keeps it between the assertions.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else tmp = tmp + 1;
      if (tmp >= 0) $display("cb_hot_disp");
      else $fclose(fd);
      assert (b != 8'hff)
      else tmp = tmp + 10;
      fail_cnt <= tmp;
    end
    else begin
      $fclose(fd);
    end
  end
endmodule

module sub_cb_hot_stop (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  int fd = 0;
  initial fail_cnt = 0;

  // As sub_cb_hot_disp, with a $stop whose flush callback turns assertions off
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else tmp = tmp + 1;
      if (tmp >= 0) $stop;  // The $stop is under test (stopping is not fatal here)
      else $fclose(fd);
      assert (b != 8'hff)
      else tmp = tmp + 10;
      fail_cnt <= tmp;
    end
    else begin
      $fclose(fd);
    end
  end
endmodule

module sub_cb_loop (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // In a loop with a run-time bound, the $stop in the first iteration's failure action
  // turns failure actions off, so later iterations skip both failure actions.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      for (int i = 0; i < int'(b[1:0]); ++i) begin
        assert (b != 8'hff)
        else tmp = tmp + 10;
        tmp = tmp + 100;
        assert (a != 8'hff)
        else begin
          tmp = tmp + 1;
          $stop;  // The $stop is under test (stopping is not fatal here)
        end
      end
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_prune (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // The $stop in the second assumption's failure action turns failure actions off, so the
  // assertion after it skips its failure action. No assumption follows the $stop.
  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assume (a != 8'hff)
      else tmp = tmp + 1;
      assert (a != 8'hff)
      else tmp = tmp + 10;
      assume (b != 8'hff)
      else begin
        tmp = tmp + 100;
        $stop;  // The $stop is under test (stopping is not fatal here)
      end
      assert (b != 8'hff)
      else tmp = tmp + 1000;
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_cb_exprstmt (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output logic [7:0] probe_a,
  output logic [7:0] probe_b
);
  typedef struct {
    logic [7:0] p0;
    logic [7:0] p1;
    logic [95:0] w;
  } res_t;
  bit stopped = 0;
  // Bit 0: the failure action ran; bit 1: the $stop in trip() had already run
  function automatic logic [7:0] probe(logic [7:0] v);
    probe = 8'd0;
    probe[1] = stopped;
    assert (v != 8'hff)
    else probe[0] = 1'b1;
  endfunction
  function automatic logic [31:0] trip(logic [7:0] v);
    trip = 32'd5;
    if (v == 8'hff) begin
      stopped = 1;
      $stop;  // The $stop is under test (stopping is not fatal here)
    end
  endfunction

  // The operands of the assignment may be evaluated in any order. The $stop in trip() turns
  // assertions off, so a probe evaluated after it must skip its failure action.
  always @(posedge clk) begin
    if (en) begin
      res_t result;
      logic [63:0] pad;
      pad = {56'd0, a};
      result = '{probe(a), probe(b), {pad, trip(b)}};
      probe_a <= result.p0;
      probe_b <= result.p1;
    end
  end
endmodule

module sub_cb_merge (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  typedef struct {
    logic [7:0] p0;
    logic [7:0] p1;
  } pair_t;
  int fired = 0;
  function automatic logic [7:0] probe(logic [7:0] v);
    probe = v;
    assert (v != 8'hff)
    else fired = fired + 1;
  endfunction

  // The $stop turns assertions off, so the assertions evaluated in the arguments of the
  // $display right after it skip their failure actions.
  always @(posedge clk) begin
    if (en) begin
      assume (a != 8'hff)
      else begin
        $stop;  // The $stop is under test (stopping is not fatal here)
        $display("%p", pair_t'{probe(a), probe(b)});
      end
      fail_cnt <= fired;
    end
  end
endmodule

module sub_cb_merge_time (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  input logic [7:0] b,
  output int fail_cnt
);
  typedef struct {
    logic [7:0] p0;
    logic [7:0] p1;
  } pair_t;
  int fired = 0;
  function automatic logic [7:0] probe(logic [7:0] v);
    probe = 8'($time);
    assert (v != 8'hff)
    else fired = fired + 1;
  endfunction

  // The $stop turns assertions off, then $time in the $display arguments turns them on again,
  // so the assertions evaluated after it run their failure actions.
  always @(posedge clk) begin
    if (en) begin
      assume (a != 8'hff)
      else begin
        $stop;  // The $stop is under test (stopping is not fatal here)
        $display("%p", pair_t'{probe(a), probe(b)});
      end
      fail_cnt <= fired;
    end
  end
endmodule

module t (
  input logic clk,
  input logic [4:0] mode,
  input logic en2,
  input logic [7:0] a,
  input logic [7:0] b,
  output logic [7:0] out_stop,
  output int fail_fflush,
  output int fail_stop,
  output int fail_bq,
  output int fail_dpi,
  output int fail_disp,
  output int fail_cold_disp,
  output int bq_assign_size,
  output int fail_bq_assign,
  output int fail_failoff,
  output int fail_multi,
  output logic [63:0] time_t,
  output int fail_time,
  output int realtime_rt,
  output int fail_realtime,
  output int fail_hot_disp,
  output int fail_hot_stop,
  output int fail_loop,
  output int fail_prune,
  output logic [7:0] exprstmt_a,
  output logic [7:0] exprstmt_b,
  output int fail_merge,
  output int fail_merge_time,
  output int bq_nested_size,
  output int fail_bq_nested
);
  sub_cb_fflush u_fflush (
    .clk(clk),
    .en(mode == 5'd1),
    .a(a),
    .b(b),
    .fail_cnt(fail_fflush)
  );
  sub_cb_stop u_stop (
    .clk(clk),
    .en1(mode == 5'd2),
    .en2(en2),
    .a(a),
    .b(b),
    .out1(out_stop),
    .fail_cnt(fail_stop)
  );
  sub_cb_bq u_bq (
    .clk(clk),
    .en(mode == 5'd3),
    .a(a),
    .b(b),
    .fail_cnt(fail_bq)
  );
  sub_cb_dpi u_dpi (
    .clk(clk),
    .en(mode == 5'd4),
    .a(a),
    .b(b),
    .fail_cnt(fail_dpi)
  );
  sub_cb_display u_disp (
    .clk(clk),
    .en(mode == 5'd5),
    .a(a),
    .b(b),
    .fail_cnt(fail_disp)
  );
  sub_cb_cold_disp u_cold_disp (
    .clk(clk),
    .en(mode == 5'd6),
    .a(a),
    .b(b),
    .fail_cnt(fail_cold_disp)
  );
  sub_cb_bq_assign u_bq_assign (
    .clk(clk),
    .en(mode == 5'd7),
    .a(a),
    .b(b),
    .bq_size(bq_assign_size),
    .fail_cnt(fail_bq_assign)
  );
  sub_cb_stop_failoff u_failoff (
    .clk(clk),
    .en(mode == 5'd8),
    .a(a),
    .b(b),
    .fail_cnt(fail_failoff)
  );
  sub_cb_stop_multi u_multi (
    .clk(clk),
    .en(mode == 5'd9),
    .a(a),
    .b(b),
    .fail_cnt(fail_multi)
  );
  sub_cb_time u_time (
    .clk(clk),
    .en(mode == 5'd10),
    .a(a),
    .b(b),
    .t(time_t),
    .fail_cnt(fail_time)
  );
  sub_cb_realtime u_realtime (
    .clk(clk),
    .en(mode == 5'd11),
    .a(a),
    .b(b),
    .rt(realtime_rt),
    .fail_cnt(fail_realtime)
  );
  sub_cb_hot_disp u_hot_disp (
    .clk(clk),
    .en(mode == 5'd12),
    .a(a),
    .b(b),
    .fail_cnt(fail_hot_disp)
  );
  sub_cb_hot_stop u_hot_stop (
    .clk(clk),
    .en(mode == 5'd13),
    .a(a),
    .b(b),
    .fail_cnt(fail_hot_stop)
  );
  sub_cb_loop u_loop (
    .clk(clk),
    .en(mode == 5'd14),
    .a(a),
    .b(b),
    .fail_cnt(fail_loop)
  );
  sub_cb_prune u_prune (
    .clk(clk),
    .en(mode == 5'd15),
    .a(a),
    .b(b),
    .fail_cnt(fail_prune)
  );
  sub_cb_exprstmt u_exprstmt (
    .clk(clk),
    .en(mode == 5'd16),
    .a(a),
    .b(b),
    .probe_a(exprstmt_a),
    .probe_b(exprstmt_b)
  );
  sub_cb_merge u_merge (
    .clk(clk),
    .en(mode == 5'd17),
    .a(a),
    .b(b),
    .fail_cnt(fail_merge)
  );
  sub_cb_merge_time u_merge_time (
    .clk(clk),
    .en(mode == 5'd18),
    .a(a),
    .b(b),
    .fail_cnt(fail_merge_time)
  );
  sub_cb_bq_nested u_bq_nested (
    .clk(clk),
    .en(mode == 5'd19),
    .a(a),
    .b(b),
    .outer_size(bq_nested_size),
    .fail_cnt(fail_bq_nested)
  );
endmodule
