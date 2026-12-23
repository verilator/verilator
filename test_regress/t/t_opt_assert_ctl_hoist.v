// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module sub_hoist (
  input logic clk,
  input logic en1,
  input logic en2,
  input logic en3,
  input logic [7:0] a,
  input logic [7:0] b,
  output logic [7:0] out1,
  output logic [7:0] out2,
  output logic [7:0] out3,
  output int pass_cnt,
  output int fail_cnt
);
  initial begin
    pass_cnt = 0;
    fail_cnt = 0;
  end

  // Multiple immediate assertions with both pass and fail actions separated by
  // state updates; pass/fail counts must reflect active assertion control on
  // each cycle.
  always @(posedge clk) begin
    int p;
    int f;
    p = pass_cnt;
    f = fail_cnt;
    if (en1) begin
      out1 <= a;
      assert (a != 8'hff) p = p + 1;
      else f = f + 1;
    end
    if (en2) begin
      out2 <= b;
      assert (b != 8'hff) p = p + 10;
      else f = f + 10;
    end
    if (en3) begin
      out3 <= a + b;
      assert ((a + b) != 8'hff) p = p + 100;
      else f = f + 100;
    end
    pass_cnt <= p;
    fail_cnt <= f;
  end
endmodule

module sub_hoist_nested (
  input logic clk,
  input logic gate,
  input logic en1,
  input logic en2,
  input logic [7:0] a,
  output logic [7:0] out_a,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // Assertions under a common conditional guard must reflect active assertion
  // control whenever the guard is true.
  always @(posedge clk) begin
    if (gate) begin
      int f;
      f = fail_cnt;
      if (en1) begin
        out_a <= a;
        assert (a != 8'hfe)
        else f = f + 1;
      end
      if (en2) begin
        assert (a != 8'hfd)
        else f = f + 10;
      end
      fail_cnt <= f;
    end
  end
endmodule

module sub_no_hoist_ctl (
  input logic clk,
  input logic toggle,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // Inline $assertoff must suppress only the subsequent assertion in the same
  // block, while the preceding assertion still runs.
  always @(posedge clk) begin
    if (toggle) begin
      int tmp;
      tmp = fail_cnt;
      assert (1'b0)
      else begin
        $write("");
        tmp = tmp + 1;
      end
      $assertoff;
      assert (1'b0)
      else begin
        $write("");
        tmp = tmp + 100;
      end
      $asserton;
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_no_hoist_call (
  input logic clk,
  input logic toggle,
  output int fail_cnt
);
  initial fail_cnt = 0;

  task automatic disable_asserts();
    /*verilator no_inline_task*/
    $assertoff;
  endtask

  task automatic enable_asserts();
    /*verilator no_inline_task*/
    $asserton;
  endtask

  // A non-inlined task call that toggles assertion control must take effect
  // before the following assertion executes.
  always @(posedge clk) begin
    if (toggle) begin
      int tmp;
      tmp = fail_cnt;
      assert (1'b0)
      else tmp = tmp + 1;
      disable_asserts();
      assert (1'b0)
      else tmp = tmp + 100;
      enable_asserts();
      fail_cnt <= tmp;
    end
  end
endmodule

module sub_no_hoist_fflush (
  input logic clk,
  input logic toggle,
  output int fail_cnt
);
  initial fail_cnt = 0;

  // $fflush may run flush callbacks that change assertion control between
  // assertions in the same block.
  always @(posedge clk) begin
    if (toggle) begin
      int tmp;
      tmp = fail_cnt;
      assert (1'b0)
      else begin
        $write("");
        tmp = tmp + 1;
      end
      $fflush;
      assert (1'b0)
      else begin
        $write("");
        tmp = tmp + 10;
      end
      fail_cnt <= tmp;
    end
  end
endmodule

// Assertion kill between cycles must abort an in-progress multi-cycle attempt
module sub_hoist_kill (
  input logic clk,
  input logic ka,
  input logic kb,
  output int fail_cnt
);
  initial fail_cnt = 0;

  assert property (@(posedge clk) ka |-> ##2 kb)
  else fail_cnt = fail_cnt + 1;
  assert property (@(posedge clk) kb |-> ##2 ka)
  else fail_cnt = fail_cnt + 10;
endmodule

// An antecedent that folds to true leaves only the assertion-enable check, with a
// four-state type, next to ordinary properties; all must still be checked
module sub_hoist_fold (
  input logic clk,
  input logic a,
  input logic b,
  input logic c,
  output int fail_cnt
);
  initial fail_cnt = 0;

  assert property (@(posedge clk) (a || 1'b1) |-> ##2 c)
  else fail_cnt = fail_cnt + 1;
  assert property (@(posedge clk) a |-> ##2 b)
  else fail_cnt = fail_cnt + 10;
endmodule

// Each KIND places a construct between two failing assertions; both must fail. KIND 0
// holds constructs that cannot change assertion control. Every other KIND holds a
// construct that might run other code (user code, other processes or runtime callbacks),
// so the assertions share no assertion-control query. Constructs are under a false
// condition.
module sub_construct #(
  parameter int KIND = 0
) (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  output int fail_cnt
);
  logic [7:0] mem[2];
  string str;
  byte bq[$];
  int uq[$];
  int found[$];
  int v;
  int fd;
  initial fail_cnt = 0;

  function automatic bit with_display(int x);
    assert (x != 255)
    else $display("with_display");
    return x > 3;
  endfunction

  function automatic bit with_assert(int x);
    assert (x != 255)
    else v = v + 1;
    return x > 3;
  endfunction

  function automatic bit with_stop(int x);
    assert (x != 255)
    else $stop;  // The $stop is the construct under test, never reached
    return x > 3;
  endfunction

  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else tmp = tmp + 1;
      if (tmp == 99) begin
        case (KIND)
          1: $printtimescale;
          2: $dumpvars;
          3: $stacktrace;
          4: if ($test$plusargs("never")) tmp = tmp + 2;
          5: if ($value$plusargs("never=%d", v)) tmp = tmp + v;
          6: str = {>>{bq}};
          7: $finish;
          8: $system("true");
          9: tmp = tmp + $system("true");
          10: $readmemh("never.mem", mem);
`ifdef VERILATOR
          11: $c("/* user statement */");
          12: tmp = tmp + $c32("0");
`endif
          13: begin
            fork
              $finish;
            join
          end
          14: tmp = tmp + $coverage_control(1, 2, 3, $root);
          15: found = uq.find(x) with (with_display(x));
          16: found = uq.find(x) with (with_stop(x));
          17: uq.push_back(v);
          18: tmp = tmp + $sscanf(str, "%d", v);
          19: tmp = tmp + $fscanf(fd, "%d", v);
          default: begin
            str = string'(a);
            found = uq.find(x) with (with_assert(x));
            if (a[0]) tmp = tmp + uq.size();
            else str = "even";
          end
        endcase
      end
      assert (a == 8'h00)
      else tmp = tmp + 10;
      fail_cnt <= tmp + found.size() + str.len();
    end
  end
endmodule

// As sub_construct, with a $past read through a function between the assertions.
module sub_construct_past (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  output int fail_cnt
);
  initial fail_cnt = 0;

  default clocking @(posedge clk);
  endclocking

  function automatic int past_a();
    return int'($past(a));
  endfunction

  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else tmp = tmp + 1;
      if (tmp == 99) tmp = tmp + past_a();
      assert (a == 8'h00)
      else tmp = tmp + 10;
      fail_cnt <= tmp;
    end
  end
endmodule

// As sub_construct, with a copy of an unpacked struct holding a bounded queue between the
// assertions. Copying it may warn about the bound, which may run runtime callbacks.
module sub_construct_bq_struct (
  input logic clk,
  input logic en,
  input logic [7:0] a,
  output int fail_cnt
);
  typedef struct {
    int n;
    int q[$:1];
  } bq_struct_t;
  bq_struct_t sa[2];
  initial begin
    fail_cnt = 0;
    sa[0].n = 0;
    sa[1].n = 0;
  end

  always @(posedge clk) begin
    if (en) begin
      int tmp;
      tmp = fail_cnt;
      assert (a != 8'hff)
      else tmp = tmp + 1;
      if (tmp == 99) sa[a[0]] = sa[!a[0]];
      assert (a == 8'h00)
      else tmp = tmp + 10;
      fail_cnt <= tmp + sa[a[0]].n;
    end
  end
endmodule

module t (
  input clk
);
  int cyc = 0;
  logic en1, en2, en3, gate;
  logic [7:0] a, b, out1, out2, out3, out_nested;
  logic toggle_ctl = 1'b0;
  logic toggle_call = 1'b0;
  logic toggle_fflush = 1'b0;
  int pass_hoist, fail_hoist, fail_nested, fail_ctl, fail_call, fail_fflush;
  int fail_construct[20];
  int fail_construct_past;
  int fail_construct_bq_struct;
  int fail_kill;
  int fail_fold;

  always_comb begin
    en1 = (cyc >= 1 && cyc <= 5);
    en2 = (cyc >= 2 && cyc <= 5);
    en3 = (cyc >= 3 && cyc <= 5);
    gate = (cyc == 6);
    case (cyc)
      1: begin
        a = 8'h01;
        b = 8'h02;
      end
      2: begin
        a = 8'hff;
        b = 8'h02;
      end
      3: begin
        a = 8'h03;
        b = 8'hff;
      end
      4: begin
        a = 8'hff;
        b = 8'hff;
      end
      5: begin
        a = 8'h80;
        b = 8'h7f;
      end
      6: begin
        a = 8'hfe;
        b = 8'h00;
      end
      9: begin
        a = 8'hff;
        b = 8'h01;
      end
      default: begin
        a = 8'h01;
        b = 8'h01;
      end
    endcase
  end

  sub_hoist u_hoist (
    .clk(clk),
    .en1(en1),
    .en2(en2),
    .en3(en3),
    .a(a),
    .b(b),
    .out1(out1),
    .out2(out2),
    .out3(out3),
    .pass_cnt(pass_hoist),
    .fail_cnt(fail_hoist)
  );
  sub_hoist_nested u_hoist_nested (
    .clk(clk),
    .gate(gate),
    .en1(cyc[1]),
    .en2(cyc[2]),
    .a(a),
    .out_a(out_nested),
    .fail_cnt(fail_nested)
  );
  sub_no_hoist_ctl u_no_hoist_ctl (
    .clk(clk),
    .toggle(toggle_ctl),
    .fail_cnt(fail_ctl)
  );
  sub_no_hoist_call u_no_hoist_call (
    .clk(clk),
    .toggle(toggle_call),
    .fail_cnt(fail_call)
  );
  sub_no_hoist_fflush u_no_hoist_fflush (
    .clk(clk),
    .toggle(toggle_fflush),
    .fail_cnt(fail_fflush)
  );

  for (genvar k = 0; k < 20; ++k) begin : g_construct
    sub_construct #(
      .KIND(k)
    ) u_construct (
      .clk(clk),
      .en(cyc == 9),
      .a(a),
      .fail_cnt(fail_construct[k])
    );
  end
  sub_construct_past u_construct_past (
    .clk(clk),
    .en(cyc == 9),
    .a(a),
    .fail_cnt(fail_construct_past)
  );
  sub_construct_bq_struct u_construct_bq_struct (
    .clk(clk),
    .en(cyc == 9),
    .a(a),
    .fail_cnt(fail_construct_bq_struct)
  );

  // Attempts start at cyc 1 (fails at cyc 3) and cyc 6 (killed before cyc 8)
  sub_hoist_kill u_hoist_kill (
    .clk(clk),
    .ka(cyc == 1 || cyc == 6),
    .kb(1'b0),
    .fail_cnt(fail_kill)
  );

  // Only the cyc 1 attempt of the second property fails (at cyc 3)
  sub_hoist_fold u_hoist_fold (
    .clk(clk),
    .a(cyc == 1),
    .b(1'b0),
    .c(cyc < 100),
    .fail_cnt(fail_fold)
  );

  // Separate process toggles assertion control between clock edges so cyc 4
  // runs with assertions disabled and cyc 5 runs with assertions re-enabled.
  // Between cyc 6 and 7 it kills in-progress attempts, leaving assertions enabled.
  always @(negedge clk) begin
    if (cyc == 4) $assertoff;
    else if (cyc == 5) $asserton;
    else if (cyc == 7) begin
      $assertkill;
      $asserton;
    end
  end

  always_ff @(posedge clk) begin
    cyc <= cyc + 1;
    toggle_ctl <= (cyc == 6);
    toggle_call <= (cyc == 7);
    toggle_fflush <= (cyc == 8);
    if (cyc == 10) begin
      `checkd(out1, 8'h80);
      `checkd(out2, 8'h7f);
      `checkd(out3, 8'hff);
      `checkd(pass_hoist, 123);
      `checkd(fail_hoist, 111);
      `checkd(fail_nested, 1);
      `checkd(fail_ctl, 1);
      `checkd(fail_call, 1);
      `checkd(fail_fflush, 11);
      for (int k = 0; k < 20; ++k) begin
        `checkd(fail_construct[k], 11);
      end
      `checkd(fail_construct_past, 11);
      `checkd(fail_construct_bq_struct, 11);
      `checkd(fail_kill, 1);
      `checkd(fail_fold, 10);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
