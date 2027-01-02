// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// An always @* containing statements other than assignments still follows
// the values it reads.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  logic [6:0] a = 7'd5;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    a <= a + 7'd13;
    if (cyc == 20) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // Test: system tasks, not executed
  int fd = 0;
  logic [7:0] mem[4];
  logic [6:0] o_tasks;
  always @* begin
    if (cyc < 0) begin
      $asserton;
      $dumpoff;
      $fclose(fd);
      $fflush(fd);
      $printtimescale;
      $readmemh("t/t_sys_readmem_h.mem", mem);
      $stacktrace;
      $system("true");
      $timeformat(-9, 0, " ns", 5);
`ifdef VERILATOR
      $c("");
`endif
    end else begin
      foreach (mem[i]) mem[i] = '0;
    end
    o_tasks = ~a;
  end
  always @(posedge clk) `checkh(o_tasks, ~a);

  // Test: process control
  logic [6:0] o_proc;
  always @* begin
    disable fork;
    o_proc = ~a;
  end
  always @(posedge clk) `checkh(o_proc, ~a);

  // Test: deferred assertion
  logic [6:0] o_defer;
  always @* begin
    assert #0 (cyc >= 0);
    o_defer = ~a;
  end
  always @(posedge clk) `checkh(o_defer, ~a);

  // Test: containers replaced whole before they are read
  int aa[int];
  int d[];
  logic [6:0] o_cont;
  always @* begin
    aa.delete();
    aa[1] = 32'(a);
    d = new[1];
    d[0] = aa[1];
    d = new[2] (d);
    o_cont = 7'(d[0]);
  end
  always @(posedge clk) `checkh(o_cont, a);
endmodule
