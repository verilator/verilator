// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

module test_module;
  class test_class;
    bit stop_tasks;

    function new();
      stop_tasks = 0;

      fork
        while (!stop_tasks) begin
          bit x;
          x = !x;
          assert (x inside {0, 1});
          #1;
        end

      join_none

      fork
        while (!stop_tasks) begin : named_block
          test_task();
        end
      join_none
    endfunction

    task test_task();
      bit x;
      x = !x;
      assert (x inside {0, 1});
      #1;
    endtask

    task stop();
      stop_tasks = 1;
    endtask
  endclass

  test_class test;

  initial begin
    test = new();
    #2;
    test.stop();
  end
endmodule

module t;
  test_module a();
  test_module b();

  initial begin
    #3;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
