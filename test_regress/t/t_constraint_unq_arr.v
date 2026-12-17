// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// Based on t_constraint_unsup_unq_arr.v
// Every element of each unique-constrained container differs from every other.

class Subclass;
  rand int sub_arr[];
endclass

class C extends Subclass;
  rand int arr[];

  function new();
    arr = new[10];
    sub_arr = new[10];
  endfunction

  function void check_unique();
    // dynamic array inside class
    for (int i = 0; i < $size(arr); i++) begin
      for (int j = i + 1; j < $size(arr); j++) begin
        if (arr[i] == arr[j]) begin
          $error("UNIQUENESS VIOLATION: arr[%0d] == arr[%0d] == 0x%h", i, j, arr[i]);
        end
      end
    end
    // dynamic array inside base class
    for (int i = 0; i < $size(sub_arr); i++) begin
      for (int j = i + 1; j < $size(sub_arr); j++) begin
        if (sub_arr[i] == sub_arr[j]) begin
          $error("UNIQUENESS VIOLATION: arr[%0d] == arr[%0d] == 0x%h", i, j, arr[i]);
        end
      end
    end
  endfunction

  constraint c {
    unique {arr};
    unique {sub_arr};
  }
endclass

module t;
  class UniqueMultipleArray;
    rand bit [15:0] arr[4];
    rand bit [15:0] darr[];
    rand bit [15:0] queue[$];
    rand bit [15:0] queue_c[$:3];
    rand bit [15:0] assoc[int];
    rand bit [3:0] multiarr0[4], multiarr1[4];

    constraint c {
      unique {arr};
      unique {darr};
      unique {queue};
      unique {queue_c};
      unique {assoc};
      unique {multiarr0, multiarr1};
    }

    function new;
      darr = new[4];
      queue = {0, 0, 0, 0};
      queue_c = {0, 0, 0, 0};
      assoc = '{0: 0, 1: 0, 3: 0, 5: 0};
    endfunction

    function void check_unique();
      // static array
      for (int i = 0; i < $size(arr); i++) begin
        for (int j = i + 1; j < $size(arr); j++) begin
          if (arr[i] == arr[j]) begin
            $error("UNIQUENESS VIOLATION: arr[%0d] == arr[%0d] == 0x%h", i, j, arr[i]);
          end
        end
      end
      // dynamic array
      for (int i = 0; i < darr.size(); i++) begin
        for (int j = i + 1; j < darr.size(); j++) begin
          if (darr[i] == darr[j]) begin
            $error("UNIQUENESS VIOLATION: darr[%0d] == darr[%0d] == 0x%h", i, j, darr[i]);
          end
        end
      end
      // queue
      for (int i = 0; i < queue.size(); i++) begin
        for (int j = i + 1; j < queue.size(); j++) begin
          if (queue[i] == queue[j]) begin
            $error("UNIQUENESS VIOLATION: queue[%0d] == queue[%0d] == 0x%h", i, j, queue[i]);
          end
        end
      end
      // queue_c
      for (int i = 0; i < queue_c.size(); i++) begin
        for (int j = i + 1; j < queue_c.size(); j++) begin
          if (queue_c[i] == queue_c[j]) begin
            $error("UNIQUENESS VIOLATION: queue_c[%0d] == queue_c[%0d] == 0x%h", i, j, queue_c[i]);
          end
        end
      end
      // assoc array
      foreach (assoc[i]) begin
        foreach (assoc[j]) begin
          if (i == j) begin
            continue;
          end
          if (assoc[i] == assoc[j]) begin
            $error("UNIQUENESS VIOLATION: assoc[%0d] == assoc[%0d] == 0x%h", i, j, assoc[i]);
          end
        end
      end
      // multiple arrays
      foreach (multiarr0[i]) begin
        foreach (multiarr0[j]) begin
          if (i == j) begin
            continue;
          end
          if (multiarr0[i] == multiarr0[j]) begin
            $error("UNIQUENESS VIOLATION: multiarr0[%0d] == multiarr0[%0d] == 0x%h", i, j,
                   multiarr0[i]);
          end
        end
      end
      foreach (multiarr1[i]) begin
        foreach (multiarr1[j]) begin
          if (i == j) begin
            continue;
          end
          if (multiarr1[i] == multiarr1[j]) begin
            $error("UNIQUENESS VIOLATION: multiarr1[%0d] == multiarr1[%0d] == 0x%h", i, j,
                   multiarr1[i]);
          end
        end
      end
      foreach (multiarr1[i]) begin
        foreach (multiarr0[j]) begin
          if (multiarr0[i] == multiarr1[j]) begin
            $error("UNIQUENESS VIOLATION: multiarr0[%0d] == multiarr1[%0d] == 0x%h", i, j,
                   multiarr0[i]);
          end
        end
      end
    endfunction

  endclass : UniqueMultipleArray

  class Large;
    rand bit [7:0] arr[128];

    constraint uniq {unique {arr};}
  endclass

  initial begin
    automatic C cc = new();
    automatic UniqueMultipleArray a = new();

    cc.randomize();
    a.randomize();

    repeat (20) cc.check_unique();
    repeat (20) a.check_unique();

    begin
      automatic Large at_limit = new;
      bit [255:0] seen;
      if (at_limit.randomize() != 1) $error("Failed to randomize Large");
      foreach (at_limit.arr[i]) begin
        if (seen[at_limit.arr[i]]) $error("Duplicate value in Large: %0d", at_limit.arr[i]);
        seen[at_limit.arr[i]] = 1'b1;
      end
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule : t
