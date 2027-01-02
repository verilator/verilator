// DESCRIPTION: Verilator: Select an interface instance array through a virtual interface
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// Selecting an element of a nested interface instance array through a virtual
// interface must follow both the declared array indices and the current handle.
// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0d exp=%0d\n", `__FILE__, `__LINE__, (gotv), (expv)); `stop; end while (0);
// verilog_format: on
interface child_if;
  int value;
  function automatic void bump(int amount);
    value += amount;
  endfunction
endinterface

interface middle_if #(parameter HIGH = 1);
  child_if leaves[HIGH:1] ();
  child_if branches[2:1] ();
endinterface

interface parent_if #(parameter HIGH = 2, LOW = 1);
  child_if children[HIGH:LOW] ();
  child_if ascending[-2:0] ();
  child_if grid[3:2][-1:0] ();
  // Only the specialization contains leaves[2].
  middle_if #(2) middle ();
  middle_if #(2) branches[1:0] ();
  int data[2:1];
  string str;
  typedef struct packed {
    int value;
  } entry_t;
  entry_t queue[$];
  entry_t bounded[$:1];
  entry_t assoc[int];
  entry_t dyn[];
  entry_t any_index[*];
endinterface

typedef virtual parent_if parent_vif;

class holder;
  parent_vif vif;
endclass

module t;
  parent_if a ();
  parent_if b ();
  virtual parent_if vif;

  parent_if #(4, 3) specialized ();
  virtual parent_if #(4, 3) specialized_vif;

  initial begin
    localparam INDEX = 1;
    virtual child_if child;
    parent_vif handles[2];
    automatic holder owner = new;
    a.children[1].value = 11;
    a.children[2].value = 12;
    vif = a;
    `checkd(vif.children[1].value, 11)
    `checkd(vif.children[2].value, 12)

    vif.str = "hello";
    vif.queue.push_back('{value: 1});
    vif.bounded.push_back('{value: 2});
    a.assoc[7].value = 3;
    vif.dyn = new[1];
    vif.dyn[0].value = 4;
    a.any_index[7].value = 5;
    `checkd(vif.str == "hello", 1)
    `checkd(vif.queue[0].value, 1)
    `checkd(vif.bounded[0].value, 2)
    `checkd(vif.assoc[7].value, 3)
    `checkd(vif.dyn[0].value, 4)
    `checkd(vif.any_index[7].value, 5)

    for (int iteration = 0; iteration < 4; ++iteration) begin
      if ((iteration & 1) != 0) vif = b;
      else vif = a;
      vif.children[INDEX].value = 11 + iteration;
      vif.children[INDEX + 1].value = 31 + iteration;
      vif.children[INDEX].bump(2);
      child = vif.children[INDEX];
      child.bump(3);
      `checkd(child.value, 16 + iteration)
      if ((iteration & 1) != 0) begin
        `checkd(b.children[1].value, 16 + iteration)
        `checkd(b.children[2].value, 31 + iteration)
      end else begin
        `checkd(a.children[1].value, 16 + iteration)
        `checkd(a.children[2].value, 31 + iteration)
      end
      vif.ascending[-2].value = 41 + iteration;
      vif.ascending[0].value = 42 + iteration;
      vif.grid[3][-1].value = 51 + iteration;
      vif.grid[2][0].value = 52 + iteration;
      vif.middle.leaves[2].value = 61 + iteration;
      vif.branches[1].branches[2].value = 71 + iteration;
      vif.branches[0].branches[1].value = 81 + iteration;
      `checkd(vif.ascending[-2].value, 41 + iteration)
      `checkd(vif.ascending[0].value, 42 + iteration)
      `checkd(vif.grid[3][-1].value, 51 + iteration)
      `checkd(vif.grid[2][0].value, 52 + iteration)
      `checkd(vif.middle.leaves[2].value, 61 + iteration)
      `checkd(vif.branches[1].branches[2].value, 71 + iteration)
      `checkd(vif.branches[0].branches[1].value, 81 + iteration)
      vif.data[1 + (iteration & 1)] = iteration;
      `checkd(vif.data[1 + (iteration & 1)], iteration)
    end
    owner.vif = a;
    owner.vif.children[2].value = 71;
    `checkd(a.children[2].value, 71)
    `checkd(owner.vif.children[2].value, 71)
    vif = a;
    child = vif.children[1];
    vif = b;
    child.value = 81;
    `checkd(a.children[1].value, 81)
    `checkd(b.children[1].value, 19)
    handles[0] = a;
    handles[1] = b;
    for (int iteration = 0; iteration < 2; ++iteration) begin
      handles[iteration].children[1].value = 101 + iteration;
      `checkd(handles[iteration].children[1].value, 101 + iteration)
    end
    `checkd(a.children[1].value, 101)
    `checkd(b.children[1].value, 102)

    begin
      parent_vif queue[$];
      parent_vif bounded_queue[$:3];
      parent_vif dynamic[];
      parent_vif by_name[string];
      parent_vif by_int[int];
      parent_vif any_index[*];
      queue.push_back(a);
      bounded_queue.push_back(b);
      dynamic = new[1];
      dynamic[0] = a;
      by_name["b"] = b;
      by_int[5] = a;
      any_index[7] = b;
      queue[0].children[1].value = 111;
      bounded_queue[0].children[1].value = 112;
      dynamic[0].children[2].value = 113;
      by_name["b"].children[2].value = 114;
      by_int[5].grid[3][-1].value = 115;
      any_index[7].middle.leaves[2].value = 116;
      `checkd(a.children[1].value, 111)
      `checkd(b.children[1].value, 112)
      `checkd(a.children[2].value, 113)
      `checkd(b.children[2].value, 114)
      `checkd(a.grid[3][-1].value, 115)
      `checkd(b.middle.leaves[2].value, 116)
    end

    specialized_vif = specialized;
    specialized_vif.children[3].value = 91;
    specialized_vif.children[4].value = 92;
    `checkd(specialized.children[3].value, 91)
    `checkd(specialized.children[4].value, 92)
    `checkd(specialized_vif.children[3].value, 91)
    `checkd(specialized_vif.children[4].value, 92)
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
