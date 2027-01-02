// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 PlanV GmbH
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

`timescale 1ns / 1ps

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

interface INTF;
  logic x;
  logic y;
  logic z;
  logic [7:0] data;

  typedef struct packed {
    bit [64:0] value;
    bit flag;
  } entry_t;
  typedef int items_t[];
  string text;
  entry_t entries[$];
  items_t items;
  string names[$];
  real scales[];
  logic [2:0][4:0] packed2d;
  int pair[2];
  bit text_is_a;
  bit [64:0] front;
  int first_item;
  bit name_is_b;
  bit scale_is_half;
  logic [4:0] packed_top;
  int pair_sum;
  event wake;
  event wakes[2];
  always_comb text_is_a = (text == "a");
  always_comb front = entries.size() != 0 ? entries[0].value : '0;
  always_comb first_item = items.size() != 0 ? items[0] : -1;
  always_comb name_is_b = names.size() != 0 && names[0] == "b";
  always_comb scale_is_half = scales.size() != 0 && scales[0] == 0.5;
  always_comb packed_top = packed2d[2];
  always_comb pair_sum = pair[0] + pair[1];
endinterface

interface INTF_CHILD;
  logic [6:0] data;
endinterface

interface INTF_PARENT;
  INTF_CHILD child ();
endinterface

class Dummy;
  virtual INTF vif;
  function new(virtual INTF vif);
    this.vif = vif;
  endfunction
  task write_data(logic [7:0] d);
    vif.data = d;
  endtask
  function void send();
    ->vif.wake;
    ->vif.wakes[1];
  endfunction
endclass

module t_virtual_interface_member_trigger ();
  // === Part 1: logic trigger false loop test ===
  logic s1, s2, src_val;
  INTF intf_loop ();
  virtual INTF vif_loop;
  assign intf_loop.x = s1;
  assign intf_loop.y = src_val;
  assign intf_loop.z = !intf_loop.y;
  assign s2 = intf_loop.z;
  assign s1 = s2;

  // === Part 2: data transfer chain test ===
  logic [7:0] data;
  INTF intf_read ();
  INTF intf_write ();
  assign intf_read.data = data;
  assign data = intf_write.data;
  virtual INTF vif_read, vif_write;

  Dummy cl_1, cl_2;

  // === Part 3: events triggered through a virtual interface ===
  int count_read, count_write, count_write1;
  bit woke;
  virtual INTF vif_wait = intf_read;
  always @(intf_read.wake) count_read++;
  always @(intf_write.wake) count_write++;
  always @(intf_write.wakes[1]) count_write1++;
  initial begin
    @(vif_wait.wake);
    woke = 1;
  end

  initial begin

    // Test: no false loop with member-level trigger
    #1ns;
    vif_loop = intf_loop;
    cl_1 = new(vif_loop);
    #1ns;
    src_val = 0;
    #1ns;
    if (!(cl_1.vif.x == 1 && cl_1.vif.y == 0 && cl_1.vif.z == 1 && s1 == 1 && s2 == 1)) $stop;

    // Test: write from module
    #1ns;
    vif_read = intf_read;
    vif_write = intf_write;
    #1ns;
    vif_write.data = 8'hA5;
    #1ns;
    if (vif_read.data !== 8'hA5) $stop;

    // Test: write from class
    #1ns;
    cl_2 = new(vif_write);
    #1ns;
    cl_2.write_data(8'hB7);
    #1ns;
    if (vif_read.data !== 8'hB7) $stop;

    vif_write.text = "a";
    #1ns `checkh(vif_write.text_is_a, 1);
    vif_write.text = "b";
    #1ns `checkh(vif_write.text_is_a, 0);

    vif_write.entries.push_back('{65'd1, 1'b0});
    #1ns `checkh(vif_write.front, 65'd1);
    vif_write.entries[0].value = {1'b1, 64'd1};
    #1ns `checkh(vif_write.front, {1'b1, 64'd1});
    vif_write.entries.delete();
    #1ns `checkh(vif_write.front, '0);

    vif_write.items = new[1];
    vif_write.items[0] = 1;
    #1ns `checkh(vif_write.first_item, 1);
    vif_write.items[0] = 2;
    #1ns `checkh(vif_write.first_item, 2);
    vif_write.items.delete();
    #1ns `checkh(vif_write.first_item, -1);

    vif_write.names.push_back("b");
    #1ns `checkh(vif_write.name_is_b, 1);
    vif_write.scales = new[1];
    vif_write.scales[0] = 0.5;
    #1ns `checkh(vif_write.scale_is_half, 1);

    vif_write.packed2d[2] = 5'd17;
    #1ns `checkh(vif_write.packed_top, 5'd17);
    vif_write.pair[1] = 7;
    #1ns `checkh(vif_write.pair_sum, 7);

    // Test: events triggered through a virtual interface wake only the target instance
    cl_2.send();
    #0 `checkh(count_write, 1);
    `checkh(count_write1, 1);
    `checkh(count_read, 0);
    `checkh(intf_write.wake.triggered, 1);
    `checkh(woke, 0);
    ->vif_read.wake;
    #0 `checkh(count_read, 1);
    `checkh(woke, 1);

    #5ns;
    $write("*-* All Finished *-*\n");
    $finish;
  end

  // Test: write through an interface nested in a virtual interface
  INTF_PARENT intf_parent ();
  virtual INTF_PARENT vif_parent = intf_parent;
  logic [6:0] child_data;
  // verilator lint_off LATCH
  always @(*) if (intf_parent.child.data != 0) child_data = intf_parent.child.data;
  // verilator lint_on LATCH
  initial begin
    #1ns vif_parent.child.data = 7'h35;
    #1ns `checkh(child_data, 7'h35);
    vif_parent.child.data = 7'h4a;
    #1ns `checkh(child_data, 7'h4a);
  end
endmodule
