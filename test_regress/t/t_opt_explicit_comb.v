// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

// Always procedures with only value changes in their sensitivity list. Those expected to be
// made combinational are marked 'Converted', the others 'Not converted'. Either way, each runs
// once per change of its sensitivity list.

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  bit [63:0] crc = 64'h5aef0c8d_d70a4497;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    if (cyc == 99) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  wire [3:0] a = crc[3:0];
  wire [3:0] b = crc[7:4];

  // Reads only its sensitivity list. The checks start after the first change of the inputs.
  logic [3:0] o_and;
  always @(a or b) o_and = a & b;  // Converted
  always @(posedge clk) if (cyc != 0) `checkh(o_and, crc[3:0] & crc[7:4]);

  // Writes t1 before reading it
  logic [3:0] t1;
  logic [3:0] o_inv;
  always @(a) begin  // Converted
    t1 = a;
    o_inv = ~t1;
  end
  always @(posedge clk) if (cyc != 0) `checkh(o_inv, ~crc[3:0]);

  // Writes all bits of t2 in parts before reading it
  logic [3:0] t2;
  logic [3:0] o_xor;
  always @(a or b) begin  // Converted
    t2[1:0] = a[1:0];
    t2[3:2] = b[3:2];
    o_xor = t2 ^ a;
  end
  always @(posedge clk) if (cyc != 0) `checkh(o_xor, {crc[7:6], crc[1:0]} ^ crc[3:0]);

  // Selects in the sensitivity list
  wire [7:0] s = crc[15:8];
  logic [3:0] o_sel;
  always @(s[3:0] or s[7]) o_sel = s[3:0] ^ {4{s[7]}};  // Converted
  always @(posedge clk) if (cyc != 0) `checkh(o_sel, crc[11:8] ^ {4{crc[15]}});

  // Constants in the sensitivity list
  localparam bit LOCAL = 1'b0;
  logic [3:0] o_const;
  always @(a or 1'b0 or LOCAL) o_const = ~a;  // Converted
  always @(posedge clk) if (cyc != 0) `checkh(o_const, ~crc[3:0]);

  // Elements of an unpacked array in the sensitivity list
  logic [3:0] m[2];
  assign m[0] = crc[19:16];
  assign m[1] = crc[23:20];
  logic [3:0] o_elem;
  always @(m[0] or m[1]) o_elem = m[0] + m[1];  // Converted
  always @(posedge clk) if (cyc != 0) `checkh(o_elem, crc[19:16] + crc[23:20]);

  // Reads a constant table outside its sensitivity list
  localparam logic [3:0] LUT[4] = '{4'h3, 4'h9, 4'hc, 4'h6};
  logic [3:0] o_lut;
  always @(a) o_lut = LUT[a[1:0]];  // Converted
  always @(posedge clk) if (cyc != 0) `checkh(o_lut, LUT[crc[1:0]]);

  // Calls a function of its sensitivity list
  function automatic logic [3:0] rotl(logic [3:0] val);
    return {val[2:0], val[3]};
  endfunction
  logic [3:0] o_rotl;
  always @(a) o_rotl = rotl(a);  // Converted
  always @(posedge clk) if (cyc != 0) `checkh(o_rotl, {crc[2:0], crc[3]});

  // Combinational already, so not counted as made combinational
  logic [3:0] o_comb;
  always_comb o_comb = 4'h5;
  always @(posedge clk) `checkh(o_comb, 4'h5);

  // Read variables not in their sensitivity list, directly or through a function. Only
  // changes of the list run them, so changes of 'inc_b' alone leave their outputs unchanged.
  bit inc_a;
  bit inc_b;
  function automatic bit get_inc_b();
    return inc_b;
  endfunction
  bit o_inc;
  always @(inc_a) o_inc = inc_a ^ inc_b;  // Not converted
  bit o_inc_func;
  always @(inc_a) o_inc_func = inc_a ^ get_inc_b();  // Not converted
  initial begin
    #1 inc_a = 1'b1;
    #1 `checkh(o_inc, 1'b1);
    `checkh(o_inc_func, 1'b1);
    #1 inc_b = 1'b1;
    #1 `checkh(o_inc, 1'b1);
    `checkh(o_inc_func, 1'b1);
    #1 inc_a = 1'b0;
    #1 `checkh(o_inc, 1'b1);
    `checkh(o_inc_func, 1'b1);
    #1 inc_b = 1'b0;
    #1 `checkh(o_inc, 1'b1);
    `checkh(o_inc_func, 1'b1);
  end

  // Waits for an event to be triggered, which is not a value change
  event ev;
  time t_ev;
  always @(ev) t_ev = $time;  // Not converted
  initial begin
    #1 ->ev;
    #1 `checkh(t_ev, 1);
    #1 ->ev;
    #1 `checkh(t_ev, 3);
  end

  // Changes every 8 cycles, as one of the blocks below prints on each change
  wire i = cyc[3];

  // Intra-assignment delay
  bit o_delay;
  always @(i) o_delay = #1 i;  // Not converted
  always @(posedge clk) `checkh(o_delay, i);

  // Non-blocking assignment
  bit nba;
  bit o_nba;
  always @(i) begin  // Not converted
    nba <= ~nba;
    o_nba = i;
  end
  always @(posedge clk) `checkh(o_nba, i);

  // Force and release
  bit forced;
  bit o_force;
  always @(i) begin  // Not converted
    force forced = 1'b1;
    o_force = i;
  end
  always @(posedge clk) `checkh(o_force, i);
  bit o_release;
  always @(i) begin  // Not converted
    release forced;
    o_release = i;
  end
  always @(posedge clk) `checkh(o_release, i);

  // Procedural continuous assignment and its removal
  bit assigned;
  bit o_assign;
  // verilator lint_off IEEEMAYDEPRECATE
  always @(i) begin  // Not converted
    assign assigned = 1'b1;
    o_assign = i;
  end
  always @(posedge clk) `checkh(o_assign, i);
  bit o_deassign;
  always @(i) begin  // Not converted
    deassign assigned;
    o_deassign = i;
  end
  // verilator lint_on IEEEMAYDEPRECATE
  always @(posedge clk) `checkh(o_deassign, i);

  // Event triggers
  event e;
  bit o_trigger;
  always @(i) begin  // Not converted
    ->e;
    o_trigger = i;
  end
  always @(posedge clk) `checkh(o_trigger, i);
  bit o_trigger_nb;
  always @(i) begin  // Not converted
    ->>e;
    o_trigger_nb = i;
  end
  always @(posedge clk) `checkh(o_trigger_nb, i);

  // Fork
  bit forked;
  bit o_fork;
  always @(i) begin  // Not converted
    fork
      forked = i;
    join_none
    o_fork = i;
  end
  always @(posedge clk) begin
    `checkh(forked, i);
    `checkh(o_fork, i);
  end

  // Display
  bit o_display;
  always @(i) begin  // Not converted
    $display("i changed to %0d", i);
    o_display = i;
  end
  always @(posedge clk) `checkh(o_display, i);

endmodule
