// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Rahul Prashanth
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define checkr(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got=%f exp=%f\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

typedef struct {
  real r;
  int n;
  logic [7:0] a[2];
} unp_s_t;

typedef logic [7:0] byte_arr_t[4];

interface inner_if;
  logic done;
endinterface

interface bus_if #(
    parameter int W = 8
);
  logic done;
  logic [W-1:0] data;
  logic [94:0] wide_sig;
  logic [7:0] drv;
  wire [7:0] net_sig;
  assign net_sig = drv;
  logic only_vif;
  logic unforced_sig;
  logic [1:0] idx;
  byte_arr_t arr;
  logic [7:0] unforced_arr[2];
  logic [7:0] arr2d[2:1][0:2];
  unp_s_t st;
  logic [7:0] f_bit  /* verilator forceable */;
  logic [7:0] f_bit_asgn  /* verilator forceable */;
  real f_real  /* verilator forceable */;
  logic [7:0] f_arr[2]  /* verilator forceable */;
  logic [7:0] assign_sig;
  logic [7:0] assign_src;
  bit sample_clk;
  logic [7:0] sampled;
  always_ff @(posedge sample_clk) sampled <= drv;
  logic [7:0] f_arr_asgn[2]  /* verilator forceable */;
  logic wait_sig;
  inner_if in ();

  function void release_net();
    release net_sig;
  endfunction

  modport mon(input done, input data, input net_sig);
endinterface

typedef virtual bus_if #(8) vif_t;

class driver;
  vif_t vif;
  virtual bus_if #(8).mon mvif;
  vif_t q[$];
  int seen_wait = 0;
  int seen_edge = 0;

  function logic read_done();
    return vif.done;
  endfunction
  function logic [7:0] read_data();
    return vif.data;
  endfunction
  function logic [3:0] read_data_lo();
    return vif.data[3:0];
  endfunction
  function logic [94:0] read_wide();
    return vif.wide_sig;
  endfunction
  function logic [31:0] read_wide_slice();
    return vif.wide_sig[79:48];
  endfunction
  function logic [7:0] read_wide_dyn(int pos);
    return vif.wide_sig[pos+:8];
  endfunction
  function logic [7:0] read_net();
    return mvif.net_sig;
  endfunction
  function logic read_only_vif();
    return vif.only_vif;
  endfunction
  function logic read_unforced();
    return vif.unforced_sig;
  endfunction
  function logic read_nested();
    return vif.in.done;
  endfunction
  function logic [7:0] read_arr_const();
    return vif.arr[1];
  endfunction
  function logic [7:0] read_arr_dyn(int i);
    return vif.arr[i];
  endfunction
  function logic [7:0] read_unforced_arr(int i);
    return vif.unforced_arr[i];
  endfunction
  function logic [3:0] read_arr_bitsel(int i);
    return vif.arr[i][3:0];
  endfunction
  function logic [7:0] read_arr_forced_idx();
    return vif.arr[vif.idx];
  endfunction
  function logic [7:0] read_arr2d(int i, int j);
    return vif.arr2d[i][j];
  endfunction
  function logic [7:0] read_arr_whole_sum();
    logic [7:0] copy[4];
    copy = vif.arr;
    return copy[0] + copy[1] + copy[2] + copy[3];
  endfunction
  function string read_arr_whole_fmt();
    return $sformatf("%p", vif.arr);
  endfunction
  function real read_st_r();
    return vif.st.r;
  endfunction
  function int read_st_n();
    return vif.st.n;
  endfunction
  function logic [7:0] read_st_n_lo();
    return vif.st.n[7:0];
  endfunction
  function logic read_st_n_bit(int pos);
    return vif.st.n[pos];
  endfunction
  function logic [3:0] read_st_a0_lo();
    return vif.st.a[0][3:0];
  endfunction
  function unp_s_t read_st_whole();
    return vif.st;
  endfunction
  function void write_st_r(real v);
    vif.st.r = v;
  endfunction
  function logic read_pop_done();
    return q.pop_front().done;
  endfunction
  function logic [7:0] read_pop_arr(int i);
    return q.pop_front().arr[i];
  endfunction
  function logic [7:0] read_pop_f_bit();
    return q.pop_front().f_bit;
  endfunction
  function int read_pop_st_both();
    real rv = q.pop_front().st.r;
    int nv = q.pop_front().st.n;
    return int'(rv * 2.0) + nv;
  endfunction
  function logic [7:0] read_f_bit();
    return vif.f_bit;
  endfunction
  function logic [7:0] read_f_bit_asgn();
    return vif.f_bit_asgn;
  endfunction
  function void write_f_bit(logic [7:0] v);
    vif.f_bit = v;
  endfunction
  function real read_f_real();
    return vif.f_real;
  endfunction
  function logic [7:0] read_f_arr_elem(int i);
    return vif.f_arr[i];
  endfunction
  function void write_f_arr0(logic [7:0] v);
    vif.f_arr[0] = v;
  endfunction
  function logic [7:0] read_f_arr_whole0();
    logic [7:0] copy[2];
    copy = vif.f_arr;
    return copy[0];
  endfunction
  function logic [7:0] read_assign_sig();
    return vif.assign_sig;
  endfunction
  function logic [7:0] read_f_arr_asgn_elem(int i);
    return vif.f_arr_asgn[i];
  endfunction
  function logic [7:0] read_f_arr_asgn_whole0();
    logic [7:0] copy[2];
    copy = vif.f_arr_asgn;
    return copy[0];
  endfunction
  function void write_data(logic [7:0] v);
    vif.data = v;
  endfunction
  function void write_arr0(logic [7:0] v);
    vif.arr[0] = v;
  endfunction
  function void write_assign_src(logic [7:0] v);
    vif.assign_src = v;
  endfunction
  task run_wait();
    wait (vif.wait_sig === 1'b1);
    seen_wait = 1;
  endtask
  task run_edge();
    @(posedge vif.wait_sig);
    seen_edge = 1;
  endtask
endclass

class driver16;
  virtual bus_if #(16) vif;
  function logic [15:0] read_data();
    return vif.data;
  endfunction
endclass

module t (
    output wire [7:0] direct_net,
    output wire [7:0] vif_net,
    output logic [7:0] comb_net,
    output logic [7:0] comb_vif_net
);
  bus_if #(8) bus0 ();
  bus_if #(8) bus1 ();
  bus_if #(8) bus2 ();
  bus_if #(16) bus16 ();

  driver d;
  driver16 d16;
  vif_t mod_vif;
  vif_t mod_q[$];
  vif_t vif_arr[4];
  logic [7:0] dyn_rhs;
  logic [7:0] asgn_rhs;
  logic wait_rhs;
  int dyn_bit;
  bit clk = 1'b0;
  logic [7:0] sampled_data;
  logic [7:0] comb_asgn;
  virtual bus_if #(16) net_vif = bus16;
  logic [7:0] event_net;

  assign direct_net = bus16.net_sig;
  assign vif_net = net_vif.net_sig;

  always_comb comb_asgn = (mod_vif != null) ? mod_vif.assign_sig : 8'h00;
  always_comb comb_net = bus16.net_sig;
  always_comb comb_vif_net = net_vif.net_sig;
  always @(net_vif.net_sig) event_net = net_vif.net_sig;

  // Reapplying the same ranges must settle when a VIF trigger wakes this block.
  always @* begin
    if (net_vif.done) begin
      force bus16.net_sig[3:0] = 4'h5;
      force bus16.net_sig[7:4] = 4'hC;
    end
  end

  task automatic check_net(input logic [7:0] expected);
    `checkh(direct_net, expected);
    `checkh(comb_net, expected);
    `checkh(vif_net, expected);
    `checkh(comb_vif_net, expected);
    `checkh(event_net, expected);
  endtask

  always @(posedge clk) begin
    if (d != null) sampled_data <= d.read_data();
  end

  task automatic drive(output logic [7:0] data);
    data = 8'h46;
  endtask

  initial begin
    d = new;
    d16 = new;
    d.vif = bus0;
    d.mvif = bus0;
    vif_arr[0] = bus1;
    vif_arr[1] = bus0;
    d16.vif = bus16;

    // Initialize base values
    bus0.done = 1'b0;
    bus1.done = 1'b0;
    bus2.done = 1'b1;
    bus0.data = 8'h12;
    bus1.data = 8'h34;
    bus0.wide_sig = 95'h1234_5678_9abc_def0_1122_3344;
    bus0.drv = 8'hAA;
    bus0.only_vif = 1'b0;
    bus0.unforced_sig = 1'b1;
    bus0.idx = 2'd0;
    bus0.arr = '{8'h10, 8'h20, 8'h30, 8'h40};
    bus1.arr = '{8'hA1, 8'hA2, 8'hA3, 8'hA4};
    bus0.unforced_arr = '{8'h51, 8'h52};
    bus0.arr2d[1][0] = 8'h01;
    bus0.arr2d[1][1] = 8'h02;
    bus0.arr2d[1][2] = 8'h03;
    bus0.arr2d[2][0] = 8'h04;
    bus0.arr2d[2][1] = 8'h05;
    bus0.arr2d[2][2] = 8'h06;
    bus0.st.r = 1.25;
    bus0.st.n = 11;
    bus0.st.a = '{8'h5B, 8'h6C};
    bus1.st.r = 9.25;
    bus1.st.n = 22;
    bus1.st.a = '{8'h7D, 8'h8E};
    bus0.f_bit = 8'h05;
    bus1.f_bit = 8'h66;
    bus0.f_bit_asgn = 8'h07;
    bus0.f_real = 2.5;
    bus1.f_real = 7.75;
    bus0.f_arr = '{8'h71, 8'h72};
    bus0.f_arr_asgn = '{8'h81, 8'h82};
    bus0.assign_sig = 8'h00;
    bus0.assign_src = 8'h10;
    mod_vif = bus0;
    bus0.wait_sig = 1'b0;
    bus0.in.done = 1'b0;
    bus16.data = 16'h0001;
    bus16.drv = 8'hAA;
    net_vif.done = 0;
    dyn_rhs = 8'h5A;
    asgn_rhs = 8'hC3;
    wait_rhs = 1'b0;
    dyn_bit = 4;
    #1;

    // Direct #9634 reproducer, zero-delay check, module-level vif, modport, vif-only read
    force bus0.done = 1'b1;
    `checkh(d.read_done(), 1'b1);
    `checkh(mod_vif.done, 1'b1);
    `checkh(d.mvif.done, 1'b1);
    #1;
    `checkh(bus0.done, 1'b1);
    `checkh(d.read_done(), 1'b1);
    `checkh(d.read_unforced(), 1'b1);
    `checkh(d.read_unforced_arr(1), 8'h52);

    force bus0.only_vif = 1'b1;
    `checkh(d.read_only_vif(), 1'b1);

    // Multiple instances: bus0 forced=1, bus1 unforced=0, bus2 forced=0
    force bus2.done = 1'b0;
    d.vif = bus1;
    `checkh(d.read_done(), 1'b0);
    d.vif = bus2;
    `checkh(d.read_done(), 1'b0);
    d.vif = bus0;
    `checkh(d.read_done(), 1'b1);

    // Dynamic RHS, partial bit-select, write while forced, variable release
    force bus0.data = dyn_rhs;
    `checkh(d.read_data(), 8'h5A);
    dyn_rhs = 8'h6B;
    #1;
    `checkh(d.read_data(), 8'h6B);
    d.write_data(8'h99);
    `checkh(d.read_data(), 8'h6B);
    release bus0.data;
    `checkh(d.read_data(), 8'h6B);
    d.write_data(8'h44);
    `checkh(d.read_data(), 8'h44);

    force bus0.data[3:0] = 4'hE;
    `checkh(d.read_data(), 8'h4E);
    `checkh(d.read_data_lo(), 4'hE);
    release bus0.data[3:0];

    // Continuously driven net: release reverts to continuous driver
    `checkh(d.read_net(), 8'hAA);
    force bus0.net_sig = 8'hBB;
    `checkh(d.read_net(), 8'hBB);
    release bus0.net_sig;
    #1;
    `checkh(d.read_net(), 8'hAA);

    // Sample before time advances so unrelated triggers cannot hide stale reads.
    repeat (2) begin
      force bus16.net_sig = 8'hBB;
      #0;
      check_net(8'hBB);
      release bus16.net_sig;
      #0;
      check_net(8'hAA);
    end
    net_vif.done = 1;
    #0;
    check_net(8'hC5);
    net_vif.done = 0;
    net_vif.release_net();
    #0;
    check_net(8'hAA);

    // Wide non-word-aligned (> 64-bit) signal force and slice reads
    force bus0.wide_sig[79:48] = 32'hdead_beef;
    `checkh(d.read_wide_slice(), 32'hdead_beef);
    `checkh(d.read_wide_dyn(48), 8'hef);
    `checkh(d.read_wide_dyn(56), 8'hbe);
    `checkh(d.read_wide(), 95'h1234_dead_beef_def0_1122_3344);
    release bus0.wide_sig[79:48];

    // Nested interface through virtual interface
    force bus0.in.done = 1'b1;
    `checkh(d.read_nested(), 1'b1);
    release bus0.in.done;

    // Unpacked 1D/2D arrays, bit-select, forced index, whole-array copy, and write
    force bus0.arr[1][3:0] = 4'h9;
    force bus0.arr[2] = 8'h77;
    force bus0.idx = 2'd2;
    force bus0.arr2d[2][1] = 8'hF3;
    `checkh(d.read_arr_const(), 8'h29);
    `checkh(d.read_arr_dyn(1), 8'h29);
    `checkh(d.read_arr_bitsel(1), 4'h9);
    `checkh(d.read_arr_dyn(2), 8'h77);
    `checkh(d.read_arr_forced_idx(), 8'h77);
    `checkh(d.read_arr2d(2, 1), 8'hF3);
    `checkh(d.read_arr2d(1, 2), 8'h03);
    `checkh(d.read_arr_whole_sum(), 8'h10 + 8'h29 + 8'h77 + 8'h40);
    `checks(d.read_arr_whole_fmt(), $sformatf("%p", bus0.arr));
    d.write_arr0(8'h15);
    `checkh(d.read_arr_dyn(0), 8'h15);
    release bus0.arr[1][3:0];
    release bus0.arr[2];
    release bus0.idx;
    release bus0.arr2d[2][1];

    // Unpacked non-bitwise struct member force, procedural assign, selects, whole read, release
    force bus0.st.r = 3.5;
    // verilator lint_off IEEEMAYDEPRECATE
    assign bus0.st.n = 32'h1234_5678;
    // verilator lint_on IEEEMAYDEPRECATE
    `checkr(d.read_st_r(), 3.5);
    `checkh(d.read_st_n(), 32'h1234_5678);
    `checkh(d.read_st_n_lo(), 8'h78);
    `checkh(d.read_st_n_bit(dyn_bit), 1'b1);
    dyn_bit = 0;
    `checkh(d.read_st_n_bit(dyn_bit), 1'b0);
    `checkh(d.read_st_a0_lo(), 4'hB);
    begin
      unp_s_t c;
      c = d.read_st_whole();
      `checkh(c.n, 11);
    end
    // Each read of a forced or assigned field consumes exactly one handle.
    mod_q.push_back(bus0);
    mod_q.push_back(bus0);
    `checkr(mod_q.pop_front().st.r, 3.5);
    `checkh(mod_q.pop_front().st.n, 32'h1234_5678);
    `checkh(mod_q.size(), 0);
    d.q.push_back(bus0);
    d.q.push_back(bus0);
    `checkh(d.read_pop_st_both(), 7 + 32'h1234_5678);
    `checkh(d.q.size(), 0);
    // Unforced instance reads of forced struct/array/forceable vars
    d.vif = bus1;
    `checkr(d.read_st_r(), 9.25);
    `checkh(d.read_arr_dyn(1), 8'hA2);
    `checkh(d.read_f_bit(), 8'h66);
    `checkr(d.read_f_real(), 7.75);
    d.vif = bus0;
    d.write_st_r(9.5);
    `checkr(d.read_st_r(), 3.5);
    release bus0.st.r;
    `checkr(d.read_st_r(), 3.5);
    // verilator lint_off IEEEMAYDEPRECATE
    deassign bus0.st.n;
    // verilator lint_on IEEEMAYDEPRECATE
    d.write_st_r(4.25);
    `checkr(d.read_st_r(), 4.25);

    // Impure virtual-interface receiver in module and class, and forced index in receiver
    mod_q.push_back(bus0);
    mod_q.push_back(bus1);
    `checkh(mod_q.pop_front().done, 1'b1);
    `checkh(mod_q.size(), 1);
    `checkh(mod_q.pop_front().done, 1'b0);
    `checkh(mod_q.size(), 0);

    d.q.push_back(bus0);
    d.q.push_back(bus1);
    `checkh(d.read_pop_done(), 1'b1);
    `checkh(d.q.size(), 1);
    `checkh(d.read_pop_arr(0), 8'hA1);
    `checkh(d.q.size(), 0);

    force bus0.idx = 2'd1;
    `checkh(vif_arr[bus0.idx].done, 1'b1);
    release bus0.idx;

    // Forceable interface signals (bitwise, real, unpacked array, impure receiver, writes)
    d.write_f_bit(8'h33);
    `checkh(d.read_f_bit(), 8'h33);
    `checkh(bus0.f_bit, 8'h33);
    force bus0.f_bit = 8'hA5;
    force bus0.f_real = 6.25;
    force bus0.f_arr[1] = 8'h91;
    d.q.push_back(bus0);
    `checkh(d.read_pop_f_bit(), 8'hA5);
    `checkh(d.q.size(), 0);
    `checkh(d.read_f_bit(), 8'hA5);
    `checkr(d.read_f_real(), 6.25);
    d.write_f_arr0(8'h99);
    `checkh(d.read_f_arr_elem(0), 8'h99);
    `checkh(d.read_f_arr_elem(1), 8'h91);
    `checkh(d.read_f_arr_whole0(), 8'h99);
    mod_q.push_back(bus1);
    mod_q.push_back(bus0);
    mod_q.pop_front().f_arr[0] = 8'h2a;
    `checkh(mod_q.size(), 1);
    mod_q.delete();
    `checkh(bus1.f_arr[0], 8'h2a);
    `checkh(d.read_f_arr_whole0(), 8'h99);
    release bus0.f_bit;
    release bus0.f_real;
    release bus0.f_arr[1];

    // Procedural assign/deassign with VIF RHS, always_comb ordering, force override
    // verilator lint_off IEEEMAYDEPRECATE
    assign bus0.assign_sig = mod_vif.assign_src;
    `checkh(d.read_assign_sig(), 8'h10);
    bus0.assign_src = 8'h18;
    `checkh(d.read_assign_sig(), 8'h18);
    d.write_assign_src(8'h25);
    `checkh(d.read_assign_sig(), 8'h25);
    #1;
    `checkh(comb_asgn, 8'h25);
    force bus0.assign_sig = 8'hEE;
    `checkh(d.read_assign_sig(), 8'hEE);
    #1;
    `checkh(comb_asgn, 8'hEE);
    release bus0.assign_sig;
    `checkh(d.read_assign_sig(), 8'h25);
    #0;
    `checkh(comb_asgn, 8'h25);
    drive(bus0.assign_src);
    `checkh(d.read_assign_sig(), 8'h46);
    deassign bus0.assign_sig;
    mod_vif = null;
    bus0.assign_src = 8'h55;
    #1;
    `checkh(bus0.assign_sig, 8'h46);
    mod_vif = bus0;

    // A procedural assignment follows both continuous and nonblocking drivers.
    assign bus0.assign_sig = mod_vif.net_sig;
    bus0.drv = 8'h3c;
    #1;
    `checkh(d.read_assign_sig(), 8'h3c);
    deassign bus0.assign_sig;
    assign bus0.assign_sig = mod_vif.sampled;
    force bus1.data = mod_vif.sampled;
    bus0.sample_clk = 1;
    #1;
    `checkh(d.read_assign_sig(), 8'h3c);
    `checkh(bus1.data, 8'h3c);
    bus0.sample_clk = 0;
    bus0.drv = 8'h7e;
    #1;
    `checkh(d.read_assign_sig(), 8'h3c);
    bus0.sample_clk = 1;
    #1;
    `checkh(d.read_assign_sig(), 8'h7e);
    `checkh(bus1.data, 8'h7e);
    `checkh(comb_asgn, 8'h7e);
    release bus1.data;
    deassign bus0.assign_sig;

    // The combinational read follows the selected instance when only the RHS changes.
    assign bus1.assign_sig = asgn_rhs;
    mod_vif = bus1;
    #1;
    `checkh(comb_asgn, 8'hC3);
    asgn_rhs = 8'h67;
    #1;
    `checkh(comb_asgn, 8'h67);
    deassign bus1.assign_sig;
    mod_vif = bus0;
    asgn_rhs = 8'hC3;

    // Forceable scalar and unpacked array with procedural assign
    assign bus0.f_bit_asgn = 8'h42;
    `checkh(d.read_f_bit_asgn(), 8'h42);
    force bus0.f_bit_asgn = 8'hA5;
    `checkh(d.read_f_bit_asgn(), 8'hA5);
    release bus0.f_bit_asgn;
    deassign bus0.f_bit_asgn;

    assign bus0.f_arr_asgn[0] = asgn_rhs;
    `checkh(d.read_f_arr_asgn_elem(0), 8'hC3);
    `checkh(d.read_f_arr_asgn_whole0(), 8'hC3);
    deassign bus0.f_arr_asgn[0];
    // verilator lint_on IEEEMAYDEPRECATE

    // Multi-cycle clocked checks with runtime-varying forced values
    force bus0.data = dyn_rhs;
    for (int cyc = 0; cyc < 4; ++cyc) begin
      dyn_rhs = 8'h30 + cyc[7:0] * 8'h11;
      #1;
      clk = 1'b1;
      #1;
      `checkh(sampled_data, dyn_rhs);
      clk = 1'b0;
    end
    release bus0.data;

    // Parameterized interface specialization
    force bus16.data = 16'hCAFE;
    `checkh(d16.read_data(), 16'hCAFE);
    release bus16.data;

    // wait() and @(posedge) on a forced interface signal with dynamic RHS via virtual interface
    force bus0.wait_sig = wait_rhs;
    fork
      d.run_wait();
      d.run_edge();
    join_none
    #1;
    wait_rhs = 1'b1;
    #1;
    `checkh(d.seen_wait, 1);
    `checkh(d.seen_edge, 1);
    release bus0.wait_sig;

    // Arming both controls before a constant force must also observe the edge.
    bus0.wait_sig = 0;
    d.seen_wait = 0;
    d.seen_edge = 0;
    fork
      d.run_wait();
      d.run_edge();
    join_none
    #1;
    `checkh(d.seen_wait, 0);
    `checkh(d.seen_edge, 0);
    force bus0.wait_sig = 1'b1;
    #1;
    `checkh(d.seen_wait, 1);
    `checkh(d.seen_edge, 1);
    release bus0.wait_sig;

    // Sample the RHS before the delay and select the destination after it.
    mod_q.push_back(bus0);
    fork
      mod_q.pop_front().f_bit = #2 mod_q.pop_front().drv;
      begin
        #1;
        `checkh(mod_q.size(), 0);
        mod_q.push_back(bus1);
      end
    join
    `checkh(mod_q.size(), 0);
    `checkh(bus1.f_bit, 8'h7e);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
