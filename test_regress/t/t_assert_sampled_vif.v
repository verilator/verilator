// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// The sampled value of a signal read through a virtual interface is its value in the Preponed
// region, as when it is read directly (IEEE 1800-2023 16.5.1).

interface bus_if;
  logic [6:0] sig = 7'h11;
  logic [3:0] arr[2] = '{4'h1, 4'h2};
  logic [6:0] slow = 7'h05;  // Changes only after the falling edge
endinterface

typedef virtual bus_if vif_t;

class Cfg;
  virtual bus_if vif;
  int n_get = 0;
  function vif_t get_vif();
    ++n_get;
    return vif;
  endfunction
endclass

class Cfgs;
  virtual bus_if vifs[2];
endclass

module t;
  logic clk = 0;
  bus_if u_if ();
  virtual bus_if vif;
  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  // In the time step of each rising edge, 'sig' changes before the edge
  initial begin
    vif = u_if;
    repeat (8) begin
      #5 u_if.sig = u_if.sig + 7'h13;
      u_if.arr[1] = u_if.arr[1] + 4'h3;
      clk = 1;
      #5 clk = 0;
      #1 u_if.slow = u_if.slow + 7'h05;
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end

  // Test: $sampled of a member read directly and through a virtual interface
  logic [6:0] s_dir, s_vif, s_vif2;
  always @(posedge clk) begin
    s_dir <= $sampled(u_if.sig);
    s_vif <= $sampled(vif.sig);
  end
  always @(posedge clk) s_vif2 <= $sampled(vif.sig);
  always @(negedge clk) begin
    `checkh(s_dir, u_if.sig - 7'h13);
    `checkh(s_vif, u_if.sig - 7'h13);
    `checkh(s_vif2, u_if.sig - 7'h13);
  end

  // Test: a concurrent assertion comparing the member read through a virtual interface and
  // read directly
  int fail_vif = 0;
  assert property (@(posedge clk) vif.sig == u_if.sig)
  else ++fail_vif;
  final `checkd(fail_vif, 0);

  // Test: through a class member holding the virtual interface
  Cfg cfg;
  initial begin
    cfg = new;
    cfg.vif = u_if;
  end
  logic [6:0] s_cfg;
  always @(posedge clk) s_cfg <= $sampled(cfg.vif.sig);
  always @(negedge clk) `checkh(s_cfg, u_if.sig - 7'h13);

  // Test: through a handle of a typedef'd virtual interface type
  vif_t tvif;
  initial tvif = u_if;
  logic [6:0] s_tvif;
  always @(posedge clk) s_tvif <= $sampled(tvif.sig);
  always @(negedge clk) `checkh(s_tvif, u_if.sig - 7'h13);

  // Test: an unpacked array member, compared element by element
  int fail_arr = 0;
  assert property (@(posedge clk) vif.arr == u_if.arr)
  else ++fail_arr;
  final `checkd(fail_arr, 0);
  logic [3:0] s_arr;
  always @(posedge clk) s_arr <= $sampled(vif.arr[1]);
  always @(negedge clk) `checkh(s_arr, u_if.arr[1] - 4'h3);

  // Test: through an element of an array of virtual interfaces in a class object that is null
  // until a later cycle
  Cfgs cfgs;
  always @(negedge clk)
    if (cyc == 3) begin
      cfgs = new;
      cfgs.vifs[1] = u_if;
    end
  logic [6:0] s_cfgs = 0;
  always @(posedge clk) if (cfgs != null) s_cfgs <= $sampled(cfgs.vifs[1].sig);
  always @(negedge clk) if (cyc > 3) `checkh(s_cfgs, u_if.sig - 7'h13);

  // Test: a handle returned by a function, called once for each read
  logic [6:0] s_fn;
  int n_fn = 0;
  always @(posedge clk) begin
    s_fn <= $sampled(cfg.get_vif().slow);
    ++n_fn;
  end
  always @(negedge clk) `checkh(s_fn, u_if.slow);
  final `checkd(cfg.n_get, n_fn);

  // Test: a virtual interface that is null until a later cycle
  virtual bus_if vlate;
  always @(negedge clk) if (cyc == 3) vlate = u_if;
  logic [6:0] s_late = 0;
  always @(posedge clk) if (vlate != null) s_late <= $sampled(vlate.sig);
  always @(negedge clk) if (cyc > 3) `checkh(s_late, u_if.sig - 7'h13);
endmodule
