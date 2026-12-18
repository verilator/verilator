// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

import "DPI-C" dpii_sys_task = function void \$dpii_sys ();
import "DPI-C" dpii_failure = function int \$dpii_failure ();

interface ifc;
  function void vif_fn();
    $dpii_sys();
  endfunction
endinterface

interface class IC;
  pure virtual function void ic_fn();
endclass

class Base;
  virtual function void vfn(); endfunction
  virtual function void rec_vfn(int n); endfunction
  function void call_vfn(); vfn(); endfunction
endclass

class Derived extends Base implements IC;
  virtual function void vfn(); $dpii_sys(); endfunction
  virtual function void ic_fn(); $dpii_sys(); endfunction
  virtual function void rec_vfn(int n);
    if (n > 0) rec_vfn(n - 1);
    else $dpii_sys();
  endfunction
endclass

module t (clk);
  input clk;
  integer cyc;
  integer failure;
  ifc u_ifc();
  virtual ifc vif;
  Base b;
  Base b2;
  IC ic;
  Derived d;

  initial begin
    cyc = 0; d = new; b = d; b2 = d; ic = d; vif = u_ifc;
  end

  always @(posedge clk) begin
    if (cyc == 1) begin
      failure = $dpii_failure();
      $write("* failure = %0d\n", failure);
      if (failure > 0) $stop;
      $write("*-* All Finished *-*\n");
      $finish;
    end
    cyc <= cyc + 1;
  end

  always @(posedge clk) if (cyc == 0) b.vfn();
  always @(posedge clk) if (cyc == 0) ic.ic_fn();
  always @(posedge clk) if (cyc == 0) vif.vif_fn();
  always @(posedge clk) if (cyc == 0) b2.call_vfn();
  always @(posedge clk) if (cyc == 0) b.rec_vfn(2);
endmodule
