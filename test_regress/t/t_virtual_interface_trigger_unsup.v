// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

interface unsup_if;
  chandle s;
  event evq[$];
  event evd[];
  event evaq[$][2];
  event eaq[2][$];
  int aa[string];
endinterface

// Unsupported members of several interfaces are reported in the order of the names of the
// interfaces, then of the members, whatever the order of declaration or writing
interface other_unsup_if;
  chandle h;
  int am[string];
endinterface

interface third_unsup_if;
  chandle t;
endinterface

module t;
  unsup_if uif ();
  virtual unsup_if vif = uif;
  other_unsup_if oif ();
  virtual other_unsup_if vof = oif;
  third_unsup_if tif ();
  virtual third_unsup_if vtf = tif;
  event e;

  initial begin
    vof.am["y"] = 2;
    vif.s = null;
    vtf.t = null;
    vof.h = null;
    vif.evq.push_back(e);
    vif.evd = new[1];
    vif.evaq.delete();
    vif.eaq[0].delete();
    vif.aa["x"] = 1;
    $finish;
  end
endmodule
