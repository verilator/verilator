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

module t;
  unsup_if uif ();
  virtual unsup_if vif = uif;
  event e;

  initial begin
    vif.s = null;
    vif.evq.push_back(e);
    vif.evd = new[1];
    vif.evaq.delete();
    vif.eaq[0].delete();
    vif.aa["x"] = 1;
    $finish;
  end
endmodule
