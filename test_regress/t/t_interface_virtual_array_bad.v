// DESCRIPTION: Verilator: Invalid interface instance array selections through a virtual handle
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

interface child_if;
  int value;
endinterface

interface parent_if;
  child_if children[2:1] ();
  child_if single ();
endinterface

module t;
  parent_if parent ();
  virtual parent_if vif;
  initial begin
    vif = parent;
    vif.children[0].value = 1;
    vif.children[2] = vif.children[1];
    vif.single = vif.children[1];
  end
endmodule
