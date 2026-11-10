// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

class callback;
  virtual function void apply();
  endfunction
endclass

interface Bus;
  logic [7:0] data;
  int value;
  int read_only;
  int method_value;
  int nested_value;
  string message;

  function void invoke(callback cb);
    cb.apply();
  endfunction

  function void set_value(int v);
    method_value = v;
  endfunction
endinterface

class Cls;
  virtual Bus vbus;

  function void check(logic [7:0] data);
    if (vbus.data != data) $stop;
  endfunction
endclass

module t (
    input clk
);

  int cyc = 0;

  Bus bus ();
  virtual Bus vbus;
  Cls obj;

  assign bus.data = 'hFA;

  class writer extends callback;
    function void apply();
      bus.nested_value = 7;
      bus.message = "updated";
    endfunction
  endclass

  initial begin
    writer cb;
    virtual Bus vif;
    bus.nested_value = 6;
    if (bus.nested_value !== 6) $stop;
    bus.value = 1;
    if (bus.value !== 1) $stop;
    bus.read_only = 1;
    vif = bus;
    vif.value = 2;
    // The alias write invalidates the earlier constant 1 for bus.value.
    if (bus.value !== 2) $stop;

    // Direct reads of read_only may be folded, but vif reads must still see each bus write.
    if (bus.read_only !== 1) $stop;
    bus.read_only = 41;
    if (vif.read_only !== 41) $stop;
    if (bus.read_only + 1 !== 42) $stop;
    bus.read_only = 43;
    if (vif.read_only !== 43) $stop;

    bus.method_value = 4;
    if (vif.value == 2) vif.set_value(5);
    // The method can write method_value, so this read cannot be folded to 4.
    if (bus.method_value !== 5) $stop;

    cb = new;
    vif.invoke(cb);
    // The callback writes both members; these reads cannot use their pre-call values.
    if (bus.nested_value !== 7) $stop;
    if (bus.message != "updated") $stop;
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 1) begin
      obj = new;
      vbus = bus;
      obj.vbus = bus;
    end
    else if (cyc == 2) begin
      obj.check('hFA);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
