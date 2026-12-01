// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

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
    `checkh(vbus.data, data);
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
    `checkh(bus.nested_value, 6);
    bus.value = 1;
    `checkh(bus.value, 1);
    bus.read_only = 1;
    vif = bus;
    vif.value = 2;

    `checkh(bus.value, 2);
    `checkh(bus.read_only, 1);

    bus.read_only = 41;

    `checkh(vif.read_only, 41);
    `checkh(bus.read_only + 1, 42);

    bus.read_only = 43;

    `checkh(vif.read_only, 43);

    bus.method_value = 4;
    vif.set_value(5);

    `checkh(bus.method_value, 5);

    cb = new;
    vif.invoke(cb);

    `checkh(bus.nested_value, 7);
    `checks(bus.message, "updated");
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
