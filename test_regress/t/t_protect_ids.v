// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2019 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

interface secret_intf ();
  logic secret_a;
  integer secret_b;
endinterface

module t (
    input clk
);

  secret_sub secret_inst (.*);
  secret_other secret_inst2 (.*);
endmodule

module secret_sub (
    input clk
);

  // verilator no_inline_module

  typedef struct {
    integer secret_field;
    integer secret_field_r;
  } secret_st;

  int secret_cyc;
  real secret_cyc_r;
  integer secret_o;
  real secret_r;
  secret_st secret_pair;

  export "DPI-C" task dpix_a_task;
  task dpix_a_task(input int i, output int o);
    o = i + 1;
  endtask
  import "DPI-C" context task dpii_a_task(
    input int i,
    output int o
  );

  export "DPI-C" function dpix_a_func;
  function int dpix_a_func(input int i);
    return i + 2;
  endfunction
  import "DPI-C" context function int dpii_a_func(input int i);

  // Test loop
  always @(posedge clk) begin
    secret_pair.secret_field += 1;
    secret_pair.secret_field_r += 2;
    secret_cyc_r = $itor(secret_cyc) / 10.0 - 5.0;
    secret_cyc <= dpii_a_func(secret_cyc);
    secret_r += 1.0 + $cos(secret_cyc_r);
    dpix_a_task(secret_cyc, secret_o);
    if (secret_cyc == 90) begin
      $write("*-* All Finished *-*\n");
    end
  end

endmodule

module secret_other (
    input clk
);

  int secret_cyc;

  always @(posedge clk) begin
    secret_cyc <= secret_cyc + 1;
    if (secret_cyc == 99) begin
      $finish;
    end
  end

  // The id map must escape the comparison operator in the coverage comment.
  logic secret_both;
  always @(posedge clk) secret_both <= secret_cyc[0] && secret_cyc[3:1] < 3'd5;

  secret_intf secret_interface ();

endmodule
