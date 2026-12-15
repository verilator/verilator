// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

function bit [1:0] get_arg(bit [1:0] x);
  return x;
endfunction

module t;
  bit [1:0] a;
  bit [1:0] b = 1;

  initial begin
    #1 a = 0;
    force b = get_arg(a);
    `checkh(a, 0);
    `checkh(b, 0);

    a = 1;
    #1;
    `checkh(a, 1);
    `checkh(b, 1);

    a = 2;
    #1;
    `checkh(a, 2);
    `checkh(b, 2);

    a = 3;
    #1;
    `checkh(a, 3);
    `checkh(b, 3);

    release b;
    `checkh(a, 3);
    `checkh(b, 3);

    b = 2;
    `checkh(b, 2);

    begin : format_force_test
      int a;
      bit y;

      a = 2;
      // verilator lint_off SIDEEFFECT
      force y = $sformatf("%0d:%0d", a, $c32("0")) == "9:0";
      // verilator lint_on SIDEEFFECT
      #1;
      `checkh(y, 0);
      a = 9;
      #1;
      `checkh(y, 1);
      release y;
      y = 0;
      `checkh(y, 0);
    end

    #1 $finish;
  end

endmodule
