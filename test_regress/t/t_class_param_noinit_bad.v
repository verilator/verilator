// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// No init value is legal with classes, as long as not used without the parameter
class Cls #(
    int A,
    int B,
    type T
);
endclass

// Legal; must not error after the error on 'Cls'
class Base #(
    type T
);
  function new();
    $write("Base::new()");
  endfunction
endclass

class Derived #(
    type K = int
) extends Base #(K);
  function new();
    super.new();
  endfunction
endclass

module t;
  initial begin
    Derived d;
    d = new();
  end
  initial begin
    Cls #(1) c;  // Bad: missing B
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
