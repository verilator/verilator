// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Same class name and parameter values in two packages must stay two classes
package pa;
  class C #(int N = 1);
    static function string who();
      return $sformatf("pa::C #(%0d)", N);
    endfunction
  endclass
endpackage

package pb;
  class C #(int N = 1);
    static function string who();
      return $sformatf("pb::C #(%0d)", N);
    endfunction
  endclass
endpackage

module t;
  initial begin
    `checks(pa::C#(5)::who(), "pa::C #(5)");
    `checks(pb::C#(5)::who(), "pb::C #(5)");
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
