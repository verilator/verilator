// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2027 Joel Obinna-Eze
// SPDX-License-Identifier: CC0-1.0

class C #(
    int N = 1
);
  logic [N-1:0] data;
endclass
typedef C#(3) c3_t;

package pkg;
  typedef C#(5) c5_t;
endpackage

interface ifc #(
    int W = 1
);
  logic [W-1:0] data;
endinterface
typedef virtual ifc #(7) vif_t;

module t;
  // A typedef used in a generate condition must still denote its specialized type.
  if (type (c3_t) != type (0)) begin : gen_class
    c3_t obj = new;
    initial if ($bits(obj.data) != 3) $stop;
  end
  else begin : bad_class
    initial $stop;
  end

  if (type (pkg::c5_t) != type (0)) begin : gen_pkg
    pkg::c5_t obj = new;
    initial if ($bits(obj.data) != 5) $stop;
  end
  else begin : bad_pkg
    initial $stop;
  end

  if (type (vif_t) != type (0)) begin : gen_iface
    ifc #(7) u_ifc ();
    vif_t vif;
    initial begin
      vif = u_ifc;
      vif.data = 7'h55;
      if (u_ifc.data != 7'h55) $stop;
    end
  end
  else begin : bad_iface
    initial $stop;
  end

  initial begin
    #1;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
