// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Meta Platforms, Inc. and affiliates
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// An enumeration or structure type declared in an expression, with no declaration before it in
// its module, and as a type parameter value of a class extended or implemented

interface ifc;
  int ifc_w;
  initial
    ifc_w = $bits(
        enum logic [3:0] {
          P,
          Q
        }
    );
endinterface

class cls #(
    type T = int
);
  static function int width();
    return $bits(T);
  endfunction
endclass

class ext_e extends cls #(enum logic [2:0] {
  X,
  Y
});
endclass

class ext_s extends cls #(struct packed {
  bit [4:0] a;
});
endclass

class hold #(
    type T = int
);
  T v;
endclass

class ext_u extends hold #(struct {
  int a;
  byte b;
});
endclass

interface class icls #(
    type T = int
);
  pure virtual function int width();
endclass

class impl implements icls#(enum logic [5:0] {
  V,
  W
});
  virtual function int width();
    return 6;
  endfunction
endclass

// An enumeration inside of the structure
class ext_n extends cls #(struct packed {
  enum logic [2:0] {
    EXTN_A,
    EXTN_B
  } e;
  logic [8:0] f;
});
endclass

module t;
  // Before any declaration of the module
  initial begin
    int n;
    `checkd($bits(struct packed {bit a;}), 1);
    n = $bits(struct packed {bit [4:0] a;}) + 1;
    `checkd(n, 6);
    `checkd(cls#(struct packed {bit [6:0] a;})::width(), 7);
    `checkd(ext_e::width(), 3);
    `checkd(ext_s::width(), 5);
    `checkd(ext_n::width(), 12);
    n = cls#(struct packed {
      enum logic [3:0] {
        ARG_A,
        ARG_B
      } e;
      logic [8:0] f;
    })::width();
    `checkd(n, 13);
    n = $bits(
        struct packed {
          enum logic [4:0] {
            BITS_A,
            BITS_B
          } e;
          logic [8:0] f;
        }
    );
    `checkd(n, 14);
  end

  // An unpacked structure, as a class type parameter value of a variable and of a class extended
  initial begin
    hold #(struct {
      int a;
      byte b;
    }) h;
    ext_u e;
    h = new;
    h.v.a = 11;
    `checkd(h.v.a, 11);
    e = new;
    e.v.b = 8'd12;
    `checkd(e.v.b, 12);
  end

  int wa;
  int ab;
  bit gen_ok;
  assign wa = $bits(
      enum logic [4:0] {
        A,
        B
      }
  );
  always_comb ab = $bits(struct packed {bit [5:0] a;});
  if ($bits(
          enum logic [1:0] {
            G,
            H
          }
      ) == 2) begin : gen
    assign gen_ok = 1'b1;
  end
  ifc i ();

  initial begin
    impl m;
    #1;
    m = new;
    `checkd(m.width(), 6);
    `checkd(wa, 5);
    `checkd(ab, 6);
    `checkd(i.ifc_w, 4);
    `checkd(gen_ok, 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
