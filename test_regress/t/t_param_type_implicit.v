// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Meta Platforms, Inc. and affiliates
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A type parameter value declaring an enumeration or structure type, also before any other
// declaration of the module, and in a generate block, and a type declared in an expression

module sub #(
    parameter type T = int
) ();
  T v;
endmodule

class cls #(
    type T = int
);
  static function int width();
    return $bits(T);
  endfunction
endclass

class hold #(
    type T = int
);
  T v;
endclass

interface ifc #(
    parameter type T = int
);
  T v;
endinterface

module t;
  sub #(
      .T(enum logic [2:0] {
        A,
        B
      })
  ) u_named ();
  sub #(struct packed {
    logic [4:0] f;
    logic g;
  }) u_ordered ();
  int unrelated;
  sub #(
      .T(enum logic [6:0] {
        C = 7'd5,
        D
      })
  ) u_after ();
  // An enumeration name of the value, used in this module (IEEE 1800-2023 6.19)
  sub #(
      .T(enum logic [2:0] {
        N3 = 3,
        N4
      })
  ) u_name ();
  initial begin
    #1;
    u_name.v = N4;
    `checkd(u_name.v, 4);
  end

  // One declaration of two instances
  sub #(
      .T(enum logic [5:0] {
        M1,
        M2
      })
  )
      u_two1 (), u_two2 ();
  initial begin
    `checkd($bits(u_two1.v), 6);
    `checkd($bits(u_two2.v), 6);
  end

  // Unpacked, also with defaults, a union, of an interface, and of a class itself the value
  sub #(struct {
    int a;
    byte b;
  }) u_unp ();
  sub #(struct {
    int a = 7;
    byte b = 2;
  }) u_unpd ();
  sub #(union {
    int a;
    byte b;
  }) u_unpu ();
  ifc #(struct {
    int a;
    byte b;
  }) u_ifc ();
  sub #(hold #(struct {
    int a;
    byte b;
  })) u_cls ();
  initial begin
    #1;
    u_unp.v.a = 5;
    `checkd(u_unp.v.a, 5);
    `checkd(u_unpd.v.a, 7);
    `checkd(u_unpd.v.b, 2);
    u_unpu.v.a = 6;
    `checkd(u_unpu.v.a, 6);
    u_ifc.v.b = 8'd9;
    `checkd(u_ifc.v.b, 9);
    u_cls.v = new;
    u_cls.v.v.a = 3;
    `checkd(u_cls.v.v.a, 3);
  end

  if (1) begin : gen
    sub #(
        .T(enum logic [4:0] {
          E = 5'd9,
          F
        })
    ) u_gen ();
  end

  initial begin
    `checkd($bits(u_named.v), 3);
    `checkd($bits(u_ordered.v), 6);
    `checkd($bits(u_after.v), 7);
    // The enumeration values are of the type in each instance
    `checkd(int'(u_named.v.last()), 1);
    `checkd(int'(u_after.v.first()), 5);
    `checkd(int'(u_after.v.last()), 6);
    `checkd($bits(gen.u_gen.v), 5);
    `checkd(int'(gen.u_gen.v.first()), 9);
    // Of a system function, assigned, and of a class type parameter
    `checkd($bits(struct packed {bit a;}), 1);
    begin
      int n;
      n = $bits(struct packed {bit [4:0] a;}) + 1;
      `checkd(n, 6);
    end
    `checkd(cls#(struct packed {bit [6:0] a;})::width(), 7);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
