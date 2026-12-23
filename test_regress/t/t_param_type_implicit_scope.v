// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Meta Platforms, Inc. and affiliates
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// An enumeration or structure type declared in an expression in a generate block, naming what
// the block declares (IEEE 1800-2023 23.9, 27.4), and given to a class extended or implemented

package pk;
  class C #(
      type T = int
  );
    static function int width();
      return $bits(T);
    endfunction
  endclass
  interface class I #(
      type T = int
  );
    pure virtual function int w();
  endclass
endpackage

class C #(
    type T = int
);
  T v;
  static function int width();
    return $bits(T);
  endfunction
endclass

int unrelated;

// A covergroup in a class extending a class given such a type
class D extends C #(struct packed {
  bit [2:0] a;
});
  int y;
  covergroup cg;
    coverpoint y {
      bins b = {3};
    }
  endgroup
  function new();
    cg = new;
  endfunction
  function void s(int i);
    y = i;
    cg.sample();
  endfunction
endclass


// Names of the block hiding those of the module
module m_shadow;
  localparam int K = 9;
  typedef logic [8:0] my_t;
  if (1) begin : g
    localparam int K = 3;
    typedef logic [2:0] my_t;
    int w;
    int wt;
    initial w = $bits(struct packed {bit [K-1:0] a;});
    assign wt = $bits(struct packed {my_t a;});
  end
endmodule

// Names only the block declares, in an if, a case, and a class type parameter value
module m_local;
  if (1) begin : g
    localparam int K = 3;
    typedef enum logic [1:0] {
      P,
      Q
    } e_t;
    int w;
    int we;
    int wc;
    initial w = $bits(struct packed {bit [K-1:0] a;});
    assign we = $bits(
        struct packed {
          e_t e;
          bit b;
        }
    );
    initial wc = C#(struct packed {bit [K-1:0] a;})::width();
  end
  case (1)
    1: begin : c
      localparam int K = 4;
      int w;
      initial w = $bits(struct packed {bit [K-1:0] a;});
    end
  endcase
endmodule

// In a generate loop, also naming the genvar
module m_loop;
  for (genvar i = 0; i < 4; ++i) begin : g
    int w;
    int wi;
    initial w = $bits(struct packed {bit [2:0] a;});
    initial wi = $bits(struct packed {bit [i:0] a;});
  end
endmodule

// Unnamed generate blocks are numbered from 1 (IEEE 1800-2023 27.6)
module m_genblk;
  int unrelated;
  if ($bits(struct packed {bit [2:0] a;}) == 3) begin
    int x;
  end
  if (1) begin
    int y;
  end
  initial begin
    genblk1.x = 1;
    genblk2.y = 2;
  end
endmodule

// After an unrelated typedef of the module, in blocks naming what they declare
module m_after_typedef;
  localparam int W = 9;
  int b_ex;
  int b_ec;
  int b_ux;
  int b_uc;
  int f_ex;
  int f_ec;
  int f_ux;
  int f_uc;
  int n_ex;
  int n_ec;
  int n_ux;
  int n_uc;
  typedef int dummy;
  initial begin : g
    localparam int W = 3;
    b_ex = $bits(
        enum logic [W-1:0] {
          ABEX0,
          ABEX1
        }
    );
    b_ec = C#(enum logic [W-1:0] {
      ABEC0,
      ABEC1
    })::width();
    b_ux = $bits(struct {bit [W-1:0] a;});
    b_uc = C#(struct {bit [W-1:0] a;})::width();
  end
  initial
  fork : f
    localparam int W = 3;
    f_ex = $bits(
        enum logic [W-1:0] {
          AFEX0,
          AFEX1
        }
    );
    f_ec = C#(enum logic [W-1:0] {
      AFEC0,
      AFEC1
    })::width();
    f_ux = $bits(struct {bit [W-1:0] a;});
    f_uc = C#(struct {bit [W-1:0] a;})::width();
  join
  initial begin : g1
    begin : g2
      localparam int W = 3;
      n_ex = $bits(
          enum logic [W-1:0] {
            ANEX0,
            ANEX1
          }
      );
      n_ec = C#(enum logic [W-1:0] {
        ANEC0,
        ANEC1
      })::width();
      n_ux = $bits(struct {bit [W-1:0] a;});
      n_uc = C#(struct {bit [W-1:0] a;})::width();
    end
  end
endmodule

// As m_after_typedef, after an unrelated type parameter
module m_after_ptype;
  localparam int W = 9;
  int b_ex;
  int b_ec;
  int b_ux;
  int b_uc;
  int f_ex;
  int f_ec;
  int f_ux;
  int f_uc;
  int n_ex;
  int n_ec;
  int n_ux;
  int n_uc;
  localparam type dummy = int;
  initial begin : g
    localparam int W = 3;
    b_ex = $bits(
        enum logic [W-1:0] {
          ABEX0,
          ABEX1
        }
    );
    b_ec = C#(enum logic [W-1:0] {
      ABEC0,
      ABEC1
    })::width();
    b_ux = $bits(struct {bit [W-1:0] a;});
    b_uc = C#(struct {bit [W-1:0] a;})::width();
  end
  initial
  fork : f
    localparam int W = 3;
    f_ex = $bits(
        enum logic [W-1:0] {
          AFEX0,
          AFEX1
        }
    );
    f_ec = C#(enum logic [W-1:0] {
      AFEC0,
      AFEC1
    })::width();
    f_ux = $bits(struct {bit [W-1:0] a;});
    f_uc = C#(struct {bit [W-1:0] a;})::width();
  join
  initial begin : g1
    begin : g2
      localparam int W = 3;
      n_ex = $bits(
          enum logic [W-1:0] {
            ANEX0,
            ANEX1
          }
      );
      n_ec = C#(enum logic [W-1:0] {
        ANEC0,
        ANEC1
      })::width();
      n_ux = $bits(struct {bit [W-1:0] a;});
      n_uc = C#(struct {bit [W-1:0] a;})::width();
    end
  end
endmodule

// Given to a class extended, naming the class's own parameters (IEEE 1800-2023 8.25)
module m_extends_param;
  localparam int W = 9;
  typedef int dummy;
  class DU #(
      int W = 3
  ) extends C #(struct {
    bit [W-1:0] a;
    int b;
  });
  endclass
  class DE #(
      int W = 3
  ) extends C #(enum logic [W-1:0] {
    DE0,
    DE1
  });
  endclass
  class DP #(
      int W = 3
  ) extends C #(struct packed {
    bit [W-1:0] a;
    int b;
  });
  endclass
  int u3;
  int u5;
  int e3;
  int e5;
  int p3;
  int p5;
  initial begin
    u3 = DU#(3)::width();
    u5 = DU#(5)::width();
    e3 = DE#(3)::width();
    e5 = DE#(5)::width();
    p3 = DP#(3)::width();
    p5 = DP#(5)::width();
  end
endmodule

// As m_extends_param, with no declaration before the classes
module m_extends_first;
  class DU #(
      int W = 3
  ) extends C #(struct {
    bit [W-1:0] a;
    int b;
  });
  endclass
  class DE #(
      int W = 3
  ) extends C #(enum logic [W-1:0] {
    DF0,
    DF1
  });
  endclass
  int u5;
  int e5;
  initial begin
    u5 = DU#(5)::width();
    e5 = DE#(5)::width();
  end
endmodule

module t;
  int unrelated;
  class F extends pk::C #(struct packed {
    bit [2:0] a;
  });
  endclass
  class G implements pk::I#(struct packed {
    bit [2:0] a;
  });
    virtual function int w();
      return 3;
    endfunction
  endclass

  m_shadow u_shadow ();
  m_local u_local ();
  m_loop u_loop ();
  m_genblk u_genblk ();
  m_after_typedef u_after_typedef ();
  m_after_ptype u_after_ptype ();
  m_extends_param u_extends_param ();
  m_extends_first u_extends_first ();

  initial begin
    D d;
    G gi;
    #1;
    `checkd(u_shadow.g.w, 3);
    `checkd(u_shadow.g.wt, 3);
    `checkd(u_local.g.w, 3);
    `checkd(u_local.g.we, 3);
    `checkd(u_local.g.wc, 3);
    `checkd(u_local.c.w, 4);
    `checkd(u_loop.g[3].w, 3);
    `checkd(u_loop.g[0].wi, 1);
    `checkd(u_loop.g[3].wi, 4);
    `checkd(u_genblk.genblk1.x, 1);
    `checkd(u_genblk.genblk2.y, 2);
    `checkd(u_extends_param.u3, 35);
    `checkd(u_extends_param.u5, 37);
    `checkd(u_extends_param.e3, 3);
    `checkd(u_extends_param.e5, 5);
    `checkd(u_extends_param.p3, 35);
    `checkd(u_extends_param.p5, 37);
    `checkd(u_extends_first.u5, 37);
    `checkd(u_extends_first.e5, 5);
    `checkd(u_after_typedef.b_ex, 3);
    `checkd(u_after_typedef.b_ec, 3);
    `checkd(u_after_typedef.b_ux, 3);
    `checkd(u_after_typedef.b_uc, 3);
    `checkd(u_after_typedef.f_ex, 3);
    `checkd(u_after_typedef.f_ec, 3);
    `checkd(u_after_typedef.f_ux, 3);
    `checkd(u_after_typedef.f_uc, 3);
    `checkd(u_after_typedef.n_ex, 3);
    `checkd(u_after_typedef.n_ec, 3);
    `checkd(u_after_typedef.n_ux, 3);
    `checkd(u_after_typedef.n_uc, 3);
    `checkd(u_after_ptype.b_ex, 3);
    `checkd(u_after_ptype.b_ec, 3);
    `checkd(u_after_ptype.b_ux, 3);
    `checkd(u_after_ptype.b_uc, 3);
    `checkd(u_after_ptype.f_ex, 3);
    `checkd(u_after_ptype.f_ec, 3);
    `checkd(u_after_ptype.f_ux, 3);
    `checkd(u_after_ptype.f_uc, 3);
    `checkd(u_after_ptype.n_ex, 3);
    `checkd(u_after_ptype.n_ec, 3);
    `checkd(u_after_ptype.n_ux, 3);
    `checkd(u_after_ptype.n_uc, 3);
    d = new;
    d.s(3);
    `checkd(int'(d.cg.get_inst_coverage()), 100);
    `checkd(F::width(), 3);
    gi = new;
    `checkd(gi.w(), 3);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
