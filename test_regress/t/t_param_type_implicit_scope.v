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

module sub #(
    parameter type T = int
) ();
  T v;
endmodule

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

// Enumeration names are of the generate or procedural block that declares the type
module m_enum_names;
  if (1) begin : gen_a
    sub #(
        .T(enum logic [1:0] {
          GEN_A,
          GEN_B
        })
    ) u ();
    initial begin
      `checkd($bits(u.v), 2);
      `checkd(GEN_B, 1);
    end
  end
  if (1) begin : gen_b
    sub #(
        .T(enum logic [3:0] {
          GEN_B,
          GEN_A
        })
    ) u ();
    initial begin
      `checkd($bits(u.v), 4);
      `checkd(GEN_B, 0);
    end
  end
  initial begin
    int w;
    begin
      w = C#(enum logic [14:0] {
        BLK_A,
        BLK_B
      })::width();
      `checkd(w, 15);
      `checkd(BLK_B, 1);
    end
    begin
      w = C#(enum logic [15:0] {
        BLK_B,
        BLK_A
      })::width();
      `checkd(w, 16);
      `checkd(BLK_B, 0);
    end
  end
endmodule

// In the control of a generate loop, which is outside of the generate blocks
module m_loop_control;
  int last;
  for (genvar i = 0; i < $bits(struct packed {logic [6:0] f;}); ++i) begin : g
    if (i == 6) assign last = i;
  end
  initial begin
    #1;
    `checkd(last, 6);
  end
endmodule

// In a fork also declaring a typedef, and in a fork that outlives its task
module m_fork;
  initial begin
    int w;
    int wt;
    fork
      typedef logic [13:0] forked_t;
      w = $bits(struct packed {logic [11:0] f;});
      wt = $bits(forked_t);
    join
    `checkd(w, 12);
    `checkd(wt, 14);
  end

  int later;
  task automatic fork_later(int arg);
    fork
      localparam int W = 3;
      int from_arg = arg;
      enum logic [1:0] {
        LATER_A,
        LATER_B
      } e = LATER_B;
      begin
        #1;
        later = from_arg + int'(e) + $bits(struct packed {logic [W-1:0] f;});
      end
    join_none
    arg = 100;
  endtask
  initial begin
    fork_later(20);
    #2;
    `checkd(later, 24);
  end
endmodule

// In the body of a function or task, naming what it declares (IEEE 1800-2023 23.9)
module m_ftask;
  localparam int K = 5;
  typedef logic [8:0] my_t;

  function automatic int shadow();
    localparam int K = 3;
    typedef logic [2:0] my_t;
    return 10 * $bits(struct packed {bit [K-1:0] a;}) + $bits(struct packed {my_t a;});
  endfunction
  localparam int SHADOW = shadow();

  function automatic int recurse(int n);
    localparam int ONLY = 3;
    int w;
    w = C#(struct packed {bit [ONLY-1:0] a;})::width();
    return n == 0 ? w : w + recurse(n - 1);
  endfunction

  task static delayed(output int w);
    localparam int K = 3;
    #1;
    w = $bits(struct packed {bit [K-1:0] a;});
  endtask

  // Each function has its own enumeration names
  function automatic int names_a();
    return 10 * $bits(
        enum logic [1:0] {
          FN_A,
          FN_B
        }
    ) + int'(FN_B);
  endfunction
  function automatic int names_b();
    return 10 * $bits(
        enum logic [2:0] {
          FN_B,
          FN_A
        }
    ) + int'(FN_B);
  endfunction

  // The return value and an argument also declare a type
  // verilog_format: off
  function automatic struct packed {logic [K-1:0] a;} result(
      input struct packed {logic [K+1:0] a;} arg);
    localparam int W = 3;
    result.a = K'($bits(arg) + $bits(struct packed {bit [W-1:0] a;}));
  endfunction
  // verilog_format: on
  function automatic enum logic [2:0] {RET_A, RET_B} result_enum();
    return RET_B;
  endfunction

  initial begin
    int w;
    `checkd(shadow(), 33);
    `checkd(SHADOW, 33);
    `checkd(recurse(3), 12);
    delayed(w);
    `checkd(w, 3);
    `checkd(names_a(), 21);
    `checkd(names_b(), 30);
    `checkd(result(0), 10);
    `checkd($bits(result(0)), 5);
    `checkd(result_enum(), RET_B);
  end
endmodule

// In class methods, also declared out of the class
class M;
  localparam int K = 5;
  int w;
  function new();
    localparam int K = 6;
    w = $bits(struct packed {bit [K-1:0] a;});
  endfunction
  static function int s();
    localparam int K = 4;
    return $bits(struct packed {bit [K-1:0] a;});
  endfunction
  extern function int f();
  extern task tk();
endclass
function int M::f();
  localparam int K = 3;
  return $bits(struct packed {bit [K-1:0] a;});
endfunction
task M::tk();
  w = $bits(struct packed {bit [K-1:0] a;});
endtask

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
  m_enum_names u_enum_names ();
  m_loop_control u_loop_control ();
  m_fork u_fork ();
  m_ftask u_ftask ();

  initial begin
    D d;
    G gi;
    M m;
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
    m = new;
    `checkd(m.w, 6);
    `checkd(M::s(), 4);
    `checkd(m.f(), 3);
    m.tk();
    `checkd(m.w, 5);
    #4;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
