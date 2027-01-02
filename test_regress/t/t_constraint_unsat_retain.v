// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// IEEE 1800-2023 18.6.3: "If randomize() fails, the constraints are infeasible, and the
// random variables retain their previous values."

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define check_range(gotv,minv,maxv) do if ((gotv) < (minv) || (gotv) > (maxv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d-%0d\n", `__FILE__,`__LINE__, (gotv), (minv), (maxv)); `stop; end while(0);
// verilog_format: on

class Inner;
  rand bit [14:0] p;
  rand bit [14:0] q;
endclass

class Plain;
  rand bit [6:0] c;
  rand bit [14:0] u;  // In no constraint
  constraint bad {
    c > 100;
    c < 50;
  }
endclass

class Satisfiable;
  rand bit [6:0] c;
  rand bit [14:0] u;  // In no constraint
  constraint good {c < 50;}
endclass

class Nested;
  rand bit [6:0] c;
  rand Inner inner;
  constraint bad {
    c > 100;
    c < 50;
  }
  function new();
    inner = new;
  endfunction
endclass

class Global;
  rand bit [6:0] c;
  rand Inner inner;
  rand Inner items[2];
  constraint g {
    inner.p == 15'(c);
    c > 100;
    c < 50;
  }
  function new();
    inner = new;
    foreach (items[i]) items[i] = new;
  endfunction
endclass

class Base;
  rand bit [6:0] b;
endclass

class WithNested extends Base;
  rand bit [14:0] u;
  rand Inner inner;
  function new();
    inner = new;
  endfunction
endclass

// Also randomized on its own, so Owner's randomize() calls Solo's randomize()
class Solo;
  rand bit [14:0] s;
  constraint s_range {s > 10;}
endclass

class Owner;
  rand bit [6:0] c;
  rand Solo solo;
  constraint bad {
    c > 100;
    c < 50;
  }
  function new();
    solo = new;
  endfunction
endclass

class NoRand;
  bit [6:0] x;
endclass

class NullHandle;
  rand bit [6:0] c;
  rand Inner inner;  // Left null
  rand NoRand norand;
  rand NoRand norands[2];
  function new();
    norand = new;
    foreach (norands[i]) norands[i] = new;
  endfunction
endclass

typedef class CycB;

class CycA;
  rand bit [6:0] c;
  rand CycB b;
endclass

class CycB;
  rand bit [14:0] z;
  rand CycA a;
  rand CycA arr[1];  // Left null
endclass

class ArrayElem;
  rand bit [6:0] e;
  rand bit [6:0] vals[2];
  rand Inner items[2];
  function new();
    foreach (items[i]) items[i] = new;
  endfunction
endclass

class ArrayOwner;
  rand bit [6:0] c;
  rand Inner items[2];
  rand Inner dyn[];
  rand Inner que[$];
  rand Inner byKey[int];
  rand ArrayElem elems[1];
  function new();
    Inner inner;
    foreach (items[i]) items[i] = new;
    dyn = new[2];
    dyn[1] = new;  // dyn[0] is left null
    inner = new;
    que.push_back(inner);
    inner = new;
    byKey[-3] = inner;
    elems[0] = new;
  endfunction
endclass

class Shape;
  rand bit [6:0] w;
endclass

class Box extends Shape;
  rand bit [6:0] h;
endclass

class Crate extends Box;
  rand bit [6:0] d;
endclass

class Mark extends Shape;
  bit [6:0] m;
endclass

class ShapeOwner;
  rand bit [6:0] c;
  rand Shape s;
  rand Shape ss[4];
endclass

class Shared;
  static rand bit [14:0] s;
  rand bit [6:0] x;
endclass

class SharedOwner;
  static rand bit [14:0] t;
  rand bit [6:0] c;
  rand Shared shared;
  rand Shared shareds[2];
  function new();
    shared = new;
    foreach (shareds[i]) shareds[i] = new;
  endfunction
endclass

class WideElem;
  rand bit [64:0] x[2];
endclass

class WideOwner;
  rand bit [6:0] c;
  rand WideElem h[2];
  function new();
    foreach (h[i]) h[i] = new;
  endfunction
endclass

typedef class RedirectOwner;

class Redirected;
  rand bit [14:0] x;
  RedirectOwner owner;
  extern function void post_randomize();
endclass

class RedirectOwner;
  rand bit [6:0] c;
  rand Redirected h;
  Redirected replacement;
endclass

// Moves the owner's rand class member to another object
function void Redirected::post_randomize();
  if (owner != null) owner.h = owner.replacement;
endfunction

class RedirectArrayOwner;
  rand bit [6:0] c;
  rand RedirectOwner owners[2];
endclass

class Unsat;
  rand bit [14:0] y;
  constraint bad {
    y > 100;
    y < 50;
  }
endclass

class UnsatOwner;
  rand bit [6:0] c;
  rand Unsat child;
  constraint good {c == 7;}
endclass

class UnsatArrayOwner;
  rand bit [6:0] c;
  rand Unsat children[1];
  constraint good {c == 7;}
endclass

class UnsatStructOwner;
  typedef struct {rand Unsat child;} box_t;
  rand bit [6:0] c;
  rand box_t box;
  constraint good {c == 7;}
endclass

class SuperBase;
  rand Unsat child;
  function new();
    child = new;
  endfunction
endclass

class SuperMid extends SuperBase;
  function int superRandomize();
    return super.randomize();
  endfunction
endclass

class SuperLast extends SuperMid;
  rand bit [14:0] x;
endclass

class Leaf;
  rand bit [14:0] x;
  constraint good {x == 7;}
endclass

class LeafBoxOwner;
  typedef struct {
    rand Leaf h;
    rand Leaf hs[2];
    rand bit [7:0] n;
    Leaf skipped;  // Not rand, so not randomized
  } box_t;
  rand bit [6:0] c;
  rand box_t box;
  rand box_t boxes[2];
endclass

class Cyclic;
  randc bit v;
  rand bit [6:0] c;
endclass

class CyclicOwner;
  rand bit [6:0] c;
  rand Cyclic h;
  function new();
    h = new;
  endfunction
endclass

class CyclicSolved;
  randc bit v;
  rand bit [6:0] c;
  bit possible;
  constraint cv {
    v inside {0, 1};
    possible == 1;
  }
endclass

class CyclicOrder;
  randc bit v;
  rand bit [6:0] a;
  rand bit [6:0] b;
  constraint cv {
    v inside {0, 1};
    a != b;
  }
  constraint ab {solve a before b;}
  constraint ba {solve b before a;}
endclass

module t;
  initial begin
    // randomize(): the solver fails, so the member it does not own is not filled
    begin
      Plain pl;
      int randomize_result;
      pl = new;
      pl.c = 11;
      pl.u = 12;
      randomize_result = pl.randomize();
      `checkd(randomize_result, 0);
      `checkd(pl.c, 11);
      `checkd(pl.u, 12);
    end

    // randomize() with: the member the solver does not own keeps its value; a call
    // that succeeds keeps the solver's values
    begin
      Satisfiable sa;
      int randomize_result;
      sa = new;
      sa.c = 11;
      sa.u = 12;
      randomize_result = sa.randomize() with {c > 60;};
      `checkd(randomize_result, 0);
      `checkd(sa.c, 11);
      `checkd(sa.u, 12);
      randomize_result = sa.randomize() with {c > 40;};
      `checkd(randomize_result, 1);
      `check_range(sa.c, 41, 49);
    end

    // A rand class member keeps its values
    begin
      Nested ne;
      int randomize_result;
      ne = new;
      ne.c = 13;
      ne.inner.p = 14;
      ne.inner.q = 15;
      randomize_result = ne.randomize();
      `checkd(randomize_result, 0);
      `checkd(ne.c, 13);
      `checkd(ne.inner.p, 14);
      `checkd(ne.inner.q, 15);
    end

    // A global constraint: the constrained and unconstrained members of the sub-object, and
    // the objects in a rand array of class handles
    begin
      Global gl;
      int randomize_result;
      gl = new;
      gl.c = 15;
      gl.inner.p = 16;
      gl.inner.q = 17;
      gl.items[1].q = 18;
      randomize_result = gl.randomize();
      `checkd(randomize_result, 0);
      `checkd(gl.c, 15);
      `checkd(gl.inner.p, 16);
      `checkd(gl.inner.q, 17);
      `checkd(gl.items[1].q, 18);
    end

    // randomize() with on members without class constraints: an inherited member, an own
    // member, and the members of a rand class member
    begin
      WithNested wn;
      int randomize_result;
      wn = new;
      wn.b = 1;
      wn.u = 2;
      wn.inner.p = 3;
      wn.inner.q = 4;
      randomize_result = wn.randomize() with {
        u > 10;
        u < 5;
      };
      `checkd(randomize_result, 0);
      randomize_result = wn.randomize() with {
        inner.p > 10;
        inner.p < 5;
      };
      `checkd(randomize_result, 0);
      `checkd(wn.b, 1);
      `checkd(wn.u, 2);
      `checkd(wn.inner.p, 3);
      `checkd(wn.inner.q, 4);
      randomize_result = wn.randomize() with {inner.p == 7;};
      `checkd(randomize_result, 1);
      `checkd(wn.inner.p, 7);
    end

    // A rand class member that is randomized on its own, by its randomize()
    begin
      Solo so;
      Owner ow;
      int randomize_result;
      so = new;
      randomize_result = so.randomize();
      `checkd(randomize_result, 1);
      ow = new;
      ow.c = 21;
      ow.solo.s = 22;
      randomize_result = ow.randomize();
      `checkd(randomize_result, 0);
      randomize_result = ow.randomize() with {c < 40;};
      `checkd(randomize_result, 0);
      `checkd(ow.c, 21);
      `checkd(ow.solo.s, 22);
    end

    // A null rand class member, and a rand class member and a rand array of class handles
    // whose class has no rand members
    begin
      NullHandle nh;
      int randomize_result;
      nh = new;
      nh.c = 31;
      nh.norand.x = 32;
      nh.norands[1].x = 33;
      randomize_result = nh.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(nh.c, 31);
      `checkd(nh.norand.x, 32);
      `checkd(nh.norands[1].x, 33);
    end

    // A class without rand members
    begin
      NoRand nr;
      int randomize_result;
      nr = new;
      nr.x = 3;
      randomize_result = nr.randomize() with {x == 5;};
      `checkd(randomize_result, 0);
      `checkd(nr.x, 3);
    end

    // Rand class members whose classes refer to each other, also through a rand array
    begin
      CycA ca;
      int randomize_result;
      ca = new;
      ca.b = new;
      // Known limitation: an object past the cycle, here ca.b.a, is not restored
      ca.b.a = new;
      ca.c = 41;
      ca.b.z = 42;
      randomize_result = ca.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(ca.c, 41);
      `checkd(ca.b.z, 42);
    end

    // Rand arrays of class handles keep their handles, and the objects keep their values
    begin
      ArrayOwner ao;
      Inner first;
      int randomize_result;
      ao = new;
      ao.c = 51;
      ao.items[0].p = 52;
      ao.items[1].q = 53;
      ao.dyn[1].p = 54;
      ao.que[0].p = 55;
      ao.byKey[-3].q = 56;
      ao.elems[0].e = 57;
      ao.elems[0].vals[1] = 58;
      ao.elems[0].items[1].p = 59;
      first = ao.items[0];
      randomize_result = ao.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(ao.c, 51);
      `checkd(ao.items[0] == first, 1);
      `checkd(ao.items[0].p, 52);
      `checkd(ao.items[1].q, 53);
      `checkd(ao.dyn[0] == null, 1);
      `checkd(ao.dyn[1].p, 54);
      `checkd(ao.que[0].p, 55);
      `checkd(ao.byKey[-3].q, 56);
      `checkd(ao.elems[0].e, 57);
      `checkd(ao.elems[0].vals[1], 58);
      `checkd(ao.elems[0].items[1].p, 59);
    end

    // Base class handles to objects of derived classes: a rand class member, the elements of
    // a rand array, and the object that randomize() is called on
    begin
      ShapeOwner so;
      Box bx;
      Box by;
      Crate cr;
      Mark mk;
      Shape sp;
      Shape sh;
      int randomize_result;
      so = new;
      bx = new;
      by = new;
      cr = new;
      mk = new;
      sp = new;
      so.s = bx;
      so.ss[0] = by;
      so.ss[1] = cr;
      so.ss[2] = mk;
      so.ss[3] = sp;
      so.c = 61;
      bx.w = 62;
      bx.h = 63;
      by.w = 64;
      by.h = 65;
      cr.w = 66;
      cr.h = 67;
      cr.d = 68;
      mk.w = 69;
      sp.w = 70;
      randomize_result = so.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(so.c, 61);
      `checkd(bx.w, 62);
      `checkd(bx.h, 63);
      `checkd(by.w, 64);
      `checkd(by.h, 65);
      `checkd(cr.w, 66);
      `checkd(cr.h, 67);
      `checkd(cr.d, 68);
      `checkd(mk.w, 69);
      `checkd(sp.w, 70);
      sh = cr;
      randomize_result = sh.randomize() with {
        w > 100;
        w < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(cr.w, 66);
      `checkd(cr.h, 67);
      `checkd(cr.d, 68);
    end

    // Static rand members: of the class, of the class of a rand class member, and of the class
    // of the objects in a rand array of class handles
    begin
      SharedOwner sw;
      int randomize_result;
      sw = new;
      SharedOwner::t = 71;
      Shared::s = 72;
      sw.c = 73;
      sw.shared.x = 74;
      sw.shareds[1].x = 75;
      randomize_result = sw.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(SharedOwner::t, 71);
      `checkd(Shared::s, 72);
      `checkd(sw.c, 73);
      `checkd(sw.shared.x, 74);
      `checkd(sw.shareds[1].x, 75);
    end

    // An unpacked array of wide values in the objects of a rand array of class handles
    begin
      WideOwner wo;
      int randomize_result;
      wo = new;
      wo.c = 81;
      wo.h[1].x[0] = 65'h1_0000_0000_0000_0082;
      wo.h[1].x[1] = 65'h1_0000_0000_0000_0083;
      randomize_result = wo.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(wo.c, 81);
      `checkd(wo.h[1].x[0], 65'h1_0000_0000_0000_0082);
      `checkd(wo.h[1].x[1], 65'h1_0000_0000_0000_0083);
      randomize_result = wo.randomize() with {c < 50;};
      `checkd(randomize_result, 1);
    end

    // A nested post_randomize() that moves a rand class member to another object: the
    // member and the object it referred to keep their values, and the other object is not
    // written
    begin
      RedirectOwner ro;
      Redirected first;
      Redirected second;
      int randomize_result;
      ro = new;
      first = new;
      second = new;
      // Randomized on its own too, Redirected is randomized by its own randomize() call
      randomize_result = first.randomize();
      `checkd(randomize_result, 1);
      first.owner = ro;
      first.x = 91;
      second.x = 92;
      ro.c = 93;
      ro.h = first;
      ro.replacement = second;
      randomize_result = ro.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(ro.c, 93);
      `checkd(ro.h == first, 1);
      `checkd(first.x, 91);
      `checkd(second.x, 92);
    end

    // The same in the objects of a rand array of class handles
    begin
      RedirectArrayOwner rao;
      Redirected firsts[2];
      Redirected seconds[2];
      int randomize_result;
      rao = new;
      rao.c = 94;
      foreach (rao.owners[i]) begin
        rao.owners[i] = new;
        firsts[i] = new;
        seconds[i] = new;
        firsts[i].owner = rao.owners[i];
        firsts[i].x = 15'(100 + i);
        seconds[i].x = 15'(200 + i);
        rao.owners[i].h = firsts[i];
        rao.owners[i].replacement = seconds[i];
      end
      randomize_result = rao.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(rao.c, 94);
      foreach (rao.owners[i]) begin
        `checkd(rao.owners[i].h == firsts[i], 1);
        `checkd(firsts[i].x, 15'(100 + i));
        `checkd(seconds[i].x, 15'(200 + i));
      end
    end

    // randomize(): the solver succeeds, then a rand class member fails, so the member the
    // solver set keeps its value; also for a rand array of class handles and a struct
    begin
      UnsatOwner uo;
      UnsatArrayOwner uao;
      UnsatStructOwner uso;
      int randomize_result;
      uo = new;
      uo.child = new;
      // Randomized on its own too, Unsat is randomized by its own randomize() call
      randomize_result = uo.child.randomize();
      `checkd(randomize_result, 0);
      uo.c = 95;
      uo.child.y = 96;
      randomize_result = uo.randomize();
      `checkd(randomize_result, 0);
      `checkd(uo.c, 95);
      `checkd(uo.child.y, 96);
      uao = new;
      uao.children[0] = new;
      uao.c = 97;
      uao.children[0].y = 98;
      randomize_result = uao.randomize();
      `checkd(randomize_result, 0);
      `checkd(uao.c, 97);
      `checkd(uao.children[0].y, 98);
      uso = new;
      uso.box.child = new;
      uso.c = 99;
      uso.box.child.y = 100;
      randomize_result = uso.randomize();
      `checkd(randomize_result, 0);
      `checkd(uso.c, 99);
      `checkd(uso.box.child.y, 100);
    end

    // The objects in a rand member of an unpacked struct, also in an array in the struct and
    // in a rand array of structs, keep their values; a call that succeeds randomizes them
    begin
      LeafBoxOwner lbo;
      int randomize_result;
      lbo = new;
      lbo.c = 101;
      lbo.box.h = new;
      // A class reached only through a struct member is not otherwise set up for randomize()
      randomize_result = lbo.box.h.randomize();
      `checkd(randomize_result, 1);
      lbo.box.h.x = 102;
      lbo.box.n = 105;
      lbo.box.skipped = new;
      lbo.box.skipped.x = 106;
      foreach (lbo.box.hs[i]) begin
        lbo.box.hs[i] = new;
        lbo.box.hs[i].x = 15'(103 + i);
      end
      foreach (lbo.boxes[j]) begin
        lbo.boxes[j].h = new;
        lbo.boxes[j].h.x = 15'(110 + j);
        foreach (lbo.boxes[j].hs[i]) begin
          lbo.boxes[j].hs[i] = new;
          lbo.boxes[j].hs[i].x = 15'(120 + 2 * j + i);
        end
      end
      randomize_result = lbo.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(randomize_result, 0);
      `checkd(lbo.c, 101);
      `checkd(lbo.box.h.x, 102);
      `checkd(lbo.box.n, 105);
      `checkd(lbo.box.skipped.x, 106);
      foreach (lbo.box.hs[i]) `checkd(lbo.box.hs[i].x, 15'(103 + i));
      foreach (lbo.boxes[j]) begin
        `checkd(lbo.boxes[j].h.x, 15'(110 + j));
        foreach (lbo.boxes[j].hs[i]) `checkd(lbo.boxes[j].hs[i].x, 15'(120 + 2 * j + i));
      end
      randomize_result = lbo.randomize() with {c < 50;};
      `checkd(randomize_result, 1);
      `checkd(lbo.box.h.x, 7);
      `checkd(lbo.boxes[1].hs[1].x, 7);
      `checkd(lbo.box.skipped.x, 106);
    end

    // super.randomize() is not a virtual call, so the object can be of a subclass
    begin
      SuperLast sl;
      int randomize_result;
      sl = new;
      sl.x = 11;
      randomize_result = sl.superRandomize();
      `checkd(randomize_result, 0);
      `checkd(sl.x, 11);
    end

    // A failed call does not use up a value of a randc cycle (IEEE 1800-2023 18.4.2): the
    // two successful calls around it get both values of the cycle; also in a rand class
    // member
    begin
      Cyclic cy;
      CyclicOwner cyo;
      bit first;
      int randomize_result;
      cy = new;
      cyo = new;
      for (int i = 0; i < 8; i++) begin
        randomize_result = cy.randomize() with {c < 50;};
        `checkd(randomize_result, 1);
        first = cy.v;
        randomize_result = cy.randomize() with {
          c > 100;
          c < 50;
        };
        `checkd(randomize_result, 0);
        `checkd(cy.v, first);
        randomize_result = cy.randomize() with {c < 50;};
        `checkd(randomize_result, 1);
        `checkd(cy.v, !first);
        randomize_result = cyo.randomize() with {c < 50;};
        `checkd(randomize_result, 1);
        first = cyo.h.v;
        randomize_result = cyo.randomize() with {
          c > 100;
          c < 50;
        };
        `checkd(randomize_result, 0);
        `checkd(cyo.h.v, first);
        randomize_result = cyo.randomize() with {c < 50;};
        `checkd(randomize_result, 1);
        `checkd(cyo.h.v, !first);
      end
    end

    // The same for a randc variable that the solver randomizes
    begin
      CyclicSolved cs;
      bit first;
      int randomize_result;
      cs = new;
      for (int i = 0; i < 8; i++) begin
        cs.possible = 1;
        randomize_result = cs.randomize();
        `checkd(randomize_result, 1);
        first = cs.v;
        cs.possible = 0;
        randomize_result = cs.randomize();
        `checkd(randomize_result, 0);
        `checkd(cs.v, first);
        cs.possible = 1;
        randomize_result = cs.randomize() with {
          c > 100;
          c < 50;
        };
        `checkd(randomize_result, 0);
        `checkd(cs.v, first);
        randomize_result = cs.randomize();
        `checkd(randomize_result, 1);
        `checkd(cs.v, !first);
      end
    end

    // The same when randomize() fails without asking the solver, here for a circular order
    begin
      CyclicOrder co;
      bit first;
      int randomize_result;
      co = new;
      for (int i = 0; i < 8; i++) begin
        co.ba.constraint_mode(0);
        randomize_result = co.randomize();
        `checkd(randomize_result, 1);
        first = co.v;
        co.ba.constraint_mode(1);
        randomize_result = co.randomize();
        `checkd(randomize_result, 0);
        `checkd(co.v, first);
        co.ba.constraint_mode(0);
        randomize_result = co.randomize();
        `checkd(randomize_result, 1);
        `checkd(co.v, !first);
      end
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
