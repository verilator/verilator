// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

// Static class property with elements forced, see module t
typedef struct {
  logic [7:0] a[4];
  logic [7:0] b;
} cls_s_t;
class Cls;
  static cls_s_t s;
endclass

// Instances with different elements forced, see module t
module sub;
  typedef struct {
    logic [7:0] a[4];
    logic [7:0] b;
  } sub_t;
  sub_t s;
  initial begin
    s.a[0] = 8'h10;
    s.a[1] = 8'h11;
    s.a[2] = 8'h12;
    force s.a[1] = 8'h71;
    #2;
    release s;
    #2;
    s.a[0] = 8'h20;
    force s.a[1] = 8'h72;
    #1;
    release s;
  end
endmodule

module t;
  // Example of the issue, a force beside an array of structs that is read
  typedef struct {
    struct {logic [7:0] value;} arr[2];
    logic flag;
  } issue_t;
  issue_t si;
  logic [7:0] qi;
  assign qi = si.arr[1].value;
  initial begin
    si.arr[1].value = 8'h5a;
    force si.flag = 1'b1;
    #1;
    `checkh(qi, 8'h5a);
    `checkh(si.flag, 1'b1);
  end

  typedef struct {
    struct {logic [6:0] value;} arr[3:2];
    logic [64:0] mem[1:2];
    logic flag;
  } st_t;

  // Force outside and then inside of the arrays, read by continuous assignments
  st_t s;
  logic [6:0] q;
  logic [64:0] m;
  assign q = s.arr[3].value;
  assign m = s.mem[2];
  initial begin
    s.arr[2].value = 7'h01;
    s.arr[3].value = 7'h5a;
    s.mem[1] = 65'h1_0000_0000_0000_0002;
    s.mem[2] = 65'h1_0000_0000_0000_0003;
    s.flag = 1'b0;
    force s.flag = 1'b1;
    #1;
    `checkh(q, 7'h5a);
    `checkh(m, 65'h1_0000_0000_0000_0003);
    `checkh(s.flag, 1'b1);
    force s.arr[3].value = 7'h25;
    force s.mem[2] = 65'h1_0000_0000_0000_0030;
    s.arr[3].value = 7'h66;
    #1;
    `checkh(q, 7'h25);
    `checkh(m, 65'h1_0000_0000_0000_0030);
    `checkh(s.arr[2].value, 7'h01);
    `checkh(s.mem[1], 65'h1_0000_0000_0000_0002);
    `checkh(s.flag, 1'b1);
    release s.arr[3].value;
    release s.mem[2];
    #1;
    `checkh(q, 7'h25);
    `checkh(m, 65'h1_0000_0000_0000_0030);
    s.arr[3].value = 7'h67;
    s.mem[2] = 65'h0_8000_0000_0000_0004;
    #1;
    `checkh(q, 7'h67);
    `checkh(m, 65'h0_8000_0000_0000_0004);
    `checkh(s.flag, 1'b1);
  end

  // Non-constant index read, force outside of the arrays
  st_t s2;
  initial begin
    int i;
    s2.arr[2].value = 7'h3c;
    s2.arr[3].value = 7'h3d;
    s2.flag = 1'b0;
    force s2.flag = 1'b1;
    for (i = 2; i <= 3; ++i) begin
      #1;
      `checkh(s2.arr[i].value, 7'h3a + 7'(i));
    end
    `checkh(s2.flag, 1'b1);
  end

  // Non-constant index read of an array beside the one with a forced element
  st_t so;
  initial begin
    int i;
    so.arr[2].value = 7'h4c;
    so.arr[3].value = 7'h4d;
    so.mem[1] = 65'h1_0000_0000_0000_0005;
    force so.mem[2] = 65'h1_0000_0000_0000_0031;
    for (i = 2; i <= 3; ++i) begin
      #1;
      `checkh(so.arr[i].value, 7'h4a + 7'(i));
    end
    `checkh(so.mem[1], 65'h1_0000_0000_0000_0005);
    `checkh(so.mem[1][64:60], 5'h10);
    `checkh(so.mem[2], 65'h1_0000_0000_0000_0031);
    force so.mem[2] = 65'h1_0000_0000_0000_0032;
    #1;
    `checkh(so.mem[2], 65'h1_0000_0000_0000_0032);
  end

  // Non-constant index read of an array with an element only released
  st_t sr;
  initial begin
    int i;
    sr.mem[1] = 65'h1_0000_0000_0000_0006;
    sr.mem[2] = 65'h1_0000_0000_0000_0007;
    sr.flag = 1'b0;
    force sr.flag = 1'b1;
    release sr.mem[2];
    for (i = 1; i <= 2; ++i) begin
      #1;
      `checkh(sr.mem[i], 65'h1_0000_0000_0000_0005 + 65'(i));
    end
    `checkh(sr.flag, 1'b1);
  end

  // Member of a struct in an array in a struct member
  typedef struct {
    logic [2:0] f;
    logic [4:0] g;
  } leaf_t;
  typedef struct {
    leaf_t l[2:1];
    logic [6:0] tag;
  } mid_t;
  typedef struct {
    mid_t m;
    int id;
  } top_t;
  top_t n;
  initial begin
    n.m.l[1].f = 3'h1;
    n.m.l[1].g = 5'h02;
    n.m.l[2].f = 3'h3;
    n.m.l[2].g = 5'h04;
    n.m.tag = 7'h55;
    n.id = 9;
    force n.m.l[2].g = 5'h1a;
    #1;
    `checkh(n.m.l[2].g, 5'h1a);
    `checkh(n.m.l[2].f, 3'h3);
    `checkh(n.m.l[1].g, 5'h02);
    `checkh(n.m.tag, 7'h55);
    n.m.l[2].g = 5'h00;
    n.m.l[2].f = 3'h6;
    #1;
    `checkh(n.m.l[2].g, 5'h1a);
    `checkh(n.m.l[2].f, 3'h6);
    release n.m.l[2].g;
    n.m.l[2].g = 5'h01;
    #1;
    `checkh(n.m.l[2].g, 5'h01);
    `checkh(n.id, 9);
  end

  typedef struct {logic [6:0] x[3:2];} ua_t;
  typedef struct {logic [6:0] y[3:2];} ub_t;
  typedef union {
    ua_t a;
    ub_t b;
  } u_t;

  // Non-constant index read through a union beside the array with a forced element
  typedef struct {
    u_t u;
    ua_t e[2:1];
  } su_t;
  su_t su;
  initial begin
    int i;
    su.u.b.y[2] = 7'h43;
    su.u.b.y[3] = 7'h44;
    su.e[1].x[2] = 7'h05;
    force su.e[1].x[2] = 7'h55;
    for (i = 2; i <= 3; ++i) begin
      #1;
      `checkh(su.u.b.y[i], 7'h41 + 7'(i));
    end
    `checkh(su.e[1].x[2], 7'h55);
  end

  typedef struct {
    logic [6:0] v;
    logic [6:0] arr[3:2];
  } elem_t;
  typedef struct {
    logic [6:0] q[$][3:2];
    logic [6:0] aa[int][1:2];
    logic [6:0] wa[*];
    logic [6:0] dyn[];
    elem_t qe[$];
    elem_t ae[string];
    u_t au[int];
    logic [6:0] fixed[3:2];
    logic flag;
  } dyn_t;

  // Reads through queues, associative and dynamic arrays, which cannot be forced
  dyn_t d;
  initial begin
    int i;
    d.q.push_back('{7'h13, 7'h12});
    d.aa[5][1] = 7'h32;
    d.aa[5][2] = 7'h33;
    d.wa[7] = 7'h44;
    d.dyn = new[5];
    d.dyn[3] = 7'h52;
    d.dyn[4] = 7'h53;
    d.qe.push_back('{7'h66, '{7'h73, 7'h72}});
    d.ae["k"].v = 7'h19;
    d.ae["k"].arr[2] = 7'h62;
    d.ae["k"].arr[3] = 7'h63;
    d.flag = 1'b0;
    force d.flag = 1'b1;
    for (i = 2; i <= 3; ++i) begin
      #1;
      `checkh(d.q[0][i], 7'h10 + 7'(i));
      `checkh(d.aa[5][i-1], 7'h30 + 7'(i));
      `checkh(d.dyn[i+1], 7'h50 + 7'(i));
      `checkh(d.qe[0].arr[i], 7'h70 + 7'(i));
      `checkh(d.ae["k"].arr[i], 7'h60 + 7'(i));
    end
    `checkh(d.q[0][2], 7'h12);
    `checkh(d.q.size(), 1);
    `checkh(d.aa[5][1], 7'h32);
    `checkh(d.wa[7], 7'h44);
    `checkh(d.dyn[3], 7'h52);
    `checkh(d.qe[0].v, 7'h66);
    `checkh(d.ae["k"].v, 7'h19);
    `checkh(d.flag, 1'b1);
  end

  // Such reads beside a forced element of an array of the struct
  dyn_t df;
  initial begin
    int i;
    df.qe.push_back('{7'h66, '{7'h73, 7'h72}});
    df.ae["k"].arr[2] = 7'h62;
    df.ae["k"].arr[3] = 7'h63;
    df.au[4].b.y[2] = 7'h42;
    df.au[4].b.y[3] = 7'h43;
    df.fixed[2] = 7'h01;
    df.fixed[3] = 7'h02;
    force df.fixed[3] = 7'h55;
    for (i = 2; i <= 3; ++i) begin
      #1;
      `checkh(df.qe[0].arr[i], 7'h70 + 7'(i));
      `checkh(df.ae["k"].arr[i], 7'h60 + 7'(i));
      `checkh(df.au[4].b.y[i], 7'h40 + 7'(i));
    end
    `checkh(df.fixed[2], 7'h01);
    `checkh(df.fixed[3], 7'h55);
  end

  // Elements of associative array members that are forced
  typedef struct {
    logic [6:0] aa[int];
    elem_t ae[string];
    logic flag;
  } assoc_t;
  assoc_t sa;
  logic [6:0] vaa[int];
  elem_t vae[string];
  initial begin
    int i;
    sa.aa[2] = 7'h12;
    sa.aa[3] = 7'h13;
    sa.ae["k"].arr[2] = 7'h22;
    sa.ae["k"].arr[3] = 7'h23;
    vaa[2] = 7'h42;
    vaa[3] = 7'h43;
    vae["k"].arr[2] = 7'h52;
    vae["k"].arr[3] = 7'h53;
    force sa.aa = vaa;
    force sa.ae = vae;
    for (i = 2; i <= 3; ++i) begin
      #1;
      `checkh(sa.aa[i], 7'h40 + 7'(i));
      `checkh(sa.ae["k"].arr[i], 7'h50 + 7'(i));
    end
    `checkh(sa.aa[3], 7'h43);
    `checkh(sa.ae["k"].arr[3], 7'h53);
    sa.aa[3] = 7'h15;
    sa.ae["k"].arr[3] = 7'h25;
    #1;
    `checkh(sa.aa[3], 7'h43);
    `checkh(sa.ae["k"].arr[3], 7'h53);
    release sa.aa;
    release sa.ae;
    #1;
    `checkh(sa.aa[3], 7'h43);
    `checkh(sa.ae["k"].arr[3], 7'h53);
    sa.aa[3] = 7'h16;
    sa.ae["k"].arr[3] = 7'h26;
    #1;
    `checkh(sa.aa[3], 7'h16);
    `checkh(sa.ae["k"].arr[3], 7'h26);
  end

  // Elements of queue and dynamic array members that are forced
  typedef struct {
    logic [6:0] dq[$];
    elem_t eq[$];
    logic [6:0] dd[];
    logic flag;
  } dyn_force_t;
  dyn_force_t sq;
  logic [6:0] vdq[$];
  elem_t veq[$];
  logic [6:0] vdd[];
  initial begin
    sq.dq = '{7'h10, 7'h11};
    sq.eq = '{'{v: 7'h12, arr: '{7'h13, 7'h14}}};
    sq.dd = '{7'h15, 7'h16};
    vdq = '{7'h20, 7'h21};
    veq = '{'{v: 7'h22, arr: '{7'h23, 7'h24}}};
    vdd = '{7'h25, 7'h26};
    force sq.dq = vdq;
    force sq.eq = veq;
    force sq.dd = vdd;
    #1;
    `checkh(sq.dq[1], 7'h21);
    `checkh(sq.dq[$], 7'h21);
    `checkh(sq.eq[0].arr[2], 7'h24);
    `checkh(sq.dd[0], 7'h25);
    sq.dq[0] = 7'h30;
    sq.eq[0].v = 7'h31;
    sq.dd[1] = 7'h32;
    #1;
    `checkh(sq.dq[0], 7'h20);
    `checkh(sq.eq[0].v, 7'h22);
    `checkh(sq.dd[1], 7'h26);
    release sq.dq;
    release sq.eq;
    release sq.dd;
    #1;
    `checkh(sq.dq[0], 7'h20);
    `checkh(sq.eq[0].v, 7'h22);
    `checkh(sq.dd[1], 7'h26);
  end

  typedef struct {
    logic [6:0] m[3:1];
    logic [4:0] m2[1:2][5:3];
    logic [2:0] k;
  } rel_t;

  // Whole array member forced and released
  rel_t r;
  logic [6:0] rm;
  assign rm = r.m[2];
  initial begin
    r.m[1] = 7'h11;
    r.m[2] = 7'h12;
    r.m[3] = 7'h13;
    force r.m = '{7'h53, 7'h52, 7'h51};
    #1;
    `checkh(r.m[1], 7'h51);
    `checkh(rm, 7'h52);
    release r.m;
    #1;
    `checkh(r.m[1], 7'h51);
    `checkh(rm, 7'h52);
    `checkh(r.m[3], 7'h53);
    r.m[1] = 7'h16;
    r.m[2] = 7'h17;
    #1;
    `checkh(r.m[1], 7'h16);
    `checkh(rm, 7'h17);
    `checkh(r.m[3], 7'h53);
  end

  // Elements forced, their row and the whole array member released
  rel_t rr;
  initial begin
    rr.m2[1][4] = 5'h04;
    rr.m2[2][3] = 5'h05;
    rr.m2[2][5] = 5'h06;
    force rr.m2[1][4] = 5'h14;
    force rr.m2[2][3] = 5'h15;
    #1;
    release rr.m2[2];
    #1;
    `checkh(rr.m2[2][3], 5'h15);
    rr.m2[2][3] = 5'h07;
    rr.m2[1][4] = 5'h08;
    #1;
    `checkh(rr.m2[2][3], 5'h07);
    `checkh(rr.m2[1][4], 5'h14);
    release rr.m2;
    #1;
    `checkh(rr.m2[1][4], 5'h14);
    rr.m2[1][4] = 5'h09;
    #1;
    `checkh(rr.m2[1][4], 5'h09);
    `checkh(rr.m2[2][5], 5'h06);
  end

  // Part-select of a member forced, the member and the whole variable released
  rel_t rp;
  initial begin
    rp.m[3] = 7'h53;
    rp.k = 3'h1;
    force rp.k[2:1] = 2'h2;
    #1;
    `checkh(rp.k[2:1], 2'h2);
    release rp.k;
    #1;
    `checkh(rp.k, 3'h5);
    rp.k = 3'h2;
    #1;
    `checkh(rp.k, 3'h2);
    force rp.k[2:1] = 2'h2;
    #1;
    release rp;
    #1;
    `checkh(rp.k, 3'h4);
    `checkh(rp.m[3], 7'h53);
    rp.k = 3'h1;
    #1;
    `checkh(rp.k, 3'h1);
  end

  // Members of an array element forced, the element and then the whole variable released
  typedef struct {
    rel_t e[2:3];
    logic flag;
  } rel_outer_t;
  rel_outer_t ro;
  initial begin
    ro.e[2].k = 3'h1;
    ro.e[3].m[2] = 7'h21;
    ro.e[3].k = 3'h2;
    ro.flag = 1'b0;
    force ro.e[3].m[2] = 7'h61;
    force ro.e[3].k = 3'h5;
    #1;
    release ro.e[3];
    #1;
    `checkh(ro.e[3].m[2], 7'h61);
    `checkh(ro.e[3].k, 3'h5);
    ro.e[3].m[2] = 7'h22;
    ro.e[3].k = 3'h3;
    #1;
    `checkh(ro.e[3].m[2], 7'h22);
    `checkh(ro.e[3].k, 3'h3);
    force ro.e[2].k = 3'h6;
    force ro.flag = 1'b1;
    #1;
    release ro;
    #1;
    `checkh(ro.e[2].k, 3'h6);
    `checkh(ro.flag, 1'b1);
    `checkh(ro.e[3].m[2], 7'h22);
    ro.e[2].k = 3'h4;
    ro.flag = 1'b0;
    #1;
    `checkh(ro.e[2].k, 3'h4);
    `checkh(ro.flag, 1'b0);
    `checkh(ro.e[3].k, 3'h3);
  end

  // Whole variable forced, then a member of an array element, the whole variable released
  rel_outer_t rw;
  rel_outer_t rwv;
  rel_outer_t rwc;
  initial begin
    rwv.e[2].k = 3'h1;
    rwv.e[3].m[2] = 7'h42;
    rwv.e[3].k = 3'h2;
    rwv.flag = 1'b1;
    rw.e[2].k = 3'h7;
    rw.e[3].m[2] = 7'h72;
    rw.e[3].k = 3'h6;
    rw.flag = 1'b0;
    force rw = rwv;
    force rw.e[3].k = 3'h5;
    #1;
    `checkh(rw.e[3].k, 3'h5);
    release rw;
    #1;
    `checkh(rw.e[3].k, 3'h5);
    // Read below the array through a copy, as a direct read is unsupported
    rwc = rw;
    `checkh(rwc.e[2].k, 3'h1);
    `checkh(rwc.e[3].m[2], 7'h42);
    `checkh(rw.flag, 1'b1);
    rw.e[3].k = 3'h3;
    rw.e[2].k = 3'h4;
    #1;
    `checkh(rw.e[3].k, 3'h3);
    rwc = rw;
    `checkh(rwc.e[2].k, 3'h4);
    `checkh(rw.flag, 1'b1);
  end

  // A member forced over a force of a part of it, and the other way, the member released
  typedef struct packed {
    logic [3:0] hi;
    logic [2:0] lo;
  } ov_pk_t;
  typedef struct {
    ov_pk_t p;
    logic [4:0] b;
    logic [6:0] a[2:1];
  } ov_t;
  ov_t ovm;
  ov_t ovs;
  ov_t ovl;
  initial begin
    ovm.p = 7'h11;
    force ovm.p.lo = 3'h5;
    force ovm.p = 7'h2a;
    #1;
    `checkh(ovm.p, 7'h2a);
    release ovm.p;
    #1;
    `checkh(ovm.p, 7'h2a);
    ovs.p = 7'h11;
    force ovs.p = 7'h2a;
    force ovs.p.lo = 3'h5;
    #1;
    release ovs.p;
    #1;
    `checkh(ovs.p, 7'h2d);
    ovl.p = 7'h11;
    for (int i = 0; i < 2; ++i) begin
      force ovl.p.lo = 3'h5;
      force ovl.p = 7'h2a;
    end
    #1;
    release ovl.p;
    #1;
    `checkh(ovl.p, 7'h2a);
  end

  // Whole variable forced over forces of members and of an element, the whole variable released
  ov_t ovw;
  ov_t ovv;
  initial begin
    ovv.p = 7'h33;
    ovv.b = 5'h16;
    ovv.a[2] = 7'h62;
    ovw.p = 7'h11;
    ovw.b = 5'h02;
    ovw.a[2] = 7'h02;
    force ovw.p.lo = 3'h5;
    force ovw.b = 5'h1f;
    force ovw.a[2] = 7'h44;
    force ovw = ovv;
    #1;
    release ovw;
    #1;
    `checkh(ovw.p, 7'h33);
    `checkh(ovw.b, 5'h16);
    `checkh(ovw.a[2], 7'h62);
  end

  // Continuously driven element returns to the driven value
  rel_t rc;
  logic [6:0] drv;
  assign rc.m[1] = drv;
  initial begin
    drv = 7'h31;
    force rc.m[1] = 7'h71;
    #1;
    `checkh(rc.m[1], 7'h71);
    release rc.m;
    #1;
    `checkh(rc.m[1], 7'h31);
  end

  // Forceable struct with an element of its array member forced
  typedef struct {
    logic [6:0] arr[3:2];
    logic flag;
  } fa_t;
  fa_t fe  /*verilator forceable*/;
  initial begin
    fe.arr[2] = 7'h11;
    fe.arr[3] = 7'h22;
    fe.flag = 1'b1;
    force fe.arr[3] = 7'h55;
    #1;
    `checkh(fe.arr[3], 7'h55);
    `checkh(fe.arr[2], 7'h11);
    `checkh(fe.flag, 1'b1);
    release fe.arr[3];
    #1;
    `checkh(fe.arr[3], 7'h55);
    `checkh(fe.flag, 1'b1);
    fe.arr[3] = 7'h23;
    #1;
    `checkh(fe.arr[3], 7'h23);
  end

  // Forceable struct with an array member, read with constant and non-constant indices, and
  // forced as a whole
  fa_t fa  /*verilator forceable*/;
  fa_t fav;
  logic [6:0] qfa;
  int ifa;
  assign qfa = fa.arr[3];
  initial begin
    fa.arr[2] = 7'h11;
    fa.arr[3] = 7'h22;
    fa.flag = 1'b1;
    fav.arr[2] = 7'h33;
    fav.arr[3] = 7'h44;
    fav.flag = 1'b0;
    ifa = 2;
    #1;
    `checkh(qfa, 7'h22);
    `checkh(fa.arr[3], 7'h22);
    `checkh(fa.arr[ifa], 7'h11);
    `checkh(fa.flag, 1'b1);
    force fa = fav;
    #1;
    `checkh(qfa, 7'h44);
    `checkh(fa.arr[3], 7'h44);
    `checkh(fa.arr[ifa], 7'h33);
    `checkh(fa.flag, 1'b0);
    release fa;
    #1;
    `checkh(qfa, 7'h44);
    `checkh(fa.arr[ifa], 7'h33);
  end

  // Forceable struct forced as a whole, beside a force of an element that is not executed
  fa_t fn  /*verilator forceable*/;
  fa_t fnv;
  bit fnNever;
  initial begin
    fn.arr[3] = 7'h11;
    fnv.arr[3] = 7'h22;
    force fn = fnv;
    #1;
    `checkh(fn.arr[3], 7'h22);
    if (fnNever) force fn.arr[3] = 7'h33;
  end

  // Forceable struct forced as a whole and at an element, the newer force is read and kept
  fa_t fo  /*verilator forceable*/;
  fa_t fov;
  initial begin
    fo.arr[2] = 7'h10;
    fo.arr[3] = 7'h11;
    fov.arr[2] = 7'h20;
    fov.arr[3] = 7'h22;
    force fo = fov;
    #1;
    `checkh(fo.arr[3], 7'h22);
    force fo.arr[3] = 7'h33;
    #1;
    `checkh(fo.arr[3], 7'h33);
    `checkh(fo.arr[2], 7'h20);
    force fo = fov;
    #1;
    `checkh(fo.arr[3], 7'h22);
    release fo;
    #1;
    `checkh(fo.arr[3], 7'h22);
    `checkh(fo.arr[2], 7'h20);
    fo.arr[3] = 7'h44;
    #1;
    `checkh(fo.arr[3], 7'h44);
    force fo.arr[3] = 7'h55;
    force fo = fov;
    #1;
    `checkh(fo.arr[3], 7'h22);
    release fo;
    #1;
    `checkh(fo.arr[3], 7'h22);
  end

  // Forced member written through a write-only reference
  typedef struct {
    logic [6:0] a;
    logic [3:0] b;
  } rf_t;
  rf_t rf;
  task automatic setRef(ref logic [6:0] v);
    v = 7'h77;
  endtask
  initial begin
    rf.a = 7'h01;
    force rf.a = 7'h2a;
    #1;
    setRef(rf.a);
    #1;
    `checkh(rf.a, 7'h2a);
    release rf.a;
    #1;
    `checkh(rf.a, 7'h2a);
    setRef(rf.a);
    #1;
    `checkh(rf.a, 7'h77);
  end

  // Members and elements forced, the variable and a nested member released at several sites:
  // the initial process, a task, a function and a clocked process
  typedef struct {
    logic [6:0] x;
    logic [6:0] y[3];
  } mn_in_t;
  typedef struct {
    logic [6:0] a;
    logic [3:0] b;
    mn_in_t n;
    logic [6:0] c[2];
  } mn_t;
  mn_t mn;
  mn_t mnv;
  logic mnClk = 1'b0;
  logic mnRel = 1'b0;
  task automatic mnReleaseTask();
    release mn;
  endtask
  function automatic void mnReleaseFunc();
    release mn;
  endfunction
  always @(posedge mnClk) if (mnRel) release mn;
  initial begin
    mn.a = 7'h01;
    mn.b = 4'h2;
    mn.n.x = 7'h03;
    mn.n.y[0] = 7'h04;
    mn.n.y[1] = 7'h05;
    mn.n.y[2] = 7'h06;
    mn.c[0] = 7'h07;
    mn.c[1] = 7'h08;
    force mn.a = 7'h11;
    force mn.b = 4'h9;
    force mn.n.x = 7'h13;
    force mn.n.y[1] = 7'h14;
    force mn.c[1] = 7'h15;
    #1;
    release mn;
    mn.a = 7'h21;
    mn.n.y[1] = 7'h24;
    #1;
    `checkh(mn.a, 7'h21);
    `checkh(mn.b, 4'h9);
    `checkh(mn.n.x, 7'h13);
    `checkh(mn.n.y[0], 7'h04);
    `checkh(mn.n.y[1], 7'h24);
    `checkh(mn.c[0], 7'h07);
    `checkh(mn.c[1], 7'h15);
    force mn.b = 4'h5;
    force mn.n.y[2] = 7'h16;
    #1;
    mnReleaseTask();
    mn.b = 4'h6;
    #1;
    `checkh(mn.b, 4'h6);
    `checkh(mn.n.y[2], 7'h16);
    force mn.n.x = 7'h17;
    force mn.c[0] = 7'h18;
    #1;
    release mn.n;
    mn.n.x = 7'h27;
    mn.c[0] = 7'h28;
    #1;
    `checkh(mn.n.x, 7'h27);
    `checkh(mn.c[0], 7'h18);
    mnReleaseFunc();
    mn.c[0] = 7'h29;
    #1;
    `checkh(mn.c[0], 7'h29);
    force mn.a = 7'h19;
    force mn.n.y[0] = 7'h1a;
    mnRel = 1'b1;
    #1;
    mnClk = 1'b1;
    #1;
    mnRel = 1'b0;
    mn.a = 7'h2a;
    mn.n.y[0] = 7'h2b;
    #1;
    `checkh(mn.a, 7'h2a);
    `checkh(mn.n.y[0], 7'h2b);
    `checkh(mn.n.y[2], 7'h16);
    // The whole variable also forced, then members over it
    mnv.a = 7'h31;
    mnv.b = 4'h3;
    mnv.n.x = 7'h33;
    mnv.n.y[0] = 7'h34;
    mnv.n.y[1] = 7'h35;
    mnv.n.y[2] = 7'h36;
    mnv.c[0] = 7'h37;
    mnv.c[1] = 7'h38;
    force mn.n.x = 7'h41;
    force mn = mnv;
    force mn.b = 4'hc;
    force mn.c[1] = 7'h42;
    #1;
    `checkh(mn.b, 4'hc);
    release mn;
    mn.a = 7'h51;
    #1;
    `checkh(mn.a, 7'h51);
    `checkh(mn.b, 4'hc);
    `checkh(mn.n.x, 7'h33);
    `checkh(mn.n.y[2], 7'h36);
    `checkh(mn.c[0], 7'h37);
    `checkh(mn.c[1], 7'h42);
  end

  // Forceable struct with elements forced, released as a whole at two sites
  fa_t fr  /*verilator forceable*/;
  fa_t frv;
  initial begin
    fr.arr[2] = 7'h01;
    fr.arr[3] = 7'h02;
    fr.flag = 1'b0;
    frv.arr[2] = 7'h21;
    frv.arr[3] = 7'h22;
    frv.flag = 1'b1;
    force fr.arr[2] = 7'h11;
    force fr.arr[3] = 7'h12;
    #1;
    release fr;
    fr.arr[2] = 7'h13;
    #1;
    `checkh(fr.arr[2], 7'h13);
    `checkh(fr.arr[3], 7'h12);
    force fr = frv;
    #1;
    force fr.arr[3] = 7'h14;
    #1;
    release fr;
    #1;
    `checkh(fr.arr[2], 7'h21);
    `checkh(fr.arr[3], 7'h14);
    `checkh(fr.flag, 1'b1);
  end

  // Forceable struct forced as a whole and then at an element in one time step: the newer
  // element force is read and kept on release.  Then released and an element forced in one
  // time step: the element force stays
  fa_t fs  /*verilator forceable*/;
  fa_t fsv;
  initial begin
    fs.arr[2] = 7'h01;
    fs.arr[3] = 7'h02;
    fs.flag = 1'b0;
    fsv.arr[2] = 7'h21;
    fsv.arr[3] = 7'h22;
    fsv.flag = 1'b1;
    force fs = fsv;
    force fs.arr[3] = 7'h14;
    #1;
    `checkh(fs.arr[3], 7'h14);
    `checkh(fs.arr[2], 7'h21);
    release fs;
    #1;
    `checkh(fs.arr[3], 7'h14);
    `checkh(fs.arr[2], 7'h21);
    `checkh(fs.flag, 1'b1);
    force fs = fsv;
    #1;
    release fs;
    force fs.arr[2] = 7'h15;
    #1;
    `checkh(fs.arr[2], 7'h15);
    `checkh(fs.arr[3], 7'h22);
    fs.arr[2] = 7'h0f;
    fs.arr[3] = 7'h0e;
    #1;
    `checkh(fs.arr[2], 7'h15);
    `checkh(fs.arr[3], 7'h0e);
  end

  // Continuously driven struct, a member forced between forces of two elements of another
  // member, the array member released, then the struct
  rel_t cd;
  logic [6:0] cdm1;
  logic [6:0] cdm2;
  logic [2:0] cdk;
  assign cd.m[1] = cdm1;
  assign cd.m[2] = cdm2;
  assign cd.k = cdk;
  initial begin
    cdm1 = 7'h01;
    cdm2 = 7'h02;
    cdk = 3'h3;
    force cd.m[1] = 7'h11;
    force cd.k = 3'h4;
    force cd.m[2] = 7'h12;
    #1;
    `checkh(cd.m[1], 7'h11);
    `checkh(cd.m[2], 7'h12);
    release cd.m;
    #1;
    `checkh(cd.m[1], 7'h01);
    `checkh(cd.m[2], 7'h02);
    `checkh(cd.k, 3'h4);
    force cd.m[1] = 7'h13;
    #1;
    release cd.m;
    release cd;
    #1;
    `checkh(cd.m[1], 7'h01);
    `checkh(cd.k, 3'h3);
  end

  // Members forced, the variable released from a combinational process and from the initial
  // process
  typedef struct {
    logic [6:0] a;
    logic [6:0] b;
    logic [6:0] c;
  } cb_t;
  cb_t cb;
  logic cbRel = 1'b0;
  logic [6:0] cbSeen;
  // verilator lint_off LATCH
  always @* if (cbRel) release cb;
  // verilator lint_on LATCH
  always @* cbSeen = cb.b;
  initial begin
    cb.a = 7'h01;
    cb.b = 7'h02;
    cb.c = 7'h03;
    force cb.a = 7'h11;
    force cb.b = 7'h12;
    #1;
    `checkh(cbSeen, 7'h12);
    release cb;
    cb.a = 7'h21;
    #1;
    `checkh(cb.a, 7'h21);
    `checkh(cb.b, 7'h12);
    `checkh(cbSeen, 7'h12);
    force cb.b = 7'h13;
    force cb.c = 7'h14;
    cbRel = 1'b1;
    #1;
    `checkh(cb.b, 7'h13);
    `checkh(cb.c, 7'h14);
    `checkh(cbSeen, 7'h13);
    cb.b = 7'h25;
    #1;
    `checkh(cb.b, 7'h25);
    `checkh(cbSeen, 7'h25);
  end

  // Elements forced out of declaration order, with forces of another member between them, the
  // array member released at two sites
  typedef struct {
    logic [7:0] a[4];
    logic [7:0] b;
  } od_t;
  od_t od;
  initial begin
    od.a[0] = 8'h30;
    od.a[1] = 8'h31;
    od.a[2] = 8'h32;
    od.a[3] = 8'h33;
    od.b = 8'h3b;
    force od.a[3] = 8'h43;
    force od.b = 8'h4b;
    force od.a[2] = 8'h42;
    force od.b = 8'h5b;
    force od.a[1] = 8'h41;
    force od.a[0] = 8'h40;
    #1;
    `checkh(od.a[0], 8'h40);
    `checkh(od.a[3], 8'h43);
    `checkh(od.b, 8'h5b);
    release od.a;
    od.a[0] = 8'h20;
    #1;
    `checkh(od.a[0], 8'h20);
    `checkh(od.a[1], 8'h41);
    `checkh(od.a[3], 8'h43);
    `checkh(od.b, 8'h5b);
    force od.a[3] = 8'h53;
    #1;
    `checkh(od.a[3], 8'h53);
    release od.a;
    od.a[2] = 8'h22;
    #1;
    `checkh(od.a[2], 8'h22);
    `checkh(od.a[3], 8'h53);
    `checkh(od.b, 8'h5b);
  end

  // Two members with elements forced, each released at two sites
  typedef struct {logic [7:0] x[2];} tw_in_t;
  typedef struct {
    tw_in_t a;
    tw_in_t b;
  } tw_t;
  tw_t tw;
  initial begin
    tw.a.x[0] = 8'h00;
    tw.b.x[1] = 8'h01;
    force tw.a.x[0] = 8'h10;
    force tw.a.x[1] = 8'h11;
    force tw.b.x[0] = 8'h20;
    force tw.b.x[1] = 8'h21;
    #1;
    release tw.a;
    release tw.b;
    tw.a.x[0] = 8'h30;
    #1;
    `checkh(tw.a.x[0], 8'h30);
    `checkh(tw.a.x[1], 8'h11);
    `checkh(tw.b.x[0], 8'h20);
    force tw.a.x[1] = 8'h31;
    force tw.b.x[0] = 8'h40;
    #1;
    release tw.a;
    release tw.b;
    tw.b.x[1] = 8'h41;
    #1;
    `checkh(tw.a.x[1], 8'h31);
    `checkh(tw.b.x[0], 8'h40);
    `checkh(tw.b.x[1], 8'h41);
  end

  // Instances of one module with different elements forced, each released at two sites
  sub u0 ();
  sub u1 ();
  initial begin
    force u1.s.a[2] = 8'h82;
    #1;
    `checkh(u0.s.a[1], 8'h71);
    `checkh(u0.s.a[2], 8'h12);
    `checkh(u1.s.a[2], 8'h82);
    #2;
    `checkh(u0.s.a[1], 8'h71);
    `checkh(u1.s.a[1], 8'h71);
    `checkh(u1.s.a[2], 8'h82);
    u1.s.a[2] = 8'h92;
    #3;
    `checkh(u0.s.a[0], 8'h20);
    `checkh(u0.s.a[1], 8'h72);
    `checkh(u1.s.a[1], 8'h72);
    `checkh(u1.s.a[2], 8'h92);
  end

  // Static class property with elements forced, released at two sites
  initial begin
    Cls::s.a[1] = 8'h11;
    Cls::s.a[2] = 8'h22;
    force Cls::s.a[1] = 8'h77;
    force Cls::s.a[2] = 8'h88;
    #1;
    `checkh(Cls::s.a[1], 8'h77);
    release Cls::s;
    Cls::s.a[2] = 8'h99;
    #1;
    `checkh(Cls::s.a[1], 8'h77);
    `checkh(Cls::s.a[2], 8'h99);
    force Cls::s.a[1] = 8'h66;
    force Cls::s.a[2] = 8'h55;
    #1;
    release Cls::s;
    #1;
    `checkh(Cls::s.a[1], 8'h66);
    `checkh(Cls::s.a[2], 8'h55);
  end

  // Members forced, the variable released from two combinational processes
  typedef struct {
    logic [7:0] a;
    logic [7:0] b;
    logic [7:0] c;
  } cc_t;
  cc_t cc;
  logic ccRel = 1'b0;
  logic ccRel2 = 1'b0;
  logic [7:0] ccSeen;
  // verilator lint_off LATCH
  // verilator lint_off MULTIDRIVEN
  always_comb if (ccRel) release cc;
  always_comb if (ccRel2) release cc;
  // verilator lint_on LATCH
  always_comb ccSeen = cc.b;
  initial begin
    cc.a = 8'h01;
    cc.b = 8'h02;
    cc.c = 8'h03;
    force cc.a = 8'h55;
    force cc.b = 8'h66;
    #1;
    `checkh(ccSeen, 8'h66);
    ccRel = 1'b1;
    #1;
    `checkh(cc.a, 8'h55);
    `checkh(cc.b, 8'h66);
    `checkh(cc.c, 8'h03);
    `checkh(ccSeen, 8'h66);
    cc.b = 8'h12;
    #1;
    `checkh(cc.b, 8'h12);
    `checkh(ccSeen, 8'h12);
    ccRel = 1'b0;
    force cc.b = 8'h67;
    #1;
    `checkh(ccSeen, 8'h67);
    ccRel2 = 1'b1;
    #1;
    `checkh(cc.b, 8'h67);
    `checkh(ccSeen, 8'h67);
    cc.b = 8'h13;
    #1;
    `checkh(cc.b, 8'h13);
    `checkh(ccSeen, 8'h13);
  end
  // verilator lint_on MULTIDRIVEN

  // After every case
  initial begin
    #40;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
