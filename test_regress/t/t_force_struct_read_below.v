// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t;
  // Reads of paths below a forced path of a struct see its force

  typedef struct {logic [7:0] arr[2];} in_t;
  typedef struct {
    in_t in;
    logic [7:0] b;
  } s_t;

  // A member forced and released, an element below it read before, during and after
  s_t sa;
  in_t va;
  initial begin
    sa.in.arr[1] = 8'h22;
    va.arr[1] = 8'ha2;
    `checkh(sa.in.arr[1], 8'h22);
    force sa.in = va;
    #1;
    `checkh(sa.in.arr[1], 8'ha2);
    va.arr[1] = 8'hb3;
    #1;
    `checkh(sa.in.arr[1], 8'hb3);
    sa.in.arr[1] = 8'h44;
    #1;
    `checkh(sa.in.arr[1], 8'hb3);
    release sa.in;
    #1;
    `checkh(sa.in.arr[1], 8'hb3);
    sa.in.arr[1] = 8'h55;
    #1;
    `checkh(sa.in.arr[1], 8'h55);
  end

  // The whole variable forced, an element and a member below it read
  typedef struct {
    logic [7:0] arr[2];
    logic [7:0] x;
  } inx_t;
  typedef struct {
    inx_t in;
    logic [7:0] b;
  } sx_t;
  sx_t sw;
  sx_t vw;
  initial begin
    sw.in.arr[1] = 8'h22;
    sw.in.x = 8'h23;
    vw.in.arr[1] = 8'ha2;
    vw.in.x = 8'ha3;
    force sw = vw;
    #1;
    `checkh(sw.in.arr[1], 8'ha2);
    `checkh(sw.in.x, 8'ha3);
    release sw;
    #1;
    `checkh(sw.in.arr[1], 8'ha2);
    `checkh(sw.in.x, 8'ha3);
  end

  // A member forced, a member below it read
  sx_t sm;
  inx_t vm;
  initial begin
    sm.in.x = 8'h22;
    vm.x = 8'ha2;
    force sm.in = vm;
    #1;
    `checkh(sm.in.x, 8'ha2);
    release sm.in;
    #1;
    `checkh(sm.in.x, 8'ha2);
  end

  // Three levels: an element and a member two levels below the forced member
  typedef struct {
    logic [7:0] arr[3];
    logic [7:0] x;
  } c_t;
  typedef struct {
    c_t c;
    logic [7:0] y;
  } b_t;
  typedef struct {
    b_t b;
    logic [7:0] z;
  } a_t;
  a_t s3;
  b_t v3;
  initial begin
    s3.b.c.arr[2] = 8'h22;
    s3.b.c.x = 8'h33;
    v3.c.arr[2] = 8'ha2;
    v3.c.x = 8'hb3;
    force s3.b = v3;
    #1;
    `checkh(s3.b.c.arr[2], 8'ha2);
    `checkh(s3.b.c.x, 8'hb3);
    release s3.b;
    #1;
    `checkh(s3.b.c.arr[2], 8'ha2);
    `checkh(s3.b.c.x, 8'hb3);
  end

  // A packed array below the forced member, read at an element and a part-select
  typedef struct {logic [3:0][7:0] parr;} pin_t;
  typedef struct {
    pin_t in;
    logic [7:0] b;
  } ps_t;
  ps_t sp;
  pin_t vp;
  initial begin
    sp.in.parr = 32'h11223344;
    vp.parr = 32'haabbccdd;
    force sp.in = vp;
    #1;
    `checkh(sp.in.parr[1], 8'hcc);
    `checkh(sp.in.parr[3][3:0], 4'ha);
    release sp.in;
    #1;
    `checkh(sp.in.parr[1], 8'hcc);
  end

  // An array of structs below the forced member
  typedef struct {logic [7:0] x;} e_t;
  typedef struct {e_t e[2];} ein_t;
  typedef struct {
    ein_t in;
    logic [7:0] b;
  } es_t;
  es_t se;
  ein_t ve;
  initial begin
    se.in.e[1].x = 8'h22;
    ve.e[1].x = 8'ha2;
    force se.in = ve;
    #1;
    `checkh(se.in.e[1].x, 8'ha2);
    release se.in;
    #1;
    `checkh(se.in.e[1].x, 8'ha2);
  end

  // Queue and associative array elements below the forced member
  typedef struct {
    logic [7:0] q[$];
    logic [7:0] aa[int];
  } qin_t;
  typedef struct {
    qin_t in;
    logic [7:0] b;
  } qs_t;
  qs_t sq;
  qin_t vq;
  initial begin
    sq.in.q.push_back(8'h22);
    sq.in.aa[5] = 8'h33;
    vq.q.push_back(8'ha2);
    vq.aa[5] = 8'hb3;
    force sq.in = vq;
    #1;
    `checkh(sq.in.q[0], 8'ha2);
    `checkh(sq.in.aa[5], 8'hb3);
    release sq.in;
    #1;
    `checkh(sq.in.q[0], 8'ha2);
    `checkh(sq.in.aa[5], 8'hb3);
  end

  // An element forced, then the member above it: the newer force is read
  s_t so;
  in_t vo;
  initial begin
    so.in.arr[1] = 8'h22;
    vo.arr[1] = 8'ha2;
    force so.in.arr[1] = 8'h77;
    #1;
    `checkh(so.in.arr[1], 8'h77);
    force so.in = vo;
    #1;
    `checkh(so.in.arr[1], 8'ha2);
    release so.in;
    #1;
    `checkh(so.in.arr[1], 8'ha2);
  end

  // A member forced, then an element below it: the newer force is read, and once it is released
  // the force of the member again
  s_t si;
  in_t vi;
  initial begin
    si.in.arr[1] = 8'h22;
    vi.arr[1] = 8'ha2;
    force si.in = vi;
    force si.in.arr[1] = 8'h77;
    #1;
    `checkh(si.in.arr[1], 8'h77);
    release si.in.arr[1];
    #1;
    `checkh(si.in.arr[1], 8'ha2);
    release si.in;
    #1;
    `checkh(si.in.arr[1], 8'ha2);
  end

  // Continuously driven member, forced and released
  s_t sd;
  in_t dd;
  in_t vd;
  assign sd.in = dd;
  initial begin
    dd.arr[1] = 8'h22;
    vd.arr[1] = 8'ha2;
    #1;
    force sd.in = vd;
    #1;
    `checkh(sd.in.arr[1], 8'ha2);
    release sd.in;
    #1;
    `checkh(sd.in.arr[1], 8'h22);
  end

  // Read by a clocked and a combinational process
  s_t sk;
  in_t vk;
  logic clk = 1'b0;
  logic [7:0] skq;
  logic [7:0] skc;
  always #1 clk = ~clk;
  always @(posedge clk) skq <= sk.in.arr[1];
  always_comb skc = sk.in.arr[1];
  initial begin
    sk.in.arr[1] = 8'h22;
    vk.arr[1] = 8'ha2;
    #3;
    force sk.in = vk;
    #4;
    `checkh(skq, 8'ha2);
    `checkh(skc, 8'ha2);
    release sk.in;
    sk.in.arr[1] = 8'h55;
    #4;
    `checkh(skq, 8'h55);
    `checkh(skc, 8'h55);
  end

  // A two-dimensional unpacked array below the forced member
  typedef struct {logic [7:0] m[2][3];} min_t;
  typedef struct {
    min_t in;
    logic [7:0] b;
  } ms_t;
  ms_t s2;
  min_t v2;
  initial begin
    s2.in.m[1][2] = 8'h22;
    v2.m[1][2] = 8'ha2;
    force s2.in = v2;
    #1;
    `checkh(s2.in.m[1][2], 8'ha2);
    release s2.in;
    #1;
    `checkh(s2.in.m[1][2], 8'ha2);
  end

  // Members below a forced element, and below a whole forced variable, read by continuous
  // assignments
  typedef struct {
    struct {logic [6:0] value;} arr[3:2];
    logic flag;
  } st_t;
  st_t sc;
  st_t sf;
  logic [6:0] qc;
  logic [6:0] qf;
  assign qc = sc.arr[3].value;
  assign qf = sf.arr[2].value;
  initial begin
    sc.arr[2].value = 7'h12;
    sc.arr[3].value = 7'h13;
    sf.arr[2].value = 7'h22;
    #1;
    `checkh(qc, 7'h13);
    `checkh(qf, 7'h22);
    force sc.arr[3] = sc.arr[2];
    force sf = sc;
    #1;
    `checkh(qc, 7'h12);
    `checkh(qf, 7'h12);
    sc.arr[2].value = 7'h32;
    #1;
    `checkh(qc, 7'h32);
    `checkh(qf, 7'h32);
  end

  // Reads below a forced member in an index of another, and as adjacent arguments
  typedef struct {
    logic [7:0] m[2];
    logic [7:0] n[2];
    logic i;
  } ix_t;
  typedef struct {
    ix_t in;
    logic [7:0] b;
  } xs_t;
  xs_t sx;
  ix_t vx;
  logic [7:0] qx;
  string str;
  initial begin
    sx.in.m[0] = 8'h01;
    sx.in.m[1] = 8'h22;
    sx.in.n[0] = 8'h01;
    sx.in.n[1] = 8'h48;
    sx.in.i = 1'b1;
    vx.m[0] = 8'h00;
    vx.m[1] = 8'h33;
    vx.n[0] = 8'h55;
    vx.n[1] = 8'h66;
    vx.i = 1'b0;
    force sx.in = vx;
    #1;
    qx = sx.in.n[sx.in.i];
    `checkh(qx, 8'h55);
    `checkh(sx.in.m[1'(sx.in.m[0])], 8'h00);
    `checkh(sx.in.n[1'(sx.in.m[1])], 8'h66);
    $sformat(str, "%h %h %h", sx.in.n[0], sx.in.m[sx.in.i], sx.in.m[1]);
    `checks(str, "55 00 33");
  end

  initial begin
    #20;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
