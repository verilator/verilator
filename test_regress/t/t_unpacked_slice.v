// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t (
    input clk
);

  parameter int sliceddn[4:-3] = '{'h100, 'h101, 'h102, 'h103, 'h104, 'h105, 'h106, 'h107};
  parameter int slicedup[-3:4] = '{'h100, 'h101, 'h102, 'h103, 'h104, 'h105, 'h106, 'h107};
  int alldn[7:0];
  int allup[0:7];
  int twodn[1:0];
  int twoup[0:1];

  initial begin
    `checkh(sliceddn[4], 'h100);
    alldn[7:0] = sliceddn[4:-3];
    `checkh(alldn[7], 'h100);
    alldn[7:0] = sliceddn[-3+:8];  // down: lsb/lo +: width
    `checkh(alldn[7], 'h100);
    alldn[7:0] = sliceddn[4-:8];  // down: msb/hi -: width
    `checkh(alldn[7], 'h100);
    twodn[1:0] = sliceddn[3:2];
    `checkh(twodn[1], 'h101);
    `checkh(twodn[0], 'h102);
    twodn[1:0] = sliceddn[1+:2];
    `checkh(twodn[1], 'h102);
    `checkh(twodn[0], 'h103);
    twodn[1:0] = sliceddn[1-:2];
    `checkh(twodn[1], 'h103);
    `checkh(twodn[0], 'h104);

    `checkh(slicedup[4], 'h107);
    allup[0:7] = slicedup[-3:4];
    `checkh(alldn[7], 'h100);
    allup[0:7] = slicedup[-3+:8];  // up: msb/lo +: width
    `checkh(alldn[7], 'h100);
    allup[0:7] = slicedup[4-:8];  // up: lsb/hi -: width
    `checkh(alldn[7], 'h100);
    twoup[0:1] = slicedup[2:3];
    `checkh(twoup[1], 'h106);
    `checkh(twoup[0], 'h105);
    twoup[0:1] = slicedup[1+:2];
    `checkh(twoup[1], 'h105);
    `checkh(twoup[0], 'h104);
    twoup[0:1] = slicedup[1-:2];
    `checkh(twoup[1], 'h104);
    `checkh(twoup[0], 'h103);

  end

  // Assignment reading the array it writes uses the original values
  initial begin
    int v[1:3];
    v = '{1, 5, 2};
    v = '{v[3], v[2], v[1]};
    `checkh(v[1], 2);
    `checkh(v[2], 5);
    `checkh(v[3], 1);
    v = '{v[2], v[1], v[3]};
    `checkh(v[1], 5);
    `checkh(v[2], 2);
    `checkh(v[3], 1);
    v = '{v[3], v[1], v[2]};
    `checkh(v[1], 1);
    `checkh(v[2], 5);
    `checkh(v[3], 2);
  end

  initial begin
    logic [6:0] r[2:5];
    r = '{7'h11, 7'h22, 7'h33, 7'h44};
    r = '{r[5], r[4], r[3], r[2]};
    `checkh(r[2], 7'h44);
    `checkh(r[3], 7'h33);
    `checkh(r[4], 7'h22);
    `checkh(r[5], 7'h11);
  end

  initial begin
    int w[0:3];
    int x[4:0];
    w = '{10, 20, 30, 40};
    w[1:3] = w[0:2];
    `checkh(w[0], 10);
    `checkh(w[1], 10);
    `checkh(w[2], 20);
    `checkh(w[3], 30);
    w = '{10, 20, 30, 40};
    w[0:2] = w[1:3];
    `checkh(w[0], 20);
    `checkh(w[1], 30);
    `checkh(w[2], 40);
    `checkh(w[3], 40);
    x = '{1, 2, 3, 4, 5};
    x[3:1] = x[4:2];
    `checkh(x[4], 1);
    `checkh(x[3], 1);
    `checkh(x[2], 2);
    `checkh(x[1], 3);
    `checkh(x[0], 5);
  end

  initial begin
    int nest[1:2][1:3];
    nest = '{'{1, 5, 2}, '{3, 6, 4}};
    nest[1] = '{nest[1][3], nest[1][2], nest[1][1]};
    `checkh(nest[1][1], 2);
    `checkh(nest[1][2], 5);
    `checkh(nest[1][3], 1);
    nest = '{nest[2], nest[1]};
    `checkh(nest[1][1], 3);
    `checkh(nest[1][2], 6);
    `checkh(nest[1][3], 4);
    `checkh(nest[2][1], 2);
    `checkh(nest[2][2], 5);
    `checkh(nest[2][3], 1);
  end

  initial begin
    int src[1:3];
    int dst[1:3];
    src = '{1, 5, 2};
    dst = '{src[3], src[2], src[1]};
    `checkh(dst[1], 2);
    `checkh(dst[3], 1);
    `checkh(src[1], 1);
    `checkh(src[3], 2);
  end

  initial begin
    int dyn[][1:3];
    int q[$][1:3];
    int assoc[string][1:3];
    int i;
    i = 0;
    dyn = new[1];
    dyn[i] = '{1, 5, 2};
    dyn[i] = '{dyn[i][3], dyn[i][2], dyn[i][1]};
    `checkh(dyn[0][1], 2);
    `checkh(dyn[0][2], 5);
    `checkh(dyn[0][3], 1);
    q.push_back('{1, 5, 2});
    q[i] = '{q[i][3], q[i][2], q[i][1]};
    `checkh(q[0][1], 2);
    `checkh(q[0][2], 5);
    `checkh(q[0][3], 1);
    assoc["a"] = '{1, 5, 2};
    assoc["a"] = '{assoc["a"][3], assoc["a"][2], assoc["a"][1]};
    `checkh(assoc["a"][1], 2);
    `checkh(assoc["a"][2], 5);
    `checkh(assoc["a"][3], 1);
  end

  initial begin
    int a[1:2][1:3];
    int sel;
    sel = 1;
    a = '{'{2, 5, 7}, '{3, 6, 4}};
    // The destination is selected by an element of the array being written
    a[a[1][1] - 1] = '{a[2][1], a[2][2], a[2][3]};
    `checkh(a[1][1], 3);
    `checkh(a[1][2], 6);
    `checkh(a[1][3], 4);
    `checkh(a[2][1], 3);
    a[1] = sel == 1 ? '{a[1][3], a[1][2], a[1][1]} : a[2];
    `checkh(a[1][1], 4);
    `checkh(a[1][2], 6);
    `checkh(a[1][3], 3);
  end

  class Cls;
    int arr[1:3];
  endclass

  initial begin
    Cls c;
    Cls d;
    c = new;
    d = c;
    c.arr = '{1, 5, 2};
    c.arr = '{d.arr[3], d.arr[2], d.arr[1]};
    `checkh(c.arr[1], 2);
    `checkh(c.arr[2], 5);
    `checkh(c.arr[3], 1);
  end

  int nbaup[0:3];
  int nbadn[6:1];
  int nbasrc[3:0];
  int cyc = 0;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 0) begin
      nbaup = '{1, 2, 3, 4};
      nbadn[4:1] = nbaup;  // Reversed direction
      `checkh(nbadn[4], 'h1);
      `checkh(nbadn[1], 'h4);
      nbadn[6:5] <= nbaup[2:3];
    end
    if (cyc == 1) begin
      `checkh(nbadn[6], 'h3);
      `checkh(nbadn[5], 'h4);
      nbasrc[3:2] <= nbadn[6:5];
    end
    if (cyc == 2) begin
      `checkh(nbasrc[3], 'h3);
      `checkh(nbasrc[2], 'h4);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
