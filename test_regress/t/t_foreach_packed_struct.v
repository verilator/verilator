// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  typedef struct packed {
    logic flag;
    logic [5:0] count;
  } value_t;

  value_t v;
  value_t [1:0] p;  // packed array of packed structs
  value_t u [2];  // unpacked array of packed structs
  value_t q [$];  // queue of packed structs
  value_t d [];  // dynamic array of packed structs
  value_t a [int];  // associative array of packed structs
  int acc;
  int n;
  int sum;

  initial begin
    v = 7'b1010011;
    acc = 0;
    // Reads bits from MSB (index 6) to LSB (index 0)
    foreach (v[i]) acc = 2 * acc + v[i];
    `checkd(acc, 83);

    // Each struct contributes 7 bits as an inner dimension. Every element holds v,
    // so sum of bit j at position j is v for each element: 2 * 83 = 166.
    p[0] = v;
    p[1] = v;
    sum = 0;
    foreach (p[i, j]) sum += int'(p[i][j]) << j;
    `checkd(sum, 166);
    u[0] = v;
    u[1] = v;
    sum = 0;
    foreach (u[i, j]) sum += int'(u[i][j]) << j;
    `checkd(sum, 166);
    q.push_back(v);
    q.push_back(v);
    sum = 0;
    foreach (q[i, j]) sum += int'(q[i][j]) << j;
    `checkd(sum, 166);
    d = new[2];
    d[0] = v;
    d[1] = v;
    sum = 0;
    foreach (d[i, j]) sum += int'(d[i][j]) << j;
    `checkd(sum, 166);
    a[0] = v;
    a[1] = v;
    sum = 0;
    foreach (a[k, j]) sum += int'(a[k][j]) << j;
    `checkd(sum, 166);
    n = 0;
    foreach (u[, j]) n++;
    `checkd(n, 7);

    $display("*-* All Finished *-*");
    $finish;
  end
endmodule
