// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t(output int y, output int o);
  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  bit [1:0] sel;
  int a;
  int b;
  int n;
  always @(negedge clk) begin
    sel <= cyc[1:0];
    a <= cyc * 3 + 1;
    b <= cyc * 5 + 2;
    n <= cyc % 4;
  end

  int acc;
  int z;
  int q;
  int arr[0:3];
  bit gclk;
  int r;

  always @(posedge clk) begin
    if (sel[0]) begin
      z = a + cyc;
      q = b - cyc;
    end else begin
      z = b + cyc;
      q = a - cyc;
    end
    case (sel)
      2'd0: acc = a + 1;
      2'd1: acc = a + 2;
      2'd2: acc = a + 3;
      default: acc = a + 4;
    endcase
    acc += z ^ q;
    for (int i = 0; i < n; ++i) acc += i;
    repeat (3) acc ^= a;
    foreach (arr[i]) begin
      arr[i] = acc + i;
      acc += arr[i];
    end
    gclk = acc[0] ^ a[0];
  end

  always @(posedge gclk) r <= acc;
  assign y = acc ^ z ^ q;
  assign o = r;

  int sum = 0;
  int checks = 0;
  always @(posedge clk) begin
    if ($isunknown(y) || $isunknown(o)) begin
      $write("%%Error: unknown output at cycle %0d\n", cyc);
      $stop;
    end
    sum <= sum + y + o;
    checks <= checks + 1;
    if (checks == 400) begin
      $write("*-* All Finished *-*\n");
      $write("SUM %0d\n", sum);
      $finish;
    end
  end
endmodule
