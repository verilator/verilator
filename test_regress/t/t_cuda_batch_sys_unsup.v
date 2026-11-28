// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  int fdw = 0;
  int fdm = 0;
  int acc = 0;
  string s;
  logic [7:0] mem[0:3];
  int q[$];

  always @(posedge clk) begin
    cyc <= cyc + 1;
    $sformat(s, "%0d", cyc);
    fdw = $fopen("t_cuda_batch_sys_unsup.txt", "w");
    fdm = $fopen("t_cuda_batch_sys_unsup.mcd");
    $fflush(fdw);
    acc = acc + $fread(mem, fdw);
    acc = acc + $fgetc(fdw);
    acc = acc + $fgets(s, fdw);
    acc = acc + $fscanf(fdw, "%d", cyc);
    acc = acc + $sscanf(s, "%d", cyc);
    $fclose(fdw);
    $fclose(fdm);
    $readmemh("t_cuda_batch_sys_unsup.hex", mem);
    $writememh("t_cuda_batch_sys_unsup.out", mem);
    $system("true");
    acc = acc + $system("true");
    acc = acc + $random;
    acc = acc + $urandom_range(3, 1);
    randcase
      1: acc = acc + 1;
      2: acc = acc + 2;
    endcase
    q.push_back(acc);
    $c("vlSelf->acc = 0;");
    acc = acc + $c("1");
    if (cyc == 5) begin
      $display("acc=%0d q=%0d", acc, q.size());
      $finish;
    end
  end
endmodule
