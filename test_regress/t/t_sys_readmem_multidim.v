// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

`define STRINGIFY(x) `"x`"

// IEEE 1800-2023 21.4.3: addresses in the file and the start/finish arguments
// address the highest dimension's words
module t;
  function automatic string write_file(string name, string text);
    int fd;
    write_file = {`STRINGIFY(`TEST_OBJ_DIR), "/", name};
    fd = $fopen(write_file, "w");
    $fwrite(fd, text);
    $fclose(fd);
  endfunction

  initial begin
    // Test: file address selects a row
    begin
      logic [7:0] mem[0:3][0:1];
      foreach (mem[i, j]) mem[i][j] = 8'hff;
      $readmemh(write_file("addr.hex", "@1\naa bb\n"), mem);
      `checkh({mem[0][0], mem[0][1], mem[1][0], mem[1][1], mem[2][0]}, 40'hff_ff_aa_bb_ff);
    end

    // Test: start argument selects a row
    begin
      logic [7:0] mem[0:3][0:1];
      foreach (mem[i, j]) mem[i][j] = 8'hff;
      $readmemh(write_file("start.hex", "aa bb\n"), mem, 1);
      `checkh({mem[0][0], mem[0][1], mem[1][0], mem[1][1], mem[2][0]}, 40'hff_ff_aa_bb_ff);
    end

    // Test: start and finish arguments select rows
    begin
      logic [7:0] mem[0:3][0:1];
      foreach (mem[i, j]) mem[i][j] = 8'hff;
      $readmemh(write_file("range.hex", "a1 a2 b1 b2\n"), mem, 1, 2);
      `checkh({mem[0][1], mem[1][0], mem[1][1], mem[2][0], mem[2][1], mem[3][0]},
              48'hff_a1_a2_b1_b2_ff);
    end

    // Test: descending outer range with non-zero bounds
    begin
      logic [6:0] mem[3:1][2:4];
      foreach (mem[i, j]) mem[i][j] = 7'h7f;
      $readmemh(write_file("desc.hex", "@3\n11 22 33\n"), mem);
      `checkh(mem[1][2], 7'h7f);
      `checkh(mem[2][4], 7'h7f);
      `checkh(mem[3][2], 7'h11);
      `checkh(mem[3][3], 7'h22);
      `checkh(mem[3][4], 7'h33);
    end

    // Test: without addresses loading starts at the lowest row
    begin
      logic [6:0] mem[3:1][2:4];
      foreach (mem[i, j]) mem[i][j] = 7'h7f;
      $readmemh(write_file("noaddr.hex", "11 22 33 44\n"), mem);
      `checkh(mem[1][2], 7'h11);
      `checkh(mem[1][3], 7'h22);
      `checkh(mem[1][4], 7'h33);
      `checkh(mem[2][2], 7'h44);
      `checkh(mem[2][3], 7'h7f);
    end

    // Test: wide elements
    begin
      logic [64:0] mem[0:2][0:1];
      foreach (mem[i, j]) mem[i][j] = '0;
      $readmemh(write_file("wide.hex", "@2\n1_0000000a_bbbbbbbb 0_cccccccc_dddddddd\n"), mem);
      `checkh(mem[1][1], 65'h0);
      `checkh(mem[2][0], 65'h1_0000000a_bbbbbbbb);
      `checkh(mem[2][1], 65'h0_cccccccc_dddddddd);
    end

    // Test: three dimensions, a row is itself two-dimensional
    begin
      logic [14:0] mem[0:1][0:2][0:1];
      foreach (mem[i, j, k]) mem[i][j][k] = 15'h7fff;
      $readmemh(write_file("3d.hex", "@1\n1 2 3 4 5 6\n"), mem);
      `checkh(mem[0][0][1], 15'h7fff);
      `checkh(mem[0][2][1], 15'h7fff);
      `checkh(mem[1][0][0], 15'h1);
      `checkh(mem[1][0][1], 15'h2);
      `checkh(mem[1][1][0], 15'h3);
      `checkh(mem[1][1][1], 15'h4);
      `checkh(mem[1][2][0], 15'h5);
      `checkh(mem[1][2][1], 15'h6);
    end

    // Test: $writemem start and finish arguments select rows
    begin
      logic [7:0] mem[0:3][0:1];
      logic [7:0] got[0:7];
      string filename;
      foreach (mem[i, j]) mem[i][j] = 8'(16 * i + j);
      filename = write_file("wr_range.hex", "");
      $writememh(filename, mem, 1, 2);
      foreach (got[i]) got[i] = 8'hff;
      $readmemh(filename, got);
      `checkh({got[0], got[1], got[2], got[3], got[4]}, 40'h10_11_20_21_ff);
    end

    // Test: $writemem start argument selects a row
    begin
      logic [7:0] mem[0:3][0:1];
      logic [7:0] got[0:7];
      string filename;
      foreach (mem[i, j]) mem[i][j] = 8'(16 * i + j);
      filename = write_file("wr_start.hex", "");
      $writememh(filename, mem, 2);
      foreach (got[i]) got[i] = 8'hff;
      $readmemh(filename, got);
      `checkh({got[0], got[1], got[2], got[3], got[4]}, 40'h20_21_30_31_ff);
    end

    // Test: $writemem of a whole array writes every element
    begin
      logic [7:0] mem[0:3][0:1];
      logic [7:0] got[0:8];
      string filename;
      foreach (mem[i, j]) mem[i][j] = 8'(16 * i + j);
      filename = write_file("wr_all.hex", "");
      $writememh(filename, mem);
      foreach (got[i]) got[i] = 8'hff;
      $readmemh(filename, got);
      `checkh({got[0], got[1], got[2], got[3], got[4], got[5], got[6], got[7], got[8]},
              72'h00_01_10_11_20_21_30_31_ff);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
