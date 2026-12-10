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

// IEEE 1800-2023 21.4: memory_name may be a partially indexed array or a slice,
// and file addresses use the indexes of that lesser-dimensioned array
module t;
  function automatic string write_file(string name, string text);
    int fd;
    write_file = {`STRINGIFY(`TEST_OBJ_DIR), "/", name};
    fd = $fopen(write_file, "w");
    $fwrite(fd, text);
    $fclose(fd);
  endfunction

  int k;

  initial begin
    k = $urandom % 2;

    // Test: partially indexed array, with a non-constant index elsewhere
    begin
      logic [7:0] mem[0:3][0:1];
      foreach (mem[i, j]) mem[i][j] = 8'hff;
      mem[k][0] = 8'hff;
      $readmemh(write_file("part.hex", "aa bb\n"), mem[1]);
      `checkh({mem[0][0], mem[0][1], mem[1][0], mem[1][1], mem[2][0]}, 40'hff_ff_aa_bb_ff);
    end

    // Test: non-constant partial index
    begin
      logic [7:0] mem[0:3][0:1];
      string filename;
      filename = write_file("part_var.hex", "aa bb\n");
      repeat (4) begin
        k = (k + 1) % 4;
        foreach (mem[i, j]) mem[i][j] = 8'hff;
        $readmemh(filename, mem[k]);
        `checkh({mem[k][0], mem[k][1], mem[(k+1)%4][0], mem[(k+3)%4][1]}, 32'haa_bb_ff_ff);
      end
    end

    // Test: file address within a partially indexed array with non-zero bounds
    begin
      logic [7:0] mem[1:4][3:5];
      foreach (mem[i, j]) mem[i][j] = 8'hff;
      mem[k+1][3] = 8'hff;
      $readmemh(write_file("part_addr.hex", "@4\ncc\n"), mem[2]);
      `checkh({mem[1][5], mem[2][3], mem[2][4], mem[2][5], mem[3][3]}, 40'hff_ff_cc_ff_ff);
    end

    // Test: partially indexed three-dimensional array addresses its rows
    begin
      logic [7:0] mem[0:1][0:2][0:1];
      foreach (mem[i, j, l]) mem[i][j][l] = 8'hff;
      mem[k][0][0] = 8'hff;
      $readmemh(write_file("part_3d.hex", "@2\n11 22\n"), mem[1]);
      `checkh({mem[0][2][0], mem[0][2][1]}, 16'hff_ff);
      `checkh({mem[1][1][1], mem[1][2][0], mem[1][2][1]}, 24'hff_11_22);
    end

    // Test: slice
    begin
      logic [7:0] mem[0:7];
      foreach (mem[i]) mem[i] = 8'hff;
      $readmemh(write_file("slice.hex", "aa bb\n"), mem[2:3]);
      `checkh({mem[1], mem[2], mem[3], mem[4]}, 32'hff_aa_bb_ff);
    end

    // Test: file address within a slice
    begin
      logic [7:0] mem[0:7];
      foreach (mem[i]) mem[i] = 8'hff;
      $readmemh(write_file("slice_addr.hex", "@3\ncc\n"), mem[2:3]);
      `checkh({mem[2], mem[3], mem[4]}, 24'hff_cc_ff);
    end

    // Test: $writemem of a partially indexed array
    begin
      logic [7:0] mem[1:4][3:5];
      logic [7:0] got[0:3];
      string filename;
      foreach (mem[i, j]) mem[i][j] = 8'(16 * i + j);
      mem[k+1][3] = 8'(16 * (k + 1) + 3);
      filename = write_file("wr_part.hex", "");
      $writememh(filename, mem[3]);
      foreach (got[i]) got[i] = 8'hff;
      $readmemh(filename, got);
      `checkh({got[0], got[1], got[2], got[3]}, 32'h33_34_35_ff);
    end

    // Test: $writemem of a slice
    begin
      logic [7:0] mem[0:7];
      logic [7:0] got[0:3];
      string filename;
      foreach (mem[i]) mem[i] = 8'(8'h10 + i);
      filename = write_file("wr_slice.hex", "");
      $writememh(filename, mem[5:6]);
      foreach (got[i]) got[i] = 8'hff;
      $readmemh(filename, got);
      `checkh({got[0], got[1], got[2]}, 24'h15_16_ff);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
