// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define checkr(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got=%f exp=%f\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  int cyc;

  typedef struct packed {
    bit a;
    bit b;
  } packed_t;

  typedef struct {
    int x;
    logic y;
    int arr[5];
    packed_t pt;
  } struct_t;

  struct_t s_array[3];
  struct_t my_struct;

  typedef struct {
    real r;
    int n;
    logic [7:0] a[2];
  } mixed_t;
  mixed_t mixed;

  typedef struct {mixed_t inner;} nested_t;
  nested_t nested;

  initial begin
    nested.inner.n = 0;
    force nested.inner.n = 32'h8000_005a;
    `checkh(nested.inner.n[31], 1'b1);
    `checkh(nested.inner.n[5:2], 4'h6);
    for (int pos = 0; pos < 4; ++pos) begin
      `checkh(nested.inner.n[pos], pos[0]);
    end
    release nested.inner.n;
  end

  initial begin
    mixed.n = 0;
    mixed.a[0] = 8'h5b;
    force mixed.n = 32'h1234_5678;
    `checkh(mixed.n[7:0], 8'h78);
    for (int pos = 3; pos <= 4; ++pos) begin
      `checkh(mixed.n[pos], 1'b1);
    end
    `checkh(mixed.a[0][3:0], 4'hb);
    release mixed.n;
  end

  // Test loop
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 0) begin
      s_array[1].x = 1;
      s_array[1].arr[2] = 1;
      my_struct.x <= 1;
      my_struct.pt.b <= 1;
    end
    else if (cyc == 1) begin
      `checkh(s_array[1].x, 1);
      `checkh(s_array[1].arr[2], 1);
      `checkh(my_struct.x, 1);
      `checkh(my_struct.pt.b, 1);
    end
    else if (cyc == 2) begin
      force s_array[1].x = 0;
      force s_array[1].arr[2] = 2;
      force my_struct.x = 0;
      force my_struct.pt.b = 0;
    end
    else if (cyc == 3) begin
      `checkh(s_array[1].x, 0);
      s_array[1].x = 1;
      `checkh(s_array[1].arr[2], 2);
      s_array[1].arr[2] = 3;
      `checkh(my_struct.x, 0);
      my_struct.x <= 1;
      `checkh(my_struct.pt.b, 0);
      my_struct.pt.b <= 1;
    end
    else if (cyc == 4) begin
      `checkh(s_array[1].x, 0);
      `checkh(s_array[1].arr[2], 2);
      `checkh(my_struct.x, 0);
      `checkh(my_struct.pt.b, 0);
    end
    else if (cyc == 5) begin
      release s_array[1].x;
      release s_array[1].arr[2];
      release my_struct.x;
      release my_struct.pt.b;
    end
    else if (cyc == 6) begin
      `checkh(s_array[1].x, 0);
      s_array[1].x = 1;
      `checkh(s_array[1].arr[2], 2);
      s_array[1].arr[2] = 4;
      `checkh(my_struct.x, 0);
      my_struct.x <= 1;
      `checkh(my_struct.pt.b, 0);
      my_struct.pt.b <= 1;
    end
    else if (cyc == 7) begin
      `checkh(s_array[1].x, 1);
      `checkh(s_array[1].arr[2], 4);
      `checkh(my_struct.x, 1);
      `checkh(my_struct.pt.b, 1);
    end
    else if (cyc == 8) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
