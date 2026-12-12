// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A ref port is another name for the variable it is connected to, so a write at
// either end must be seen at the other.
module sub (
    input bit clk,
    input int cyc,
    ref int y
);
  int w;
  subtask up (.z(t.up_w));

  always @(posedge clk) begin
    if (cyc == 1) y <= 100;
    else if (cyc == 2) `checkd(y, 100)
    else if (cyc == 4) `checkd(y, 200)  // Written by 't'
  end
endmodule

// A ref port read from a task of the instance.
module subtask (
    ref int z
);
  task static check(int expv);
    `checkd(z, expv)
  endtask
endmodule

module leaf;
  int w;
endmodule

// A ref port of an equivalent type with other bounds (IEEE 1800-2023 6.22.2)
module subrange (
    ref bit [4:1] z
);
endmodule

// A ref port without a data type is still a variable (IEEE 1800-2023 23.2.2.3).
module subimplicit (
    ref p,
    input bit clk,
    input int cyc,
    ref r
);
  always @(posedge clk) begin
    if (cyc == 1) begin
      p <= 1'b1;
      r <= 1'b1;
    end
  end
endmodule

module t;

  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  // Driven both here and in 'sub' via the ref port - that being the point of this test
  // verilator lint_off MULTIDRIVEN
  int x;
  // verilator lint_on MULTIDRIVEN
  int w = 15;
  int up_w;
  bit [3:0] nib;

  sub s (
      clk,
      cyc,
      x
  );
  subtask st (.z(w));
  subrange sr (.z(nib));
  // Ref ports connected to hierarchical references (IEEE 1800-2023 23.3.3.2)
  subtask sibling (.z(s.w));
  if (1) begin : gi
    int v;
  end
  subtask generated (.z(gi.v));
  for (genvar i = 0; i < 2; ++i) begin : g
    leaf l ();
    subtask sibling (.z(l.w));
  end
  logic p = 1'b0;
  logic r = 1'b0;
  subimplicit si (
      .p(p),
      .clk(clk),
      .cyc(cyc),
      .r(r)
  );

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 2) begin
      `checkd(x, 100)  // Written by 's'
      `checkd(p, 1'b1)  // Written by 'si'
      `checkd(r, 1'b1)  // Written by 'si'
    end
    else if (cyc == 3) begin
      x <= 200;
    end
    else if (cyc == 4) begin
      `checkd(x, 200)
      st.check(15);
      w = 16;
      st.check(16);
      s.w = 17;
      sibling.check(17);
      up_w = 18;
      s.up.check(18);
      gi.v = 19;
      generated.check(19);
      g[1].l.w = 20;
      g[1].sibling.check(20);
      nib = 4'd5;
      `checkd(sr.z, 4'd5)
    end
    else if (cyc == 5) begin
      `checkd(w, 16)
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
