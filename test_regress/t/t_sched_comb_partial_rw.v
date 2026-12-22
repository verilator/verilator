// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// An always_comb, always_latch or always @* driving some parts of a variable,
// and reading other parts of the same variable that are driven elsewhere.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  bit [63:0] crc = 64'h5aef0c8d_d70a4497;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    if (cyc == 99) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // verilator lint_off UNOPTFLAT
  logic [8:0] p;
  // verilator lint_on UNOPTFLAT
  assign p[8] = ^crc[3:0];
  always_comb begin
    p[7:0] = '0;
    if (p[8]) p[7:0] = 8'h3C;
  end
  always @(posedge clk) `checkh(p, {^crc[3:0], (^crc[3:0]) ? 8'h3C : 8'h00});

  // Enabled for 4 cycles at a time, while q[8] changes more often. The enable
  // changes on the other clock edge, so the value latched is not racy.
  bit en;
  always @(negedge clk) en <= cyc[2];
  // verilator lint_off UNOPTFLAT
  logic [8:0] q;
  // verilator lint_on UNOPTFLAT
  assign q[8] = ^crc[7:4];
  always_latch begin
    if (en) begin
      q[7:0] = '0;
      if (q[8]) q[7:0] = 8'hA5;
    end
  end
  // Reference, not reading the variable it writes
  logic [7:0] q_exp;
  always_latch if (en) q_exp = (^crc[7:4]) ? 8'hA5 : 8'h00;
  // Both are first enabled in cycle 4
  always @(posedge clk) if (cyc >= 4) `checkh(q, {^crc[7:4], q_exp});

  // Unpacked array with a non-zero based range
  // verilator lint_off UNOPTFLAT
  logic [7:0] ua[1:3];
  // verilator lint_on UNOPTFLAT
  assign ua[3] = crc[15:8];
  always_comb begin
    ua[1] = '0;
    ua[2] = ~ua[3];
    if (ua[3][0]) ua[1] = 8'h5A;
  end
  always @(posedge clk) begin
    `checkh(ua[1], crc[8] ? 8'h5A : 8'h00);
    `checkh(ua[2], ~crc[15:8]);
  end

  // A non-constant index reads the whole array. It changes less often than
  // the elements driven elsewhere.
  bit [1:0] idx;
  always @(posedge clk) if (cyc[1:0] == 2'd3) idx <= idx + 2'd1;
  // verilator lint_off UNOPTFLAT
  logic [7:0] va[4];
  // verilator lint_on UNOPTFLAT
  logic [7:0] va_rd;
  assign va[2] = crc[23:16];
  assign va[3] = crc[31:24];
  always_comb begin
    va[0] = 8'h11;
    va[1] = 8'h22;
    va_rd = va[idx];
  end
  always @(posedge clk)
    `checkh(va_rd, idx[1] ? (idx[0] ? crc[31:24] : crc[23:16]) : (idx[0] ? 8'h22 : 8'h11));

  // Unpacked struct, with an unpacked array member
  typedef struct {
    logic [3:0] a;
    logic [7:0] b[2];
    logic [5:0] c;
  } st_t;
  // verilator lint_off MULTIDRIVEN
  // verilator lint_off UNOPTFLAT
  st_t st;
  // verilator lint_on UNOPTFLAT
  // verilator lint_on MULTIDRIVEN
  assign st.c = crc[45:40];
  always_comb begin
    st.a = '0;
    st.b[0] = {2'b00, st.c};
    st.b[1] = ~st.b[0];
    if (st.c[5]) st.a = 4'h9;
  end
  always @(posedge clk) begin
    `checkh(st.a, crc[45] ? 4'h9 : 4'h0);
    `checkh(st.b[1], ~{2'b00, crc[45:40]});
  end

  // always @*, reading bits driven elsewhere after writing others
  // verilator lint_off UNOPTFLAT
  logic [8:0] r;
  // verilator lint_on UNOPTFLAT
  assign r[8] = ^crc[51:48];
  always @* begin
    r[7:0] = '0;
    if (r[8]) r[7:0] = 8'h5A;
  end
  always @(posedge clk) `checkh(r, {^crc[51:48], (^crc[51:48]) ? 8'h5A : 8'h00});

  // always @*, reading an element driven elsewhere after writing others
  // verilator lint_off UNOPTFLAT
  logic [7:0] ub[3];
  // verilator lint_on UNOPTFLAT
  assign ub[2] = crc[63:56];
  always @* begin
    ub[0] = '0;
    ub[1] = ~ub[2];
    if (ub[2][0]) ub[0] = 8'hA5;
  end
  always @(posedge clk) begin
    `checkh(ub[0], crc[56] ? 8'hA5 : 8'h00);
    `checkh(ub[1], ~crc[63:56]);
  end

  // always @*, reading a string after formatting it
  string fmt;
  int fmt_len;
  always @* begin
    fmt = $sformatf("%0d", crc[39:32]);
    fmt_len = fmt.len();
  end
  always @(posedge clk) `checkh(fmt_len, (crc[39:32] >= 100) ? 3 : (crc[39:32] >= 10) ? 2 : 1);

  // always @*, with a loop that never runs, after a branch that always jumps
  function automatic int ctz8(bit [7:0] val);
    for (int i = 0; i < 8; ++i) if (val[i]) return i;
    return 8;
  endfunction
  int tz;
  always @* begin
    tz = 0;
    for (int i = 0; i < 8; ++i) begin
      if (crc[32 + i]) begin
        break;
      end else begin
        tz = tz + 1;
        continue;
      end
      while (tz < 32'(crc[15:8])) tz = tz + 1;
    end
  end
  always @(posedge clk) `checkh(tz, ctz8(crc[39:32]));

endmodule
