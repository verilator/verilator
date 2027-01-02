// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2008 Lane Brooks
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0x exp=%0x\n", `__FILE__, `__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

typedef logic [67:3] array_io_t [3:1][6:7];

function automatic logic [64:0] array_data(logic [5:0] cyc, int row, int column);
  return 65'h123456789abcdef01 ^ (65'(cyc) << 59) ^ 65'(int'(cyc) * 19 + row * 7 + column);
endfunction

module top (
    input A,
    input B,
    input SEL,
    input clk,
    output Y1,
    output Y2,
    output Z,
    inout wire [6:0] array_pad [2],
    output wire [6:0] array_read [2],
    output done
);
  io io1 (
      .A(A),
      .OE(SEL),
      .Z(Z),
      .Y(Y1)
  );
  pass io2 (
      .A(B),
      .OE(!SEL),
      .Z(Z),
      .Y(Y2)
  );
  assign Z = 1'bz;
  assign array_pad[0] = SEL ? {7{A}} : 7'bz;
  assign array_pad[1] = SEL ? 7'bz : {7{B}};
  assign array_read = array_pad;

  pad_checker u_pad_checker (
      .clk(clk),
      .done(done)
  );
endmodule

module pass (
    input A,
    input OE,
    inout Z,
    output Y
);
  io_noinline io (
      .A(A),
      .OE(OE),
      .Z(Z),
      .Y(Y)
  );
  assign Z = 1'bz;
endmodule

module io (
    input A,
    input OE,
    inout Z,
    output Y
);
  assign Z = (OE) ? A : 1'bz;
  assign Y = Z;
  assign Z = 1'bz;
endmodule

module io_noinline (
    input A,
    input OE,
    inout Z,
    output Y
);
  /*verilator no_inline_module*/
  assign Z = (OE) ? A : 1'bz;
  assign Y = Z;
  assign Z = 1'bz;
endmodule


module pad_checker (
    input wire clk,
    output wire done
);
  wire tri_pad;
  reg [1:0] ie = '0;
  reg [1:0] oe = '0;
  reg [1:0] in = '0;
  wire out_0, out_1;

  tri_pad u_pad0 (
      .pad(tri_pad),
      .ie(ie[0]),
      .oe(oe[0]),
      .to_pad(in[0]),
      .from_pad(out_0)
  );
  tri_pad u_pad1 (
      .pad(tri_pad),
      .ie(ie[1]),
      .oe(oe[1]),
      .to_pad(in[1]),
      .from_pad(out_1)
  );

  wire bin_pad_in_0, bin_pad_in_1;
  wire bin_pad_01, bin_pad_10;
  wire bin_pad_en_01, bin_pad_en_10;
  wire bin_from_pad_out_0, bin_from_pad_out_1;
  wire bin_from_pad_en_0, bin_from_pad_en_1;

  // Expectation model that simulates how Verilator solves tri-state
  pad_binary u_pad_bin_0 (
      .pad_in(bin_pad_in_0),
      .pad_out(bin_pad_01),
      .pad_en(bin_pad_en_01),
      .ie(ie[0]),
      .oe(oe[0]),
      .to_pad(in[0]),
      .from_pad_out(bin_from_pad_out_0),
      .from_pad_en(bin_from_pad_en_0)
  );

  pad_binary u_pad_bin_1 (
      .pad_in(bin_pad_in_1),
      .pad_out(bin_pad_10),
      .pad_en(bin_pad_en_10),
      .ie(ie[1]),
      .oe(oe[1]),
      .to_pad(in[1]),
      .from_pad_out(bin_from_pad_out_1),
      .from_pad_en(bin_from_pad_en_1)
  );

  assign bin_pad_in_0 = (bin_pad_en_10 & bin_pad_10) | (bin_pad_en_01 & bin_pad_01);
  assign bin_pad_in_1 = (bin_pad_en_01 & bin_pad_01) | (bin_pad_en_10 & bin_pad_10);


  logic done_reg = 0;
  assign done = done_reg;
  always @(posedge clk) begin
    if ({ie, oe, in} == 6'b111111) begin
      done_reg <= 1'b1;
    end
    else begin
      if (out_0 != bin_from_pad_out_0) begin
        $display("ie:%b oe:%b in:%b out0 act:%b exp:%b", ie[0], oe[0], in[0], out_0,
                 bin_from_pad_out_0);
        $stop;
      end
      if (out_1 != bin_from_pad_out_1) begin
        $display("ie:%b oe:%b in:%b out1 act:%b exp:%b", ie[1], oe[1], in[1], out_1,
                 bin_from_pad_out_1);
        $stop;
      end
      // Let's try all combination
      {ie, oe, in} <= {ie, oe, in} + 1;
    end
  end

  // Exercise wide and packed multidimensional inouts across a hierarchy boundary.
  wire [5:0] cyc = {ie, oe, in};
  wire [67:3] en = 65'h15555555555555555 ^ {65{cyc[0]}} ^ (65'(cyc) << 31);
  wire [67:3] data = 65'h123456789abcdef01 ^ 65'(cyc) ^ (65'(cyc) << 59);
  wire [67:3] external_data = ~data;
  wire [67:3] expected = (en & data) | (~en & external_data);
  wire [67:3] pad;
  wire [1:0][4:2] matrix_pad;
  wire [1:0][4:2] matrix_data = {data[8:6], data[5:3]};
  wire [1:0][4:2] matrix_en = {en[8:6], en[5:3]};
  wire [1:0][4:2] matrix_external = ~matrix_data;
  wire [1:0][4:2] matrix_expected = (matrix_en & matrix_data) | (~matrix_en & matrix_external);
  /* verilator lint_off ASCRANGE */
  wire [2:8] reverse_pad;
  /* verilator lint_on ASCRANGE */
  wire [6:0] receive_pad = data[9:3];
  wire [67:3] q;
  /* verilator lint_off ASCRANGE */
  wire [2:8] reverse_q;
  /* verilator lint_on ASCRANGE */
  wire [6:0] receive_q;
  wire [67:3] sampled;
  logic [67:3] expected_sampled;

  wide_io dut (
      .clk(clk),
      .en(en),
      .data(data),
      .pad(pad),
      .matrix_pad(matrix_pad),
      .reverse_pad(reverse_pad),
      .receive_pad(receive_pad),
      .q(q),
      .reverse_q(reverse_q),
      .receive_q(receive_q),
      .sampled(sampled)
  );

  for (genvar i = 3; i <= 67; ++i) begin
    assign pad[i] = en[i] ? 1'bz : external_data[i];
  end
  for (genvar i = 1; i >= 0; --i) begin
    for (genvar j = 2; j <= 4; ++j) begin
      assign matrix_pad[i][j] = matrix_en[i][j] ? 1'bz : matrix_external[i][j];
    end
  end
  for (genvar i = 2; i <= 8; ++i) begin
    assign reverse_pad[i] = en[i+1] ? 1'bz : external_data[i+1];
    always @(negedge clk) `checkh(reverse_q[i], expected[i+1]);
  end

  always @(posedge clk) begin
    expected_sampled <= expected;
  end
  always @(negedge clk) begin
    `checkh(q, expected);
    `checkh(matrix_pad, matrix_expected);
    `checkh(receive_q, data[9:3]);
    `checkh(sampled, expected_sampled);
  end

  // Constant function and system function calls remain valid connection indices.
  function automatic int constant_index();
    return 2;
  endfunction
  wire [3:2] selected_pad;
  wire [1:0] selected_q;
  io function_index (
      .A(in[0]),
      .OE(oe[0]),
      .Z(selected_pad[constant_index()]),
      .Y(selected_q[0])
  );
  io system_index (
      .A(in[1]),
      .OE(oe[1]),
      .Z(selected_pad[$clog2(8)]),
      .Y(selected_q[1])
  );
  assign selected_pad[2] = oe[0] ? 1'bz : ~in[0];
  assign selected_pad[3] = oe[1] ? 1'bz : ~in[1];
  always @(negedge clk) begin
    `checkh(selected_q[0], oe[0] ? in[0] : ~in[0]);
    `checkh(selected_q[1], oe[1] ? in[1] : ~in[1]);
  end

  // Connect matching positions across different bounds in both dimensions.
  typedef logic [67:3] parent_array_t [4:2][4:5];
  wire parent_array_t array_pad;
  wire parent_array_t sampled_array;
  array_io dut_array (.clk(clk), .cyc(cyc), .pad(array_pad), .sampled(sampled_array));
  for (genvar i = 2; i <= 4; ++i) begin
    for (genvar j = 4; j <= 5; ++j) begin
      localparam Row = i - 1;
      localparam Column = j + 2;
      wire [67:3] value = array_data(cyc, Row, Column);
      wire [67:3] expected;
      wire enable = cyc[(Row + Column) % 6];
      wire bit_enable = cyc[(Row + Column + 1) % 6];
      wire msb_enable = (i == 3 && j == 5) || enable;
      logic [67:3] expected_sampled_array;
      assign array_pad[i][j][67] = msb_enable ? 1'bz : ~value[67];
      assign array_pad[i][j][66:4] = enable ? 'z : ~value[66:4];
      assign array_pad[i][j][3] = bit_enable ? 1'bz : ~value[3];
      assign expected[67] = msb_enable ? value[67] : ~value[67];
      assign expected[66:4] = enable ? value[66:4] : ~value[66:4];
      assign expected[3] = bit_enable ? value[3] : ~value[3];
      always @(posedge clk) expected_sampled_array <= expected;
      always @(negedge clk) begin
        `checkh(array_pad[i][j], expected);
        `checkh(sampled_array[i][j], expected_sampled_array);
      end
    end
  end

  // Issue #1278: An array of I/O buffers connected to an unpacked array.
  wire gpio_pad [3];
  wire gpio_read [3];
  gpio_bank bank (.enable(cyc[0]), .data(cyc[3:1]), .pad(gpio_pad), .q(gpio_read));
  for (genvar i = 0; i < 3; ++i) begin
    assign gpio_pad[i] = cyc[0] ? 1'bz : ~cyc[i+1];
    always @(negedge clk) `checkh(gpio_read[i], cyc[0] ? cyc[i+1] : ~cyc[i+1]);
  end

  // Each array element connected to the packed inout can drive and release independently.
  wire [6:0] concat_pad [2];
  wire [1:0][6:0] concat_data = {7'(cyc * 19), ~7'(cyc * 19)};
  concat_array_io concat_dut (
      .en(cyc[1:0]), .data(concat_data), .pad({concat_pad[1], concat_pad[0]})
  );
  for (genvar i = 0; i < 2; ++i) begin
    always @(negedge clk) begin
      `checkh(concat_pad[i] === 7'bz, !cyc[i]);
      if (cyc[i]) `checkh(concat_pad[i], concat_data[i]);
    end
  end

  // A receive-only port and a driver whose selected element changes each cycle.
  wire receive_array [3];
  wire receive_array_q [3];
  wire forwarded_array [2];
  wire [6:0] selected_array [-1:3];
  wire [6:0] selected_array_q [3];
  wire [1:0] write_index = 2'(cyc % 3);
  wire [1:0] read_index = 2'((cyc / 3) % 3);
  wire [6:0] array_value = 7'(cyc * 19);
  wire selected_array_z;
  selected_array_io selected_dut (
      .write_index(write_index), .read_index(read_index), .value(array_value),
      .receive_pad(receive_array), .receive_q(receive_array_q),
      .forwarded_pad(forwarded_array),
      .pad(selected_array[0:2]), .q(selected_array_q), .selected_z(selected_array_z)
  );
  for (genvar i = 0; i < 3; ++i) begin
    wire [6:0] external_value = array_value ^ 7'(i * 13 + 17);
    assign receive_array[i] = cyc[i];
    assign selected_array[i] = write_index == i ? 7'bz : external_value;
    always @(negedge clk) begin
      `checkh(receive_array_q[i], cyc[i]);
      `checkh(selected_array_q[i], write_index == i ? array_value : external_value);
    end
  end
  for (genvar i = 0; i < 2; ++i) begin
    always @(negedge clk) `checkh(forwarded_array[i], cyc[i+1]);
  end
  assign selected_array[-1] = array_value;
  always @(negedge clk) `checkh(selected_array[-1], array_value);
  always @(negedge clk)
    `checkh(selected_array_z, read_index != write_index);

  tri1 [6:0] strength_pad [2];
  wire [6:0] supply_value = 7'(cyc * 3);
  wire [6:0] strong_value = 7'(cyc * 5 + 7);
  assign (supply1, supply0) strength_pad = '{cyc[0] ? supply_value : 7'bz,
                                          cyc[1] ? supply_value : 7'bz};
  assign (strong1, strong0) strength_pad = '{cyc[2] ? strong_value : 7'bz,
                                          cyc[3] ? strong_value : 7'bz};
  for (genvar i = 0; i < 2; ++i) begin
    always @(negedge clk)
      `checkh(strength_pad[i], cyc[i] ? supply_value : (cyc[i+2] ? strong_value : 7'h7f));
  end

  wire [6:0] footprint_pad [5:1];
  wire [6:0] footprint_data [5:1];
  wire [6:0] indexed_footprint_data [5:1];
  wire [6:0] fallback_value = 7'(cyc * 5 + 11);
  wire [2:0] footprint_index = 3'((cyc % 5) + 1);
  assign (weak1, weak0) footprint_pad = '{default: fallback_value};
  assign footprint_pad[4:3] = cyc[0] ? footprint_data[4:3] : '{default: 7'bz};
  assign footprint_pad[3:2] = cyc[1] ? footprint_data[3:2] : '{default: 7'bz};
  assign footprint_pad = indexed_footprint_data;
  for (genvar i = 1; i <= 5; ++i) begin
    wire indexed_drive = footprint_index == i && cyc[2];
    assign footprint_data[i] = 7'(cyc * 3 + i * 17);
    assign indexed_footprint_data[i] = indexed_drive ? footprint_data[i] : 7'bz;
    wire driven = ((i == 3 || i == 4) && cyc[0]) || ((i == 2 || i == 3) && cyc[1])
                  || indexed_drive;
    always @(negedge clk) `checkh(footprint_pad[i], driven ? footprint_data[i] : fallback_value);
  end

  // A forwarded element releases the packed net when its source is high impedance.
  wire [6:0] footprint_element;
  assign (weak1, weak0) footprint_element = fallback_value;
  assign footprint_element = 7'bz;
  assign footprint_element = indexed_footprint_data[footprint_index];
  always @(negedge clk)
    `checkh(footprint_element, cyc[2] ? footprint_data[footprint_index] : fallback_value);

  wire [6:0] indexed_pad [2][4];
  assign (weak1, weak0) indexed_pad = '{default: '{default: 7'h35}};
  indexed_array_io indexed_dut (.clk(clk), .cyc(cyc), .pad(indexed_pad));

endmodule

module array_io (
    input clk,
    input [5:0] cyc,
    inout wire array_io_t pad,
    output array_io_t sampled
);
  for (genvar i = $low(pad, 1); i <= $high(pad, 1); ++i) begin
    for (genvar j = $low(pad, 2); j <= $high(pad, 2); ++j) begin
      wire [67:3] value = array_data(cyc, i, j);
      wire enable = cyc[(i + j) % 6];
      wire bit_enable = cyc[(i + j + 1) % 6];
      assign pad[i][j][66:4] = enable ? value[66:4] : 'z;
      if (i == 2 && j == $right(pad, 2)) begin
        assign pad[i][j][67] = value[67];
      end else begin
        assign pad[i][j][67] = enable ? value[67] : 1'bz;
      end
      if (i == $left(pad, 1) && j == $left(pad, 2)) begin
        io bit_driver (.A(value[3]), .OE(bit_enable), .Z(pad[i][j][3]), .Y());
      end else begin
        assign pad[i][j][3] = bit_enable ? value[3] : 1'bz;
      end
    end
  end
  always @(posedge clk) sampled <= pad;
endmodule

module gpio_bank (
    input enable,
    input [2:0] data,
    inout wire pad [3],
    output wire q [3]
);
  wire d [3];
  for (genvar i = 0; i < 3; ++i) assign d[i] = data[i];
  io cells [0:2] (.A(d), .OE(enable), .Z(pad), .Y(q));
endmodule

module concat_array_io (
    input [1:0] en,
    input [1:0][6:0] data,
    inout wire [13:0] pad
);
  for (genvar i = 0; i < 2; ++i) begin
    assign pad[i*7+:7] = en[i] ? data[i] : 7'bz;
  end
endmodule

module selected_array_io (
    input [1:0] write_index,
    input [1:0] read_index,
    input [6:0] value,
    inout wire receive_pad [3],
    output wire receive_q [3],
    inout wire forwarded_pad [2],
    inout wire [6:0] pad [3],
    output wire [6:0] q [3],
    output wire selected_z
);
  logic [6:0] driver [2:0];
  always_comb begin
    driver = '{0: 7'bz, default: 7'bz};
    driver[2'd2 - write_index] = value;
  end
  // Forward a slice in the opposite index direction and the remaining element.
  assign pad[0+:2] = driver[2-:2];
  assign pad[2] = driver[0];
  assign q = pad;
  assign receive_q = receive_pad;
  assign forwarded_pad = receive_pad[1:2];
  let is_high_z(values, pos) = values[pos] === 7'bz;
  assign selected_z = read_index == 2 ? (driver[0] === 7'bz)
                                     : is_high_z(driver[2-:2], 2'd2 - read_index);
endmodule

module indexed_array_io (
    input clk,
    input [5:0] cyc,
    inout wire [6:0] pad [2][4]
);
  wire selector [2];
  assign selector[0] = cyc[0] ? 1'b1 : 1'bz;
  logic [6:0] driver [2][4];
  int calls;
  function automatic int row_index(input bit row);
    ++calls;
    return int'(row);
  endfunction

  // Reading a tristate element must evaluate an impure index only once.
  wire [6:0] read_data [2];
  wire [6:0] read_value = 7'(cyc * 5 + 7);
  assign read_data[0] = cyc[1] ? 7'bz : read_value;
  assign read_data[1] = cyc[1] ? ~read_value : 7'bz;
  int condition_calls;
  function automatic bit choose_branch(input bit condition);
    ++condition_calls;
    return condition;
  endfunction
  logic [6:0] direct_result;
  logic [6:0] then_result;
  logic [6:0] else_result;
  logic [6:0] condition_result;
  logic [6:0] expected_read_value;
  logic expected_read_z;
  logic expected_direct_enable;
  logic expected_branch;

  logic expected_row;
  logic [6:0] expected_value;
  always @(posedge clk) begin
    calls = 0;
    driver <= '{default: '{default: 7'bz}};
    driver[row_index(selector[0] === 1'bz)][1:2] <= '{7'(cyc), ~7'(cyc)};
    `checkh(calls, 1);
    expected_row <= !cyc[0];
    expected_value <= 7'(cyc);

    calls = 0;
    if (cyc[3]) direct_result = read_data[row_index(cyc[0])];
    else direct_result = 7'bz;
    `checkh(calls, int'(cyc[3]));

    // Evaluate only the selected branch of a conditional expression.
    calls = 0;
    condition_calls = 0;
    then_result = choose_branch(cyc[2]) ? read_data[row_index(cyc[0])] : 7'bz;
    `checkh(calls, int'(cyc[2]));
    `checkh(condition_calls, 1);

    calls = 0;
    condition_calls = 0;
    else_result = choose_branch(cyc[2]) ? 7'bz : read_data[row_index(cyc[0])];
    `checkh(calls, int'(!cyc[2]));
    `checkh(condition_calls, 1);

    condition_calls = 0;
    condition_result = choose_branch(cyc[2]) ? 7'(cyc) : 7'bz;
    `checkh(condition_calls, 1);

    // Case equality also respects short-circuit evaluation of its enclosing expression.
    begin
      logic selected_z;
      calls = 0;
      selected_z = cyc[4] && (read_data[row_index(cyc[0])] === 7'bz);
      `checkh(calls, int'(cyc[4]));
      `checkh(selected_z, cyc[4] && (cyc[0] != cyc[1]));
    end

    expected_direct_enable <= cyc[3];
    expected_branch <= cyc[2];
    expected_read_z <= cyc[0] != cyc[1];
    expected_read_value <= cyc[0] ? ~read_value : read_value;
  end
  assign pad = driver;

  always @(negedge clk) begin
    `checkh(pad[expected_row][0], 7'h35);
    `checkh(pad[expected_row][1], expected_value);
    `checkh(pad[expected_row][2], ~expected_value);
    `checkh(pad[expected_row][3], 7'h35);
    for (int col = 0; col < 4; ++col) begin
      `checkh(pad[!expected_row][col], 7'h35);
    end
    `checkh(direct_result === 7'bz, !expected_direct_enable || expected_read_z);
    if (expected_direct_enable && !expected_read_z) `checkh(direct_result, expected_read_value);
    `checkh(then_result === 7'bz, !expected_branch || expected_read_z);
    if (expected_branch && !expected_read_z) `checkh(then_result, expected_read_value);
    `checkh(else_result === 7'bz, expected_branch || expected_read_z);
    if (!expected_branch && !expected_read_z) `checkh(else_result, expected_read_value);
    `checkh(condition_result === 7'bz, !expected_branch);
    if (expected_branch) `checkh(condition_result, expected_value);
  end
endmodule

module tri_pad (
    inout wire pad,
    input wire ie,
    input wire oe,
    input wire to_pad,
    output wire from_pad
);

  assign pad = oe ? to_pad : 1'bz;
  assign from_pad = ie ? pad : 1'bz;
endmodule

module pad_binary (
    input wire pad_in,
    output wire pad_out,
    output wire pad_en,
    input wire ie,
    input wire oe,
    input wire to_pad,
    output from_pad_out,
    output wire from_pad_en
);

  assign pad_out = oe & to_pad;
  assign pad_en = oe;
  assign from_pad_out = ie & ((oe & to_pad) | pad_in);
  assign from_pad_en = ie;
endmodule

// Non-zero bounds, an ascending range, and a receive-only inout.
module wide_io (
    input clk,
    input [67:3] en,
    input [67:3] data,
    inout wire [67:3] pad,
    inout wire [1:0][4:2] matrix_pad,
    /* verilator lint_off ASCRANGE */
    inout wire [2:8] reverse_pad,
    /* verilator lint_on ASCRANGE */
    inout wire [6:0] receive_pad,
    output wire [67:3] q,
    /* verilator lint_off ASCRANGE */
    output wire [2:8] reverse_q,
    /* verilator lint_on ASCRANGE */
    output wire [6:0] receive_q,
    output logic [67:3] sampled
);
  for (genvar i = 3; i <= 67; ++i) begin
    assign pad[i] = en[i] ? data[i] : 1'bz;
  end
  for (genvar i = 1; i >= 0; --i) begin
    for (genvar j = 2; j <= 4; ++j) begin
      assign matrix_pad[i][j] = en[i*3+j+1] ? data[i*3+j+1] : 1'bz;
    end
  end
  for (genvar i = 2; i <= 8; ++i) begin
    assign reverse_pad[i] = en[i+1] ? data[i+1] : 1'bz;
  end
  assign q = pad;
  assign reverse_q = reverse_pad;
  assign receive_q = receive_pad;
  always @(posedge clk) sampled <= pad;
endmodule
