// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2018 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%p exp=%p\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  integer cyc = 0;
  reg [63:0] crc;
  reg [63:0] sum;

  // Take CRC data and apply to testblock inputs
  wire [31:0] in = crc[31:0];

  Test test (  /*AUTOINST*/
      // Inputs
      .clk(clk),
      .in(in[31:0])
  );

  Test2 test2 (  /*AUTOINST*/
      // Inputs
      .clk(clk),
      .in(in[31:0])
  );

  TestGen testGen (  /*AUTOINST*/
      // Inputs
      .clk(clk),
      .in(in[31:0])
  );

  UnpackedSamples unpacked_samples(clk, in);
  UnpackedStable unpacked_stable (clk);

  // Test loop
  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    if (cyc == 0) begin
      // Setup
      crc <= 64'h5aef0c8d_d70a4497;
    end
    else if (cyc < 10) begin
    end
    else if (cyc < 90) begin
    end
    else if (cyc == 99) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule

class Holder;
  bit [6:0] x;
  function bit [6:0] get();
    return x;
  endfunction
  function Holder self();
    return this;
  endfunction
  function bit [7:0] plus(bit [7:0] a);
    return a + 8'(x);
  endfunction
endclass

interface HolderIf;
  bit [6:0] x;
endinterface

module UnpackedSamples(input clk, input [31:0] in);
  typedef bit [14:0] ascending_t [3:1];
  bit [7:0] values[2];
  bit [7:0] previous[2];
  bit [7:0] previous2[2];
  ascending_t ascending;
  ascending_t previous_ascending;
  bit [6:0] matrix[1:0][4:6];
  bit [6:0] previous_matrix[1:0][4:6];
  bit [7:0] slice_values[4];
  bit [7:0] previous_slice[2];
  bit [7:0] previous_slice2[2];
  bit [14:0] previous_descending[3:2];
  bit [6:0] previous_row[4:6];
  bit [6:0] previous_selected_row[4:6];
  bit row_index;
  logic [7:0] unchanged[2] = '{8'h11, 8'h22};
  int cycles = 0;
  bit seen_stable = 0;
  bit seen_changed = 0;

  always @(negedge clk) begin
    row_index = in[0];
    if (cycles % 2 == 0) begin
      values[0] = in[7:0];
      values[1] = in[15:8];
      ascending[3] = in[14:0];
      ascending[1] = in[29:15];
      matrix[(cycles / 2) % 2][4 + cycles % 3] = in[6:0];
      slice_values[0] = in[7:0];
      slice_values[1] = in[15:8];
      slice_values[2] = in[23:16];
      slice_values[3] = in[31:24];
    end
  end

  always @(posedge clk) begin
    cycles <= cycles + 1;
    previous <= values;
    previous2 <= previous;
    previous_ascending <= ascending;
    previous_matrix <= matrix;
    previous_slice <= slice_values[0:1];
    previous_slice2 <= previous_slice;
    previous_descending <= ascending[3:2];
    previous_row <= matrix[0];
    previous_selected_row <= matrix[row_index];
    `checkh($past(values), previous)
    `checkh($past(values, 2), previous2)
    `checkh($past(ascending), previous_ascending)
    `checkh($past(matrix), previous_matrix)
    `checkh($past(slice_values[0:1]), previous_slice)
    `checkh($past(slice_values[0:1], 2), previous_slice2)
    `checkh($past(ascending[3:2]), previous_descending)
    `checkh($past(matrix[0]), previous_row)
    `checkh($past(matrix[row_index]), previous_selected_row)
    `checkh($sampled(slice_values[0:1]), slice_values[0:1])
    `checkh($sampled(matrix[row_index]), matrix[row_index])
    `checkh($stable(slice_values[0:1]), slice_values[0:1] == previous_slice)
    `checkh($changed(slice_values[0:1]), slice_values[0:1] != previous_slice)
    `checkh($stable(matrix[0]), matrix[0] == previous_row)
    `checkh($changed(matrix[row_index]), matrix[row_index] != previous_selected_row)
    `checkh($past(unchanged[0:1]), unchanged)
    `checkh($sampled(values), values)
    `checkh($sampled(matrix), matrix)
    `checkh($stable(values), values == previous)
    `checkh($changed(values), values != previous)
    `checkh($stable(ascending), ascending == previous_ascending)
    `checkh($stable(matrix), matrix == previous_matrix)
    if ($stable(values)) seen_stable = 1;
    if ($changed(values)) seen_changed = 1;
    if (cycles == 90) begin
      `checkh(seen_stable, 1'b1)
      `checkh(seen_changed, 1'b1)
    end
  end

  assert property (@(posedge clk) $stable(unchanged)) else `stop;
  assert property (@(posedge clk) unchanged == $past(unchanged)) else `stop;
  assert property (@(posedge clk) $stable(values) == (values == previous)) else `stop;
  global clocking @(posedge clk);
  endclocking
  assert property (@(posedge clk) $past_gclk(values) == previous) else `stop;
  assert property (@(posedge clk) $stable_gclk(values) == (values == previous)) else `stop;
  assert property (@(posedge clk) $changed_gclk(values) == (values != previous)) else `stop;
  property matrix_stable(v);
    $stable(v) == (matrix == previous_matrix);
  endproperty
  assert property (@(posedge clk) matrix_stable(matrix)) else `stop;

  typedef bit [7:0] pair_t [2];
  property constructed_samples(pair_t v);
    $past(v[0]) == 8'h11 && $past(v[1]) == 8'h22;
  endproperty
  assert property (@(posedge clk) constructed_samples(pair_t'{8'h11, 8'h22}))
  else `stop;

  // Selects from a call's result keep the elements the call returns
  typedef bit [7:0] triple_t[3];
  function automatic triple_t build(bit [7:0] x);
    return '{8'h11, x, 8'h33};
  endfunction
  function automatic bit [23:0] build_packed(bit [7:0] x);
    return {8'h11, x, 8'h33};
  endfunction
  bit [7:0] arg;
  bit [7:0] previous_arg;
  always @(posedge clk) begin
    arg <= in[7:0];
    previous_arg <= arg;
    `checkh($past(build(arg)[0:1]), pair_t'{8'h11, previous_arg})
    `checkh($past(build(arg)[2]), 8'h33)
    `checkh($past(build_packed(arg)[23:8]), {8'h11, previous_arg})
  end

  // A slice or select of a conditional argument keeps the elements of the picked branch
  localparam triple_t LOW = '{8'h11, 8'h22, 8'h33};
  localparam triple_t HIGH = '{8'h44, 8'h55, 8'h66};
  function automatic bit [7:0] head(pair_t v);
    return v[0];
  endfunction
  property picked_head(triple_t t, bit [7:0] expected);
    $past(head(t[0:1])) == expected;
  endproperty
  bit pick;
  bit previous_pick;
  always @(negedge clk) pick = in[27];
  always @(posedge clk) previous_pick <= pick;
  assert property (@(posedge clk) picked_head(pick ? HIGH : LOW, previous_pick ? 8'h44 : 8'h11))
  else `stop;
  property picked_first(triple_t t, bit [7:0] expected);
    $past(t[0]) == expected;
  endproperty
  assert property (@(posedge clk) picked_first(pick ? HIGH : LOW, previous_pick ? 8'h44 : 8'h11))
  else `stop;
  localparam bit [23:0] PACKED_LOW = 24'h112233;
  localparam bit [23:0] PACKED_HIGH = 24'h445566;
  property picked_top(bit [23:0] t, bit [7:0] expected);
    $past(t[23:16]) == expected;
  endproperty
  assert property (@(posedge clk) picked_top(
      pick ? PACKED_HIGH : PACKED_LOW, previous_pick ? 8'h44 : 8'h11
  ))
  else `stop;

  // A select of a value keeps the value's default parts, a select at an unknown index is the
  // element type's default
  property low_nibble(bit [7:0] t, bit [3:0] expected);
    $past(t[3:0]) == expected;
  endproperty
  bit [3:0] previous_sum = 4'h1;
  always @(posedge clk) previous_sum <= arg[3:0] + 4'h1;
  assert property (@(posedge clk) low_nibble({arg[3:0], 4'h1}, 4'h1))
  else `stop;
  assert property (@(posedge clk) low_nibble(arg + 8'h11, previous_sum))
  else `stop;
  function automatic logic [1:0] same(logic [1:0] x);
    return x;
  endfunction
  logic [1:0] index;
  bit [7:0] previous_indexed = 8'h00;
  bit [7:0] previous_called = 8'h00;
  always @(negedge clk) index = {1'b0, in[28]};
  always @(posedge clk) begin
    previous_indexed <= LOW[index];
    previous_called <= LOW[same(index)];
    `checkh($past(LOW[index]), previous_indexed)
    `checkh($past(LOW[same(index)]), previous_called)
  end

  // Arguments and members of any type have their type's default value before the first sample
  typedef struct {
    bit [6:0] x;
    bit [2:0] init = 3'd5;
    bit [6:0] q[$];
  } item_t;
  typedef item_t items_t[2];
  typedef bit [6:0] dyn_t[];
  typedef bit [6:0] assoc_t[int];
  typedef bit [6:0] wild_t[*];
  typedef union {
    bit [1:0] a;
    bit b;
  } choice_t;
  function automatic bit [29:0] summarize(item_t s, items_t sa, dyn_t d, assoc_t a, wild_t w,
                                          choice_t u, string text, real level);
    return {1'b1, s.x, sa[1].x, sa[0].init, 2'(s.q.size()), 2'(d.size()), 2'(a.num()),
            2'(w.num()), u.a, text.len() > 0, level > 0.5};
  endfunction
  item_t item;
  items_t items;
  dyn_t dyn;
  assoc_t assoc;
  wild_t wild;
  choice_t choice;
  string text;
  real level;
  bit [28:0] previous_summary = {7'd0, 7'd0, 3'd5, 12'd0};
  bit [2:0] previous_init = 3'd5;
  always @(negedge clk) begin
    item.x = in[6:0];
    item.q.delete();
    repeat (int'(in[8:7])) item.q.push_back(7'd0);
    items[1].x = in[15:9];
    items[0].init = in[18:16];
    dyn = new[int'(in[20:19])];
    assoc.delete();
    if (in[21]) assoc[1] = 7'd0;
    wild.delete();
    if (in[22]) wild[2] = 7'd0;
    choice.a = in[26:25];
    text = in[23] ? "abc" : "";
    level = in[24] ? 1.0 : 0.0;
  end
  always @(posedge clk) begin
    previous_summary <= summarize(item, items, dyn, assoc, wild, choice, text, level)[28:0];
    previous_init <= items[0].init;
    `checkh($past(summarize(item, items, dyn, assoc, wild, choice, text, level)[28:0]),
            previous_summary)
    `checkh($past(items[0].init), previous_init)
  end

  // Members of a class or virtual interface handle, and methods called on it, have their type's
  // default value before the first sample
  Holder holder;
  HolderIf holder_if ();
  virtual HolderIf vif;
  function automatic Holder get_cfg();
    return holder;
  endfunction
  function automatic virtual HolderIf get_vif();
    return vif;
  endfunction
  bit [6:0] previous_held = 7'd0;
  bit [6:0] previous_vif = 7'd0;
  bit previous_seeded = 0;
  initial begin
    holder = new;
    vif = holder_if;
  end
  always @(negedge clk) begin
    holder.x = in[6:0];
    holder_if.x = in[13:7];
  end
  always @(posedge clk) begin
    previous_held <= holder.x;
    previous_vif <= holder_if.x;
    previous_seeded <= holder.get_randstate() != "";
    `checkh($past(holder.x), previous_held)
    `checkh($past(holder.get()), previous_held)
    `checkh($past(holder.get_randstate() != ""), previous_seeded)
    `checkh($past(vif.x), previous_vif)
    `checkh($past(get_cfg().x), previous_held)
    `checkh($past(1 + get_cfg().x), 1 + previous_held)
    `checkh($past(get_cfg().get()), previous_held)
    `checkh($past(get_cfg().self().x), previous_held)
    `checkh($past(get_cfg().get_randstate() != ""), previous_seeded)
    `checkh($past(get_vif().x), previous_vif)
  end

  // Methods of a handle initialized at its declaration run on that handle, built-in methods of
  // other types run on the default value
  Holder fixed = new;
  function automatic Holder get_fixed();
    return fixed;
  endfunction
  int previous_queue_size = 0;
  always @(posedge clk) begin
    previous_queue_size <= item.q.size();
    `checkh($past(fixed.plus(arg)), previous_arg)
    `checkh($past(fixed.get_randstate() != ""), 1'b1)
    `checkh($past(get_fixed().get_randstate() != ""), 1'b1)
    `checkh($past(get_fixed().plus(8'd5)), 8'd5)
    `checkh($past(item.q.size()), previous_queue_size)
  end
endmodule

// An array set once is stable after the first sample
module UnpackedStable (
    input clk
);
  bit started = 0;
  logic [7:0] values[2];
  initial values = '{8'h11, 8'h22};
  always @(negedge clk) started <= 1;
  assert property (@(posedge clk) disable iff (!started) $stable(values))
  else `stop;
  assert property (@(posedge clk) disable iff (!started) values == $past(values))
  else `stop;
endmodule

module Test (  /*AUTOARG*/
    // Inputs
    clk,
    in
);

  input clk;
  input [31:0] in;

  reg [31:0] dly0;
  reg [31:0] dly1;
  reg [31:0] dly2;
  reg [31:0] dly3;
  reg [31:0] dly0Inc;
  reg [31:0] dly1Inc;
  reg [31:0] dly2Inc;
  reg [31:0] dly3Inc;

  // If called in an assertion, sequence, or property, the appropriate clocking event.
  // Otherwise, if called in a disable condition or a clock expression in an assertion, sequence, or prop, explicit.
  // Otherwise, if called in an action block of an assertion, the leading clock of the assertion is used.
  // Otherwise, if called in a procedure, the inferred clock
  // Otherwise, default clocking

  always @(posedge clk) begin
    dly0 <= in;
    dly1 <= dly0;
    dly2 <= dly1;
    dly3 <= dly2;
    dly0Inc <= in + 1;
    dly1Inc <= dly0Inc;
    dly2Inc <= dly1Inc;
    dly3Inc <= dly2Inc;
    if ($time > 40) begin
      // $past(expression, ticks, expression, clocking)
      // In clock expression
      if (dly0 != $past(in)) $stop;
      if (dly0 != $past(in,)) $stop;
      if (dly1 != $past(in, 2)) $stop;
      if (dly1 != $past(in, 2,)) $stop;
      if (dly1 != $past(in, 2,,)) $stop;
      if (dly0Inc != $past(in + 1)) $stop;
      if (dly0Inc != $past(in + 1,)) $stop;
      if (dly1Inc != $past(in + 1, 2)) $stop;
      if (dly1Inc != $past(in + 1, 2,)) $stop;
      if (dly1Inc != $past(in + 1, 2,,)) $stop;
      // $sampled(expression) -> expression
      if (in != $sampled(in)) $stop;
    end
  end

  assert property (@(posedge clk) $time < 40 || dly0 == $past(in));
  assert property (@(posedge clk) $time < 40 || dly0Inc == $past(in + 1));

endmodule

module Test2 (  /*AUTOARG*/
    // Inputs
    clk,
    in
);

  input clk;
  input [31:0] in;

  reg [31:0] dly0;
  reg [31:0] dly1;

  always @(posedge clk) begin
    dly0 <= in;
    dly1 <= dly0;
  end

  default clocking @(posedge clk);
  endclocking
  assert property (@(posedge clk) $time < 40 || dly1 == $past(in, 2));

endmodule

module TestGen (
    input clk,
    input [31:0] in
);

  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  // Changes on negedge, so stable at the posedge of the generate block clocks below
  logic [31:0] inNeg;
  always @(negedge clk) inNeg <= in;

  for (genvar g = 0; g < 2; ++g) begin : gen
    // Same-named variables in different generate blocks have their own history
    wire [31:0] val = in + g;
    logic [31:0] valDly;
    always @(posedge clk) begin
      valDly <= val;
      if (cyc > 1) `checkd($past(val), valDly);
    end

    // Same-named clocks in different generate blocks have their own history
    wire gclk = cyc[g];
    logic [31:0] inNegDly;
    always @(posedge gclk) begin
      inNegDly <= inNeg;
      if (cyc > 8) `checkd($past(inNeg), inNegDly);
    end
  end

endmodule
