// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class X;
  typedef enum int {
    INITIAL,
    RUNNING,
    SUSPENDED,
    COMPLETING,
    DONE
  } state_t;

  static
  string
  state_names[state_t] = '{
      INITIAL: "INITIAL",
      RUNNING: "RUNNING",
      SUSPENDED: "SUSPENDED",
      COMPLETING: "COMPLETING",
      DONE: "DONE"
  };
  protected state_t state;

  function new();
    this.state = INITIAL;
    `checks(state_names[this.state], "INITIAL");
    this.state = RUNNING;
    `checks(state_names[this.state], "RUNNING");
  endfunction

endclass

module t;

  initial begin
    automatic X x = new;
    typedef enum bit [1:0] {
      A,
      B,
      C,
      D
    } key_t;
    typedef enum bit [1:0] {OTHER = 2} other_t;
    typedef enum bit [7:0] {WIDE} wide_key_t;
    automatic int entries[key_t];
    automatic int wide_entries[wide_key_t];
    automatic int sum;
    automatic bit [9:0] wide_key = 10'd258;

    // The index expression shall be evaluated in terms
    // of a cast to the index type (IEEE 1800-2023 7.8.4)
    // verilator lint_off WIDTHTRUNC
    for (int i = 0; i < 4; ++i) entries[i] = 40 + i;
    entries[wide_key]++;
    // verilator lint_on WIDTHTRUNC
    `checkd(entries[C], 43);
    `checkd(entries[OTHER], 43);
    `checkd(entries.num(), 4);
    foreach (entries[key]) sum += entries[key];
    `checkd(sum, 167);
    entries.delete(2);
    `checkd(entries.exists(2), 0);

    // verilator lint_off WIDTHEXPAND
    wide_entries[4'hf + 4'h1] = 16;
    // verilator lint_on WIDTHEXPAND
    `checkd(wide_entries.exists(8'h10), 1);
    `checkd(wide_entries.exists(8'h00), 0);

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
