// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin \
  $write("%%Error: %s:%0d: got=%h exp=%h (%s !== %s)\n", \
         `__FILE__, `__LINE__, (gotv), (expv), `"gotv`", `"expv`"); \
  `stop; \
end while (0)
// verilog_format: on

module child;
  int count;
  task check();
    check_child: assert (1) ++count;
  endtask
endmodule

module t;
  int count;
  child a ();
  child b ();
  child c ();

  let OFF = 4;
  let UNIQUE = 32;
  let UNIQUE0 = 64;
  let PRIORITY = 128;
  logic directive_type = 1'b1;
  parameter int LEVELS = 0;

  initial begin
    $assertcontrol(OFF, UNIQUE);
    $assertcontrol(OFF, UNIQUE0);
    $assertcontrol(OFF, PRIORITY);
    $assertcontrol(OFF, 1, directive_type);

    $assertoff(1, c.check.check_child);
    c.check();
    `checkh(c.count, 0);
    $asserton;
    $assertcontrol(4, 15, 7, 0, a, b);
    b.check();
    `checkh(b.count, 0);
    $asserton;
    $assertoff(1);
    assert (1) ++count;
    `checkh(count, 0);
    $asserton;
    $assertoff(LEVELS, c);
    c.check();
    `checkh(c.count, 0);
    $asserton;
    $assertoff(1 - 1);
    assert (1) ++count;
    `checkh(count, 0);
    $asserton;
    assert (1) ++count;
    `checkh(count, 1);

    $assertpasson(count);
    $assertpasson(0, t);
    $assertpassoff(count);
    $assertpassoff(0, t);
    $assertfailon;
    $assertfailon(count);
    $assertfailon(0, t);
    $assertfailoff(count);
    $assertfailoff(0, t);
    $assertnonvacuouson;
    $assertnonvacuouson(count);
    $assertnonvacuouson(0, t);
    $assertvacuousoff(count);
    $assertvacuousoff(0, t);
    $assertoff(, t);
    $assertoff(get_level());
    $asserton(const_level(1));

    $display("*-* All Finished *-*");
    $finish;
  end

  function automatic int get_level();
    return count;
  endfunction

  function automatic int const_level(input int level);
    return level - 1;
  endfunction
endmodule
