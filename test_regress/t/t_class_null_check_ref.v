// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Qualcomm Technologies, Inc. and/or its subsidiaries.
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Cls;
  static Cls pool[$];
  int x;
  // Drops the caller's only handle to this object, then makes a new one
  function Cls renew(int i);
    renew = null;
    if (i < 0) return null;
    x = i;
    renew = this;
  endfunction
  function void repool(int i);
    pool.delete();
    x = i;
    pool.push_back(this);
  endfunction
  function void post_randomize();
    repool(8);
  endfunction
endclass

module t;
  Cls h;
  Cls others[$];

  // Writes through 'r' after a delay, while the caller's handle to the object of 'r' changed
  task automatic write_later(ref int r);
    #10;
    r = 42;
  endtask

  initial begin
    Cls n;
    Cls filler[$];
    n = new;
    // Kept again twice in a time step
    n = n.renew(4);
    n = n.renew(5);
    begin
      automatic Cls c = new;
      Cls::pool.push_back(c);
      c = null;
    end
    Cls::pool[0].repool(6);
    // The objects, if freed at the end of this time step, may have their memory reused
    #1;
    repeat (16) begin
      automatic Cls c = new;
      filler.push_back(c);
    end
    `checkd(n.x, 5);
    `checkd(Cls::pool[0].x, 6);
    // Kept again in a later time step
    Cls::pool[0].repool(7);
    #1;
    repeat (16) begin
      automatic Cls c = new;
      filler.push_back(c);
    end
    `checkd(Cls::pool[0].x, 7);
    // Kept again by a randomize hook
    void'(Cls::pool[0].randomize());
    #1;
    repeat (16) begin
      automatic Cls c = new;
      filler.push_back(c);
    end
    `checkd(Cls::pool[0].x, 8);
    foreach (filler[i]) `checkd(filler[i].x, 0);
  end

  initial begin
    process p1, p2;
    // A std::process object kept again by process::self()
    p1 = process::self();
    p1 = null;
    p2 = process::self();
    #1;
    p1 = process::self();
    `checkd(p1 == p2, 1);
  end

  initial begin
    h = new;
    fork
      write_later(h.x);
    join_none
    #1;
    h = null;
    // New objects may reuse the memory of the object of 'r' if it was freed
    #1;
    repeat (16) begin
      automatic Cls c = new;
      others.push_back(c);
    end
    #20;
    foreach (others[i]) `checkd(others[i].x, 0);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
