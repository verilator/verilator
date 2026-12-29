// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Logic computing variables only read by the run time model descriptors runs on
// demand. Each procedure is marked with how it runs:
// 'NoOpt' with the simulation, 'Seq' with the simulation only while tracing is
// enabled, and 'Comb' only when the descriptors are read. When traced, the
// model is dumped at time 0, then every 4th cycle, after the falling edge.

`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);

interface ifc;
  int seqValue;
  int combValue;
  int rdValue;
endinterface

class Cls;
  int seqValue;
  int combValue;
  int negValue;
  // Writes the member without writing the handle, so logic reading it is not triggered
  function void setNegValue(int value);
    negValue = value;
  endfunction
endclass

module t (
    input clk
);
  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;  // NoOpt

  // Combinational logic only read by the descriptors

  // Computed from state
  int combOnly;
  always_comb combOnly = cyc * 3;  // Comb
  // Computed from other such logic
  int combChain;
  always @* combChain = combOnly + cyc;  // Comb
  // Assigned on all paths
  int combIf;
  always_comb begin  // Comb
    if (cyc[2]) combIf = cyc * 5;
    else combIf = -cyc;
  end
  // Unpacked array and struct, assigned by element and member
  int combArr[2];
  always_comb begin  // Comb
    combArr[0] = cyc * 7;
    combArr[1] = cyc * 9;
  end
  struct {
    int a;
    int b;
  } combStruct;
  always_comb begin  // Comb
    combStruct.a = cyc * 11;
    combStruct.b = cyc * 13;
  end

  // Accesses through virtual interface and class handles affect the simulation

  ifc i ();
  virtual ifc vif = i;
  Cls obj = new;

  // Stateful logic writing through the handles, and 'seqCnt', otherwise only
  // read by the descriptors
  int seqCnt = 0;
  always @(posedge clk) begin  // NoOpt
    seqCnt <= seqCnt + 1;
    vif.seqValue = seqCnt + 1;
    obj.seqValue = seqCnt + 1;
  end

  // Combinational logic computing 'combDbg', otherwise only read by the
  // descriptors, which logic writing through the handles reads
  int combDbg;
  always_comb combDbg = cyc + 1;  // NoOpt
  always @* begin  // NoOpt
    vif.combValue = combDbg;
    obj.combValue = combDbg;
  end

  // Combinational logic computing 'i.rdValue', otherwise only read by the
  // descriptors, which logic reads through the virtual interface
  always_comb i.rdValue = cyc + 2;  // NoOpt

  always @(negedge clk) begin  // NoOpt
    `checkd(i.seqValue, cyc);
    `checkd(obj.seqValue, cyc);
    `checkd(i.combValue, cyc + 1);
    `checkd(obj.combValue, cyc + 1);
    `checkd(vif.rdValue, cyc + 2);
    if (cyc == 12) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // Combinational logic that might draw from the random number generator the
  // simulation also uses, otherwise only read by the descriptors
  int rndCyc;
  always_comb rndCyc = cyc * 17 + (cyc < 0 ? int'($urandom()) : 0);  // NoOpt

  // Combinational logic holding state, only read by the descriptors: logic
  // inferring a latch, a latch built from gates, or logic writing a variable
  // other logic also writes. After time 0, the latches only change between
  // dumps, and the last write before each dump is on the falling edge.

  // Latches 'cyc * 10', computed by other logic, while 'cyc' is 3
  int cycX10;
  always_comb cycX10 = cyc * 10;  // Seq
  int latched = 0;
  // verilator lint_off LATCH
  always @* if (cyc == 3) latched = cycX10;  // Seq
  // verilator lint_on LATCH

  // Reset while 'cyc' is 0 or 6, and set while 'cyc' is 2
  // verilator lint_off UNOPTFLAT
  logic srQ, srQn;
  always_comb srQ = ~((cyc == 0 || cyc == 6) | srQn);  // Seq
  always_comb srQn = ~((cyc == 2) | srQ);  // Seq
  // verilator lint_on UNOPTFLAT

  // Combinational logic reading an element of an array it writes another
  // element of. Scheduling sees a loop through the array.
  // verilator lint_off ALWCOMBORDER
  // verilator lint_off UNOPTFLAT
  int chainArr[2];
  always_comb chainArr[0] = cyc * 15;  // Seq
  always_comb chainArr[1] = chainArr[0] + 1;  // Seq
  // verilator lint_on UNOPTFLAT
  // verilator lint_on ALWCOMBORDER

  // As 'chainArr', but reading the other element only in unreachable code.
  // Scheduling still sees a loop through the array.
  // verilator lint_off UNOPTFLAT
  int deadArr[2];
  always_comb begin : deadOuter  // Seq
    begin : deadInner
      deadArr[0] = cyc * 19;
      if (cyc[0]) disable deadOuter;
      else disable deadInner;
      deadArr[0] = deadArr[1];
    end
  end
  // verilator lint_on UNOPTFLAT

  // 'cyc' after the rising edge, and 'cyc + 100' after the falling edge
  // verilator lint_off MULTIDRIVEN
  int multi;
  always @* multi = cyc;  // Seq
  always @(negedge clk) multi = cyc + 100;  // Seq
  // verilator lint_on MULTIDRIVEN

  // As 'multi', but written on the falling edge by a recursive function.
  // Variables written by functions are not optimized.
  // verilator lint_off MULTIDRIVEN
  int multiFunc;
  always @* multiFunc = cyc;  // NoOpt
  function automatic void setMultiFunc(int n);
    if (n == 0) multiFunc = cyc + 100;
    else setMultiFunc(n - 1);
  endfunction
  always @(negedge clk) setMultiFunc(1);  // NoOpt
  // verilator lint_on MULTIDRIVEN

  // As 'multi', but written on the falling edge by an initial block
  // verilator lint_off MULTIDRIVEN
  int multiInitial;
  always @* multiInitial = cyc;  // Seq
  initial forever @(negedge clk) multiInitial = cyc + 100;  // NoOpt
  // verilator lint_on MULTIDRIVEN

  // As 'multi', but written on the falling edge by a forked process
  // verilator lint_off MULTIDRIVEN
  int multiFork;
  always @* multiFork = cyc;  // Seq
  initial  // NoOpt
  fork
    forever @(negedge clk) multiFork = cyc + 100;
  join_none
  // verilator lint_on MULTIDRIVEN

  // Combinational logic reading values whose changes do not trigger it, only
  // read by the descriptors

  // 'cyc' plus the time it last changed
  time cycTime;
  always_comb cycTime = $time + 64'(cyc);  // Seq

  // 'cyc' plus the value the falling edge before its last change wrote
  int objSum;
  always @(negedge clk) obj.setNegValue(cyc);  // NoOpt
  always_comb objSum = cyc + obj.negValue;  // Seq

  // 'cyc' plus whether the object, formatted when 'cyc' last changed, differs
  // from a new one. The falling edge toggles the difference.
  Cls fmtObj = new;
  Cls newObj = new;
  always @(negedge clk) fmtObj.setNegValue(~fmtObj.negValue);  // NoOpt
  int fmtDiff;
  always_comb fmtDiff = cyc + int'($sformatf("%p", fmtObj) != $sformatf("%p", newObj));  // Seq

  // 'cyc', as the event fired when it last changed
  event ev;
  always @(posedge clk) ->ev;  // Seq
  int evCyc;
  always_comb evCyc = ev.triggered ? cyc : 0;  // Seq
endmodule
