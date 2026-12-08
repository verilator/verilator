// DESCRIPTION: Verilator: Verilog Test module
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2022 Geza Lore
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module a #(
    parameter N
) ();
  generate
    if (N > 1) begin
      // With N == 5, this will first expand N == 2, then expand N == 3,
      // which instantiates N == 2. This requires fixing up topological order
      // in V3Param.
      a #(.N(N / 2)) sub_lo ();
      a #(.N(N - N / 2)) sub_hi ();
    end
  endgenerate
endmodule

// Recursive interface instantiating itself with different parameters, from different branches
interface rec_if #(
    parameter int N = 1
);
  if (N > 2 && (N % 2) == 1) begin : g
    rec_if #(N / 2) sub_lo ();
    rec_if #(N - N / 2) sub_hi ();
    function automatic int leaves();
      return sub_lo.leaves() + sub_hi.leaves();
    endfunction
  end
  else if (N > 2) begin : g
    rec_if #(N / 2) sub ();
    function automatic int leaves();
      return 2 * sub.leaves();
    endfunction
  end
  else begin : g
    function automatic int leaves();
      return N;
    endfunction
  end
  function automatic int leaves();
    return g.leaves();
  endfunction
endinterface

module top ();
  a #(.N(5)) root ();

  rec_if #(.N(5)) rif ();
  rec_if #(.N(12)) rif12 ();

  initial begin
    `checkd(rif.leaves(), 5);
    `checkd(rif.g.sub_lo.leaves(), 2);
    `checkd(rif.g.sub_hi.leaves(), 3);
    `checkd(rif12.leaves(), 12);
    `checkd(rif12.g.sub.leaves(), 6);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
