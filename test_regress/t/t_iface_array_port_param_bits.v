// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aviral Garg
// SPDX-License-Identifier: CC0-1.0

// $bits() of an interface array port must use the parameters of the interface
// actually connected, not the interface's own defaults.  A generate condition is
// elaborated while the port still names the unspecialized interface, so that is
// the position that regressed; the initial blocks cover the same widths once
// elaboration has finished.  WIDTH defaults to 16 so that falling back to the
// default is not mistaken for success.

interface Bus #(parameter int WIDTH = 16);
   logic [WIDTH-1:0] data;
endinterface

module OneDim #(parameter int N = 1) (Bus ports[N]);
   for (genvar i = 0; i < N; i++) begin : gen_check
      if ($bits(ports[i].data) != 8) begin : gen_fail
         // Printing $bits here would resolve correctly and read 8, contradicting the
         // condition, so report the condition instead of a misleading value.
         $error("1d elaboration: generate condition saw $bits(ports[%0d].data) != 8", i);
      end
   end
   initial begin
      if ($bits(ports[0].data) != 8) $stop;
      if ($bits(ports[N-1].data) != 8) $stop;
   end
endmodule

module TwoDim (Bus ports[2][3]);
   for (genvar i = 0; i < 2; i++) begin : gen_i
      for (genvar j = 0; j < 3; j++) begin : gen_j
         if ($bits(ports[i][j].data) != 8) begin : gen_fail
            $error("2d elaboration: generate condition saw $bits(ports[%0d][%0d].data) != 8",
                   i, j);
         end
      end
   end
   initial begin
      if ($bits(ports[0][0].data) != 8) $stop;
      if ($bits(ports[1][2].data) != 8) $stop;
   end
endmodule

// A scalar port has always resolved correctly; keep it so it stays that way.
module Scalar (Bus port);
   if ($bits(port.data) != 8) begin : gen_fail
      $error("scalar elaboration: generate condition saw $bits(port.data) != 8");
   end
   initial if ($bits(port.data) != 8) $stop;
endmodule

module t;
   Bus #(.WIDTH(8)) buses1[2] ();
   Bus #(.WIDTH(8)) buses2[2][3] ();
   Bus #(.WIDTH(8)) bus ();

   OneDim #(.N(2)) one (.ports(buses1));
   TwoDim two (.ports(buses2));
   Scalar three (.port(bus));

   initial begin
      if ($bits(buses1[0].data) != 8) $stop;
      if ($bits(buses2[1][2].data) != 8) $stop;
      if ($bits(bus.data) != 8) $stop;
      $write("*-* All Finished *-*\n");
      $finish;
   end
endmodule
