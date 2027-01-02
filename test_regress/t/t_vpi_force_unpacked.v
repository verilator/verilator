// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

import "DPI-C" context function int vpi_get_int(input string name);
import "DPI-C" context function void vpi_put_int(input string name, input int value);
import "DPI-C" context function void vpi_force_int(input string name, input int value);
import "DPI-C" context function void vpi_release_int(input string name);

module t;

  logic clk = 0;
  always #5 clk = ~clk;

  logic [6:0] arr[3:1]  /*verilator forceable*/;
  logic [6:0] arr2d[3:1][2:5];
  wire [6:0] net[2];
  logic [6:0] copy_src[2];
  logic [6:0] copy[2];
  logic [7:0] comb_src[2];
  logic [7:0] comb[2]  /*verilator forceable*/;
  wire [6:0] const_net[2]  /*verilator forceable*/;
  wire [6:0] vpi_net[2]  /*verilator forceable*/;  // Not forced by the design
  wire [7:0] seq[2]  /*verilator forceable*/;
  wire [7:0] seq_inv = ~seq[1];
  int seq_changes = 0;
  logic release_seq = 0;
  logic cond_en = 0;
  logic [7:0] cond[2]  /*verilator forceable*/ = '{8'h11, 8'h12};
  wire [6:0] rel_net[2]  /*verilator forceable*/;  // Only released by the design
  wire [6:0] alias_net[2];  // Forced by the design through its alias
  wire [6:0] alias_forceable[2]  /*verilator forceable*/;
  logic [7:0] by_ref[2]  /*verilator forceable*/ = '{8'h01, 8'h02};  // Only forced by a task
  logic [7:0] rel_ref[2]  /*verilator forceable*/ = '{8'h01, 8'h02};  // Only released by a task
  logic [7:0] blk_src[2] = '{8'h20, 8'h21};
  logic [7:0] blk[2]  /*verilator forceable*/ = '{8'h11, 8'h12};
  logic [7:0] pa[2]  /*verilator forceable*/;
  logic [7:0] mix[3]  /*verilator forceable*/ = '{8'h01, 8'h02, 8'h03};
  logic [64:0] wide[2]  /*verilator forceable*/ = '{65'h1, 65'h2};
  logic [7:0] chain_src[4];
  logic [7:0] chain[4]  /*verilator forceable*/;
  logic [7:0] dep[2]  /*verilator forceable*/;
  logic [6:0] src = 7'h40;
  string scope = $sformatf("%m");
  int cyc = 0;
  logic assigned;

  assign net[0] = 7'(cyc);
  assign net[1] = 7'(cyc + 1);
  assign const_net[0] = 7'h10;
  assign const_net[1] = 7'h11;
  assign vpi_net[0] = 7'h20;
  assign vpi_net[1] = 7'h21;
  assign seq[0] = 8'h11;
  assign seq[1] = 8'h11;
  assign rel_net[0] = 7'h30;
  assign rel_net[1] = 7'h31;
  alias alias_net = alias_forceable;
  assign alias_net[0] = 7'h40;
  assign alias_net[1] = 7'h41;
  assign copy_src[0] = 7'(cyc);
  assign copy_src[1] = 7'h22;
  always_comb copy = copy_src;
  assign comb_src[0] = 8'(cyc);
  assign comb_src[1] = 8'h23;
  always_comb comb = comb_src;
  assign chain_src[0] = 8'(cyc);
  assign chain_src[1] = 8'h31;
  assign chain_src[2] = 8'h32;
  assign chain_src[3] = 8'(cyc + 5);
  always_comb chain = chain_src;
  always_comb begin
    dep[0] = 8'(cyc);
    dep[1] = dep[0] ^ 8'h3;
  end

  task automatic force_ref(ref logic [7:0] x[2]);
    force x[0] = 8'h33;
  endtask
  task automatic release_ref(ref logic [7:0] x[2]);
    release x[0];
  endtask

  always @(seq[1]) ++seq_changes;
  always @(posedge release_seq) vpi_release_int({scope, ".seq[1]"});

  always_comb
    if (cond_en) force cond[0] = 8'h9;
    else release cond[0];

  initial begin
    foreach (blk[i]) `checkh(vpi_get_int($sformatf("%s.blk[%0d]", scope, i)), 32'(blk[i]));
    #1;
    // Neither a VPI release nor a VPI force of another element may lose a whole-array write
    blk = blk_src;
    vpi_release_int({scope, ".blk[1]"});
    `checkh(blk[1], 8'h21);
    vpi_force_int({scope, ".blk[0]"}, 32'h55);
    #1;
    blk_src[1] = 8'h31;
    #1;
    blk = blk_src;
    `checkh(blk[0], 8'h55);
    `checkh(blk[1], 8'h31);
    `checkh(vpi_get_int({scope, ".blk[1]"}), 32'h31);
    // A VPI force of one element must not lose the design's force of another
    force mix[1] = 8'haa;
    force wide[1] = 65'h1_0000_0000_0000_00bb;
    #1;
    vpi_force_int({scope, ".mix[0]"}, 32'h55);
    vpi_force_int({scope, ".wide[0]"}, 32'h66);
    #1;
    `checkh(mix[0], 8'h55);
    `checkh(mix[1], 8'haa);
    `checkh(wide[0], 65'h66);
    `checkh(wide[1], 65'h1_0000_0000_0000_00bb);
    vpi_force_int({scope, ".wide[1]"}, 32'h44);
    #1;
    `checkh(wide[1], 65'h44);
    vpi_release_int({scope, ".wide[1][3:0]"});
    #1;
    wide[1] = '1;
    #1;
    `checkh(wide[1], 65'h4f);
    // The design's force takes over from the VPI force, for the forced bits only
    vpi_force_int({scope, ".mix[2]"}, 32'h77);
    #1;
    force mix[0][3:0] = 4'hc;
    force mix[2] = 8'hbb;
    #1;
    `checkh(mix[0], 8'h5c);
    `checkh(vpi_get_int({scope, ".mix[0]"}), 32'h5c);
    vpi_force_int({scope, ".mix[1]"}, 32'h88);
    release mix[2];
    #1;
    `checkh(mix[0], 8'h5c);
    `checkh(mix[1], 8'h88);
    vpi_release_int({scope, ".mix[2]"});
    #1;
    `checkh(mix[2], 8'hbb);
    `checkh(vpi_get_int({scope, ".mix[2]"}), 32'hbb);
    // The last force wins, and any release ends it (IEEE 1800-2023 38.34)
    force seq[1] = blk_src[0];
    #1;
    release_seq = 1;
    #0;
    #0;
    `checkh(seq[1], 8'h11);
    #1;
    `checkh(seq[1], 8'h11);
    vpi_force_int({scope, ".seq[1]"}, 32'h55);
    #1;
    force seq[1] = blk_src[0];
    #1;
    blk_src[0] = 8'h22;
    #1;
    `checkh(seq[1], 8'h22);
    vpi_release_int({scope, ".seq[1]"});
    #1;
    `checkh(seq[1], 8'h11);
    vpi_force_int({scope, ".seq[1]"}, 32'h55);
    #1;
    force seq[1][3:0] = 4'hc;
    #1;
    `checkh(seq[1], 8'h5c);
    vpi_force_int({scope, ".seq[1]"}, 32'h66);
    #1;
    `checkh(seq[1], 8'h66);
    release seq[1];
    force seq[1][3:0] = 4'hc;
    #1;
    `checkh(seq[1], 8'h1c);
    vpi_release_int({scope, ".seq[1]"});
    #1;
    `checkh(seq[1], 8'h11);
    `checkh(vpi_get_int({scope, ".seq[1]"}), 32'h11);
    // Forcing and releasing the same value must not glitch
    seq_changes = 0;
    vpi_force_int({scope, ".seq[1]"}, 32'h11);
    #1;
    vpi_release_int({scope, ".seq[1]"});
    #1;
    `checkh(seq_changes, 0);
    // Release in the same time step as the force
    force seq[1] = 8'h22;
    vpi_release_int({scope, ".seq[1]"});
    #1;
    `checkh(seq[1], 8'h11);
    force seq[1] = 8'h22;
    vpi_force_int({scope, ".seq[1]"}, 32'h5a);
    vpi_release_int({scope, ".seq[1]"});
    #1;
    `checkh(seq[1], 8'h11);
    force seq[1][3:0] = 4'hc;
    vpi_force_int({scope, ".seq[1]"}, 32'h5a);
    vpi_release_int({scope, ".seq[1]"});
    #1;
    `checkh(seq[1], 8'h11);
    // Release forces by both VPI and the design
    force seq[1] = 8'h22;
    #1;
    vpi_force_int({scope, ".seq[1][7:4]"}, 32'hf);
    #1;
    `checkh(seq[1], 8'hf2);
    vpi_release_int({scope, ".seq[1]"});
    #1;
    `checkh(seq[1], 8'h11);
    // VPI force and release during evaluation
    vpi_force_int({scope, ".seq[1]"}, 32'h55);
    #0;
    `checkh(seq[1], 8'h55);
    vpi_force_int({scope, ".seq[1]"}, 32'h66);
    #0;
    `checkh(seq_inv, 8'h99);
    vpi_release_int({scope, ".seq[1]"});
    #0;
    `checkh(seq[1], 8'h11);
    // Releasing some bits must keep the design's force of the others
    force seq[1] = 8'hff;
    #1;
    vpi_release_int({scope, ".seq[1][3:0]"});
    #1;
    `checkh(seq[1], 8'hf1);
    vpi_release_int({scope, ".seq[1]"});
    #1;
    cond_en = 1;
    #1;
    `checkh(cond[0], 8'h09);
    cond_en = 0;
    // Releasing some bits must keep the VPI force of the others
    vpi_force_int({scope, ".seq[1]"}, 32'hff);
    #1;
    release seq[1][3:0];
    `checkh(seq[1][7:4], 4'hf);
    #1;
    `checkh(seq[1], 8'hf1);
    vpi_release_int({scope, ".seq[1]"});
    // The design's release also ends the VPI force
    release mix[1];
    mix[1] = 8'h22;
    vpi_force_int({scope, ".mix[0]"}, 32'h33);
    #1;
    `checkh(mix[0], 8'h33);
    `checkh(mix[1], 8'h22);
    vpi_release_int({scope, ".mix[0]"});
    #1;
    // The design's force and release must not lose a VPI force just before
    vpi_force_int({scope, ".mix[0]"}, 32'h44);
    force mix[1] = 8'haa;
    `checkh(vpi_get_int({scope, ".mix[0]"}), 32'h44);
    vpi_release_int({scope, ".mix[0]"});
    #1;
    `checkh(mix[0], 8'h44);
    vpi_force_int({scope, ".mix[0]"}, 32'h45);
    release mix[0];
    #1;
    `checkh(mix[0], 8'h45);
    release mix[1];
    force alias_net[1] = 7'h55;
    #1;
    `checkh(alias_forceable[1], 7'h55);
    `checkh(vpi_get_int({scope, ".alias_forceable[1]"}), 32'h55);
    release alias_net[1];
    #1;
    `checkh(alias_forceable[1], 7'h41);
    force_ref(by_ref);
    by_ref[0] = 8'h07;
    #1;
    `checkh(by_ref[0], 8'h33);
    release_ref(by_ref);
    by_ref[0] = 8'h07;
    #1;
    `checkh(by_ref[0], 8'h07);
    vpi_force_int({scope, ".rel_ref[0]"}, 32'h55);
    #1;
    `checkh(rel_ref[0], 8'h55);
    release_ref(rel_ref);
    rel_ref[0] = 8'h08;
    #1;
    `checkh(rel_ref[0], 8'h08);
`ifdef TEST_ASSIGN
    // verilator lint_off IEEEMAYDEPRECATE
    force pa[0] = 8'h77;
    assign pa[1] = 8'h66;
    // verilator lint_on IEEEMAYDEPRECATE
    `checkh(vpi_get_int({scope, ".pa[0]"}), 32'h77);
    pa = blk_src;
    `checkh(pa[1], 8'h66);
    #1;
    foreach (pa[i]) `checkh(vpi_get_int($sformatf("%s.pa[%0d]", scope, i)), 32'(pa[i]));
    `checkh(pa[1], 8'h66);
    // Procedural assign must not end a VPI force
    vpi_force_int({scope, ".pa[1]"}, 32'h55);
    #1;
    // verilator lint_off IEEEMAYDEPRECATE
    assign pa[1] = 8'h67;
    // verilator lint_on IEEEMAYDEPRECATE
    #1;
    `checkh(pa[1], 8'h55);
    vpi_release_int({scope, ".pa[1]"});
    #1;
    `checkh(pa[1], 8'h67);
`endif
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    src <= src + 7'h3;
    foreach (arr[i]) arr[i] <= 7'(cyc * 4 + i);
    foreach (arr2d[i, j]) arr2d[i][j] <= 7'(cyc * 4 + i * 16 + j);
`ifdef TEST_ASSIGN
    // verilator lint_off IEEEMAYDEPRECATE
    if (cyc == 1) assign assigned = 1'b1;  // Must not change what VPI reads of forced elements
    // verilator lint_on IEEEMAYDEPRECATE
`endif
    if (cyc == 2) begin
      force arr[1] = src;
      force arr2d[2][4][3:0] = 4'hf;
      force net[1] = 7'h55;
      force copy[1] = 7'h77;
      force comb[1] = 8'h66;
      force const_net[1] = 7'h44;
      force chain[2] = chain[1];
      force chain[1] = chain[3];
    end
    if (cyc == 5) begin
      release arr[1];
      release arr2d[2][4][3:0];
      release net[1];
      release copy[1];
      release comb[1];
      release const_net[1];
      release chain[1];
      release chain[2];
      release rel_net[1];
    end
    // Overrides the VPI force of the same element
    if (cyc == 9) force arr[2] = 7'h2a;
    if (cyc == 11) release arr[2];
    if (cyc == 13) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  always @(negedge clk) begin
    if (cyc >= 3 && cyc <= 5) begin
      `checkh(arr[1], src);
      `checkh(arr2d[2][4][3:0], 4'hf);
      `checkh(net[1], 7'h55);
      `checkh(copy[1], 7'h77);
      `checkh(comb[1], 8'h66);
      `checkh(const_net[1], cyc == 3 ? 7'h44 : 7'h11);
      `checkh(chain[1], 8'(cyc + 5));
      `checkh(chain[2], 8'(cyc + 5));
    end
    `checkh(vpi_net[1], (cyc == 4 || cyc == 5) ? 7'h33 : 7'h21);
    `checkh(rel_net[1], (cyc == 4 || cyc == 5) ? 7'h33 : 7'h31);
    if (cyc >= 1) `checkh(arr[3], 7'(cyc * 4 - 1));
    case (cyc)
      0: ;
      7, 9: `checkh(arr[2], 7'h61);
      10, 11: `checkh(arr[2], 7'h2a);
      default: `checkh(arr[2], 7'(cyc * 4 - 2));
    endcase
    `checkh(dep[1], 8'(cyc) ^ 8'h3);
    foreach (arr[i]) `checkh(vpi_get_int($sformatf("%s.arr[%0d]", scope, i)), 32'(arr[i]));
    foreach (arr2d[i, j]) begin
      `checkh(vpi_get_int($sformatf("%s.arr2d[%0d][%0d]", scope, i, j)), 32'(arr2d[i][j]));
    end
    `checkh(vpi_get_int({scope, ".net[1]"}), 32'(net[1]));
    `checkh(vpi_get_int({scope, ".copy[1]"}), 32'(copy[1]));
    foreach (comb[i]) `checkh(vpi_get_int($sformatf("%s.comb[%0d]", scope, i)), 32'(comb[i]));
    `checkh(vpi_get_int({scope, ".const_net[1]"}), 32'(const_net[1]));
    `checkh(vpi_get_int({scope, ".vpi_net[1]"}), 32'(vpi_net[1]));
    `checkh(vpi_get_int({scope, ".rel_net[1]"}), 32'(rel_net[1]));
    // The release ends the design's force, and the deposit is of the unforced value
    if (cyc == 3) vpi_release_int({scope, ".const_net[1]"});
    if (cyc == 4) vpi_put_int({scope, ".const_net[1]"}, 32'h11);
    if (cyc == 3) vpi_force_int({scope, ".vpi_net[1]"}, 32'h33);
    if (cyc == 4) vpi_put_int({scope, ".vpi_net[1]"}, 32'h21);
    if (cyc == 5) vpi_release_int({scope, ".vpi_net[1]"});
    if (cyc == 3) vpi_force_int({scope, ".rel_net[1]"}, 32'h33);
    if (cyc == 6) vpi_put_int({scope, ".rel_net[1]"}, 32'h31);
    if (cyc == 6) vpi_force_int({scope, ".arr[2]"}, 32'h61);
    if (cyc == 7) vpi_release_int({scope, ".arr[2]"});
    if (cyc == 8) vpi_force_int({scope, ".arr[2]"}, 32'h61);
    if (cyc == 7) vpi_force_int({scope, ".comb[1]"}, 32'h55);
    if (cyc == 8) vpi_release_int({scope, ".comb[1]"});
    // Must already agree in the same time step
    #1;
    foreach (comb[i]) `checkh(vpi_get_int($sformatf("%s.comb[%0d]", scope, i)), 32'(comb[i]));
    foreach (copy[i]) `checkh(vpi_get_int($sformatf("%s.copy[%0d]", scope, i)), 32'(copy[i]));
    `checkh(comb[1], (cyc >= 3 && cyc <= 5) ? 8'h66 : cyc == 7 ? 8'h55 : 8'h23);
  end

endmodule
