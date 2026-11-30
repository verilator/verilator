// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// IEEE 1800-2023 Annex D optional system tasks and functions

module t;
  reg [7:0] mem[4];
  reg [7:0] in_mem[4];
  reg [7:0] pat;
  integer val;
  wire w;

  initial begin
    val = $countdrivers(w);
    pat = $getpattern(in_mem[0]);
    $incsave("inc.dat");
    $input("cmds.txt");
    $key("key.txt");
    $nokey;
    $list(t);
    $log("log.txt");
    $nolog;
    $reset(0, 1, 2);
    val = $reset_count;
    val = $reset_value;
    $save("save.dat");
    $restart("save.dat");
    val = $scale(t);
    $scope(t);
    $showscopes(1);
    $showvars(val);
    $sreadmemb(mem, 0, 3, "00 01 10 11");
    $sreadmemh(mem, 0, 3, "00 01 10 11");
  end
endmodule
