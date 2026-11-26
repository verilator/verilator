// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package projection_package;
  wire n;
endpackage

module projection_child(input bit d);
  wire n = d;
endmodule
module projection_parent_driven(output logic hit);
  wire n;
  always_comb begin
    case (1'b1)
      n: hit = 1'b1;
      default: hit = 1'b0;
    endcase
  end
endmodule


module projection_port_child(input wire [1:0] p);
  initial begin
    bit hit;
    #1;
    hit = 1'b0;
    case (1'b1)
      p[0]: hit = 1'b1;
      default: ;
    endcase
    `checkh(hit, 1'b1);
  end
endmodule

module t;
  bit drive_en;
  bit drive_value;
  wire a;
  logic [11:0] case_matches;
  integer side;
  string select_string;
  bit string_match;
  string left_string;
  string right_string;
  wire [1:0] bus;
  wire count_control;
  wire [1:0] packed_control;
  bit child_d;
  bit [1:0] port_value = 2'b01;
  tri1 pull_value;
  bit package_d;
  wire pull_order_value;
  logic parent_driven_hit;
  projection_child child(child_d);
  projection_port_child port_child(port_value);
  projection_parent_driven parent_driven(parent_driven_hit);


  assign a = drive_en ? drive_value : 1'bz;
  assign bus = 2'b1z;
  assign count_control = drive_en ? 1'b0 : 1'bz;
  assign projection_package::n = package_d;
  assign packed_control = {1'b0, count_control};
  assign parent_driven.n = child_d;


  function automatic logic impure();
    side = side + 1;
    return 1'b1;
  endfunction

  function automatic logic impure_zero();
    side = side + 1;
    return 1'b0;
  endfunction

  always_comb begin
    case_matches = '0;
    // verilator lint_off CASEWITHX
    case (a)
      1'bz | a: case_matches[0] = 1'b1;
      default: ;
    endcase
    case (a)
      1'bz & a: case_matches[1] = 1'b1;
      default: ;
    endcase
    case (a)
      a ? (1'bz | a) : 1'b0: case_matches[2] = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    casez (a)
      1'bz | a: case_matches[3] = 1'b1;
      default: ;
    endcase
    casez (a)
      1'bz & a: case_matches[4] = 1'b1;
      default: ;
    endcase
    casez (a)
      a ? (1'bz | a) : 1'b0: case_matches[5] = 1'b1;
      default: ;
    endcase
    // verilator lint_off CASEX
    casex (a)
      1'bz | a: case_matches[6] = 1'b1;
      default: ;
    endcase
    casex (a)
      1'bz & a: case_matches[7] = 1'b1;
      default: ;
    endcase
    casex (a)
      a ? (1'bz | a) : 1'b0: case_matches[8] = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEX
    case (a) inside
      1'bz | a: case_matches[9] = 1'b1;
      default: ;
    endcase
    case (a) inside
      1'bz & a: case_matches[10] = 1'b1;
      default: ;
    endcase
    case (a) inside
      a ? (1'bz | a) : 1'b0: case_matches[11] = 1'b1;
      default: ;
    endcase
  end

  initial begin
    logic item_match;
    logic range_match;

    drive_en = 1'b1;
    drive_value = 1'b0;
    child_d = 1'b1;
    package_d = 1'b1;
    #1;
    `checkh(a, 1'b0);
    `checkh(case_matches, 12'hff6);
    `checkh(parent_driven_hit, 1'b1);
    drive_value = 1'b1;
    #1;
    `checkh(a, 1'b1);
    `checkh(case_matches, 12'hfed);
    drive_en = 1'b0;
    #1;
    `checkh(a, 1'bz);
    `checkh(case_matches, 12'hff8);
    item_match = 1'b0;
    case (1'b1)
      child.n: item_match = 1'b1;
      default: ;
    endcase
    `checkh(item_match, 1'b1);

    item_match = 1'b0;
    case (1'b1)
      pull_value: item_match = 1'b1;
      default: ;
    endcase
    `checkh(item_match, 1'b1);
    item_match = 1'b0;
    case (1'b1)
      projection_package::n: item_match = 1'b1;
      default: ;
    endcase
    `checkh(item_match, 1'b1);

    item_match = 1'b0;
    case (1'b1)
      pull_order_value: item_match = 1'b1;
      default: ;
    endcase
    `checkh(item_match, 1'b1);

    range_match = 1'b0;
    case (1'b0) inside
      [1'bz : 1'b1]: range_match = 1'b1;
      default: ;
    endcase
    `checkh(range_match, 1'b0);
    range_match = 1'b0;
    case (1'b1) inside
      [1'b0 : 1'bz]: range_match = 1'b1;
      default: ;
    endcase
    `checkh(range_match, 1'b0);

    side = 0;
    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() + 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 1);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() - 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 2);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() * 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 3);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() / 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 4);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() % 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 5);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() ** 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 6);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() == 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 7);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() != 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 8);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() < 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 9);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (1'bz < impure()): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 10);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() <= 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 11);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (1'bz <= impure()): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 12);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() << 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 13);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() >> 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 14);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() ^ 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 15);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() && 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 16);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b1)
      (impure() || 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b1);
    `checkh(side, 17);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    // verilator lint_off SIDEEFFECT
    case (32'd1)
      $countbits({impure(), 1'bz}, 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    // verilator lint_on SIDEEFFECT
    `checkh(item_match, 1'b1);
    `checkh(side, 18);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() & 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 19);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b1)
      (impure() | 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b1);
    `checkh(side, 20);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (2'b00)
      (- {impure(), 1'bz}): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 21);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() <-> 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 22);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() <<< 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 23);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() >>> 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 24);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() ~^ 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 25);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (impure() -> 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 26);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'b0)
      (1'bz & impure()): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 27);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (2'b00)
      {2{(impure() & 1'bz)}}: item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 28);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (2'b00)
      (~ {impure(), 1'bz}): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b0);
    `checkh(side, 29);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    // verilator lint_off SIDEEFFECT
    case (32'd1)
      $countbits({impure(), 1'bz}, 1'bx, 1'bz, 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    // verilator lint_on SIDEEFFECT
    `checkh(item_match, 1'b1);
    `checkh(side, 30);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    // verilator lint_off SIDEEFFECT
    case (32'd1)
      $countbits({impure_zero(), 1'bz}, 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    // verilator lint_on SIDEEFFECT
    `checkh(item_match, 1'b1);
    `checkh(side, 31);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    // verilator lint_off SIDEEFFECT
    case (64'd1)
      64'($countbits({impure(), 1'bz}, 1'bz)): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    // verilator lint_on SIDEEFFECT
    `checkh(item_match, 1'b1);
    `checkh(side, 32);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    // verilator lint_off SIDEEFFECT
    case (32'd1) inside
      [32'd0:$countbits({impure(), 1'bz}, 1'bz)]: item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    // verilator lint_on SIDEEFFECT
    `checkh(item_match, 1'b1);
    `checkh(side, 33);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (32'd1)
      $countbits(bus, 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b1);

    drive_en = 1'b0;
    #1;
    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (32'd1)
      $countbits(a, packed_control[0]): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b1);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (32'd1)
      $countbits((a ? count_control : bus[0]), 1'bx): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b1);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (32'd0)
      $countbits((a ? count_control : bus[0]), 1'bz): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b1);

    drive_en = 1'b1;
    drive_value = 1'b1;
    #1;
    select_string = "same";
    left_string = "same";
    right_string = "other";
    string_match = 1'b0;
    case (select_string)
      (a ? left_string : right_string): string_match = 1'b1;
      default: ;
    endcase
    `checkh(string_match, 1'b1);
    drive_en = 1'b0;
    #1;

    item_match = 1'b0;
    casez (2'b0?)
      (a ? 2'bz0 : 2'bz1): item_match = 1'b1;
      default: ;
    endcase
    `checkh(item_match, 1'b0);

    item_match = 1'b0;
    // verilator lint_off CASEWITHX
    case (1'bx)
      (1'b1 ** {a, 1'b1}): item_match = 1'b1;
      default: ;
    endcase
    // verilator lint_on CASEWITHX
    `checkh(item_match, 1'b1);

    $write("*-* All Finished *-*\n");
    $finish;
  end
  pullup (pull_order_value);

endmodule
