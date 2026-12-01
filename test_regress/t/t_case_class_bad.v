// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

class Cls;
endclass

class Other;
endclass

module t;
  Cls cls;
  Other other;

  initial begin
    cls = new;
    other = new;
    case (cls)
      1'b1: ;
      default: ;
    endcase
    case (cls)
      other: ;
      default: ;
    endcase
    begin : nullable_array_pairs
      bit null_item_array [0:1];
      case (null)
        null_item_array: ;
        default: ;
      endcase
      case (null_item_array)
        null, null, null_item_array: ;
        default: ;
      endcase
    end
  end
endmodule
