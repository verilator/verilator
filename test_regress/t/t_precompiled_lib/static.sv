// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class cls;
  static local bit static_toggle = 1;
  static function void turn_on_toggle();
    static_toggle = 1;
  endfunction
  static function void turn_off_toggle();
    static_toggle = 0;
  endfunction
  static function bit is_toggled();
    return static_toggle;
  endfunction
  static int count = 5;
  static function void bump();
    count++;
  endfunction
endclass
