// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package enum_param_types;
  typedef enum int {
    BARE = 3,
    SV39 = 8
  } mode_e;
endpackage

package enum_param_alias;
  // Re-declares the type only; its items stay in enum_param_types
  typedef enum_param_types::mode_e alias_e;
endpackage

package enum_param_cls;
  class Cfg #(
      enum_param_types::mode_e MODE = enum_param_types::BARE
  );
    function int mode();
      return MODE;
    endfunction
  endclass

  class AliasCfg #(
      enum_param_alias::alias_e MODE = enum_param_types::BARE
  );
    function int mode();
      return MODE;
    endfunction
  endclass
endpackage

// Specializations in a scope that sees none of the enum items
package enum_param_user;
  class User;
    enum_param_cls::Cfg #(enum_param_types::SV39) m_cfg;
    enum_param_cls::AliasCfg #(enum_param_types::SV39) m_alias;

    function new();
      m_cfg = new;
      m_alias = new;
    endfunction

    function int total();
      return m_cfg.mode() + m_alias.mode();
    endfunction
  endclass
endpackage
