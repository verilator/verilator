// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

interface bus_if(interface gen_port);
endinterface

interface other_if;
endinterface

interface outer_if;
  other_if other();
  bus_if child(other);
endinterface

module t (
    bus_if bus,
    outer_if ifp
);
endmodule
