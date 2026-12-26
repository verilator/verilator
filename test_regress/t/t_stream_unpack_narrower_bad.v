// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Geza Lore
// SPDX-License-Identifier: CC0-1.0

module t;

  logic [30:0] packed_data;
  logic [60:0] packed_data2;
  logic [7:0] stream[4];

  initial begin
    packed_data = 31'h12345678;
    {>>{stream}} = packed_data;  // IEEE 11.4.14 stream width error
    packed_data = {>>{stream}};  // IEEE 11.4.14 stream width error
    stream = {>>{packed_data2}};  // IEEE 11.4.14 stream width error
    {>>{packed_data2}} = stream;  // IEEE 11.4.14 stream width error
    packed_data = {>>{packed_data2}};  // IEEE 11.4.14 stream width error
  end

endmodule
