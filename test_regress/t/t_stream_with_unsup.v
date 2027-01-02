// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  typedef bit [7:0] b8_t;
  typedef bit [15:0] b16_t;

  int i_header;
  int i_len;
  byte i_data[];
  int i_crc;

  int o_header;
  int o_len;
  byte o_data[];
  int o_crc;

  initial begin
    begin
      byte pkt[$];

      i_header = 12;
      i_len = 5;
      i_data = new[5];
      foreach (i_data[i]) i_data[i] = byte'(i + 1);
      i_crc = 42;

      pkt = {<< 8 {i_header, i_len, i_data, i_crc}};
      `checkh(pkt.size(), 17);
      `checkh(pkt[0], 8'h2a);
      `checkh(pkt[1], 8'h00);
      `checkh(pkt[2], 8'h00);
      `checkh(pkt[3], 8'h00);
      `checkh(pkt[4], 8'h05);
      `checkh(pkt[5], 8'h04);
      `checkh(pkt[6], 8'h03);
      `checkh(pkt[7], 8'h02);
      `checkh(pkt[8], 8'h01);
      `checkh(pkt[9], 8'h05);
      `checkh(pkt[10], 8'h00);
      `checkh(pkt[11], 8'h00);
      `checkh(pkt[12], 8'h00);
      `checkh(pkt[13], 8'h0c);
      `checkh(pkt[14], 8'h00);
      `checkh(pkt[15], 8'h00);
      `checkh(pkt[16], 8'h00);

      {<< 8 {o_header, o_len, o_data with [0 +: o_len], o_crc}} = pkt;
      `checkh(o_header, 12);
      `checkh(o_len, 5);
      `checkh(o_data.size(), 5);
      foreach (o_data[i]) `checkh(o_data[i], byte'(i + 1));
      `checkh(o_crc, 42);
    end

    // Each form of range, as an unpack target
    begin
      automatic byte src[$] = '{8'h55, 8'h44, 8'h33, 8'h22, 8'h11, 8'h03, 8'h00, 8'h00, 8'h00};
      int len;
      byte dyn[];
      {<<8{len, dyn with [len]}} = src;
      `checkh(len, 3);
      `checkh(dyn.size(), 4);
      `checkh(dyn[0], 8'h00);
      `checkh(dyn[1], 8'h00);
      `checkh(dyn[2], 8'h00);
      `checkh(dyn[3], 8'h11);
    end
    begin
      automatic byte src[$] = '{8'h55, 8'h44, 8'h33, 8'h22, 8'h11, 8'h03, 8'h00, 8'h00, 8'h00};
      int len;
      byte dyn[];
      {<<8{len, dyn with [0 : len - 1]}} = src;
      `checkh(len, 3);
      `checkh(dyn.size(), 3);
      `checkh(dyn[0], 8'h11);
      `checkh(dyn[1], 8'h22);
      `checkh(dyn[2], 8'h33);
    end
    begin
      automatic byte src[$] = '{8'h55, 8'h44, 8'h33, 8'h22, 8'h11, 8'h03, 8'h00, 8'h00, 8'h00};
      int len;
      byte dyn[];
      {<<8{len, dyn with [0 +: len]}} = src;
      `checkh(len, 3);
      `checkh(dyn.size(), 3);
      `checkh(dyn[0], 8'h11);
      `checkh(dyn[1], 8'h22);
      `checkh(dyn[2], 8'h33);
    end
    begin
      automatic byte src[$] = '{8'h55, 8'h44, 8'h33, 8'h22, 8'h11, 8'h03, 8'h00, 8'h00, 8'h00};
      int len;
      byte dyn[];
      {<<8{len, dyn with [len - 1 -: len]}} = src;
      `checkh(len, 3);
      `checkh(dyn.size(), 3);
      `checkh(dyn[0], 8'h11);
      `checkh(dyn[1], 8'h22);
      `checkh(dyn[2], 8'h33);
    end
    begin
      automatic byte src[$] = '{8'h00, 8'h00, 8'h00, 8'h02, 8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      int len;
      byte que[$];
      {>>8{len, que with [1 : len]}} = src;
      `checkh(len, 2);
      `checkh(que.size(), 3);
      `checkh(que[0], 8'h00);
      `checkh(que[1], 8'h11);
      `checkh(que[2], 8'h22);
    end
    begin
      automatic byte src[$] = '{8'h00, 8'h00, 8'h00, 8'h02, 8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      int len;
      byte que[$];
      {>>8{len, que with [1 +: len]}} = src;
      `checkh(len, 2);
      `checkh(que.size(), 3);
      `checkh(que[0], 8'h00);
      `checkh(que[1], 8'h11);
      `checkh(que[2], 8'h22);
    end
    begin
      automatic byte src[$] = '{8'h00, 8'h00, 8'h00, 8'h02, 8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      int len;
      byte que[$];
      {>>8{len, que with [len -: 2]}} = src;
      `checkh(len, 2);
      `checkh(que.size(), 3);
      `checkh(que[0], 8'h00);
      `checkh(que[1], 8'h11);
      `checkh(que[2], 8'h22);
    end
    begin
      automatic int arr[4] = '{10, 20, 30, 40};
      automatic bit [127:0] wide = 128'h11111111_22222222_33333333_44444444;
      {>>{arr with [1]}} = wide;
      `checkh(arr[0], 32'd10);
      `checkh(arr[1], 32'h11111111);
      `checkh(arr[2], 32'd30);
      `checkh(arr[3], 32'd40);
    end
    begin
      automatic int arr[4] = '{10, 20, 30, 40};
      automatic bit [127:0] wide = 128'h11111111_22222222_33333333_44444444;
      {>>{arr with [1:2]}} = wide;
      `checkh(arr[0], 32'd10);
      `checkh(arr[1], 32'h11111111);
      `checkh(arr[2], 32'h22222222);
      `checkh(arr[3], 32'd40);
    end
    begin
      automatic int arr[4] = '{10, 20, 30, 40};
      automatic bit [127:0] wide = 128'h11111111_22222222_33333333_44444444;
      {>>{arr with [1+:2]}} = wide;
      `checkh(arr[0], 32'd10);
      `checkh(arr[1], 32'h11111111);
      `checkh(arr[2], 32'h22222222);
      `checkh(arr[3], 32'd40);
    end
    begin
      automatic int arr[4] = '{10, 20, 30, 40};
      automatic bit [127:0] wide = 128'h11111111_22222222_33333333_44444444;
      {>>{arr with [3-:2]}} = wide;
      `checkh(arr[0], 32'd10);
      `checkh(arr[1], 32'd20);
      `checkh(arr[2], 32'h11111111);
      `checkh(arr[3], 32'h22222222);
    end

    // Each form of range, in a packed stream
    begin
      byte pkt[$];
      automatic int len = 2;
      automatic int head = 32'h0a0b0c0d;
      automatic byte dyn[] = '{8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      pkt = {<<8{head, dyn with [len]}};
      `checkh(pkt.size(), 5);
      `checkh(pkt[0], 8'h33);
      `checkh(pkt[1], 8'h0d);
      `checkh(pkt[2], 8'h0c);
      `checkh(pkt[3], 8'h0b);
      `checkh(pkt[4], 8'h0a);
    end
    begin
      byte pkt[$];
      automatic int len = 2;
      automatic int head = 32'h0a0b0c0d;
      automatic byte dyn[] = '{8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      pkt = {<<8{head, dyn with [0 : len - 1]}};
      `checkh(pkt.size(), 6);
      `checkh(pkt[0], 8'h22);
      `checkh(pkt[1], 8'h11);
      `checkh(pkt[2], 8'h0d);
      `checkh(pkt[3], 8'h0c);
      `checkh(pkt[4], 8'h0b);
      `checkh(pkt[5], 8'h0a);
    end
    begin
      byte pkt[$];
      automatic int len = 2;
      automatic int head = 32'h0a0b0c0d;
      automatic byte dyn[] = '{8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      pkt = {<<8{head, dyn with [0 +: len]}};
      `checkh(pkt.size(), 6);
      `checkh(pkt[0], 8'h22);
      `checkh(pkt[1], 8'h11);
      `checkh(pkt[2], 8'h0d);
      `checkh(pkt[3], 8'h0c);
      `checkh(pkt[4], 8'h0b);
      `checkh(pkt[5], 8'h0a);
    end
    begin
      byte pkt[$];
      automatic int len = 2;
      automatic int head = 32'h0a0b0c0d;
      automatic byte dyn[] = '{8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      pkt = {<<8{head, dyn with [len - 1 -: len]}};
      `checkh(pkt.size(), 6);
      `checkh(pkt[0], 8'h22);
      `checkh(pkt[1], 8'h11);
      `checkh(pkt[2], 8'h0d);
      `checkh(pkt[3], 8'h0c);
      `checkh(pkt[4], 8'h0b);
      `checkh(pkt[5], 8'h0a);
    end
    begin
      byte pkt[$];
      automatic int head = 32'h0a0b0c0d;
      automatic byte que[$] = '{8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      pkt = {>>8{head, que with [1]}};
      `checkh(pkt.size(), 5);
      `checkh(pkt[0], 8'h0a);
      `checkh(pkt[1], 8'h0b);
      `checkh(pkt[2], 8'h0c);
      `checkh(pkt[3], 8'h0d);
      `checkh(pkt[4], 8'h22);
    end
    begin
      byte pkt[$];
      automatic int head = 32'h0a0b0c0d;
      automatic byte que[$] = '{8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      pkt = {>>8{head, que with [1 : 2]}};
      `checkh(pkt.size(), 6);
      `checkh(pkt[0], 8'h0a);
      `checkh(pkt[1], 8'h0b);
      `checkh(pkt[2], 8'h0c);
      `checkh(pkt[3], 8'h0d);
      `checkh(pkt[4], 8'h22);
      `checkh(pkt[5], 8'h33);
    end
    begin
      byte pkt[$];
      automatic int head = 32'h0a0b0c0d;
      automatic byte que[$] = '{8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      pkt = {>>8{head, que with [1 +: 2]}};
      `checkh(pkt.size(), 6);
      `checkh(pkt[0], 8'h0a);
      `checkh(pkt[1], 8'h0b);
      `checkh(pkt[2], 8'h0c);
      `checkh(pkt[3], 8'h0d);
      `checkh(pkt[4], 8'h22);
      `checkh(pkt[5], 8'h33);
    end
    begin
      byte pkt[$];
      automatic int head = 32'h0a0b0c0d;
      automatic byte que[$] = '{8'h11, 8'h22, 8'h33, 8'h44, 8'h55};
      pkt = {>>8{head, que with [3 -: 2]}};
      `checkh(pkt.size(), 6);
      `checkh(pkt[0], 8'h0a);
      `checkh(pkt[1], 8'h0b);
      `checkh(pkt[2], 8'h0c);
      `checkh(pkt[3], 8'h0d);
      `checkh(pkt[4], 8'h33);
      `checkh(pkt[5], 8'h44);
    end

    // Each form of range, in a cast
    begin
      automatic byte dyn[] = '{8'h11, 8'h22, 8'h33, 8'h44};
      automatic byte que[$] = '{8'h11, 8'h22, 8'h33, 8'h44};
      b8_t b8;
      b16_t b16;
      b8 = b8_t'({<<8{dyn with [1]}});
      `checkh(b8, 8'h22);
      b16 = b16_t'({<<8{dyn with [0 : 1]}});
      `checkh(b16, 16'h2211);
      b16 = b16_t'({>>8{que with [0 +: 2]}});
      `checkh(b16, 16'h1122);
      b16 = b16_t'({>>8{que with [2 -: 2]}});
      `checkh(b16, 16'h2233);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
