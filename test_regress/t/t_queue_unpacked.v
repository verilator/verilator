// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  typedef string sarray_t[2];
  typedef sarray_t q_sarray_t[$];

  typedef bit [95:0] wide_t;
  typedef wide_t warray_t[2];
  typedef warray_t q_warray_t[$];

  initial begin
    begin
      q_sarray_t iq;
      sarray_t a;
      sarray_t b0;
      sarray_t b1;

      a[0] = "hello";
      a[1] = "world";
      iq.push_back(a);
      a[0] = "bye";
      a[1] = "world";
      iq.push_back(a);

      b0 = iq[0];
      b1 = iq[1];
      `checks(b0[0], "hello");
      `checks(b0[1], "world");
      `checks(b1[0], "bye");
      `checks(b1[1], "world");

      iq[2][0] = "goodbye";
      iq[2][1] = "world";
      `checks(iq[2][0], "goodbye");
      `checks(iq[2][1], "world");
    end

    begin
      q_warray_t iq;
      warray_t a;
      warray_t b0;

      a[0] = "abcdefg_ijkl";
      a[1] = "012123123128";
      iq.push_back(a);

      b0 = iq[0];
      `checks(b0[0], "abcdefg_ijkl");
      `checks(b0[1], "012123123128");
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
