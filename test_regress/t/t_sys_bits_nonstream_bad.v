// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2027 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  initial begin
    real r;
    $display("%0d", $bits(r));
  end

  initial begin
    realtime rt;
    $display("%0d", $bits(rt));
  end

  initial $display("%0d", $bits(real));

  initial $display("%0d", $bits(1.5 + 2));

  function real fr();
    return 1.0;
  endfunction
  initial $display("%0d", $bits(fr()));

  initial begin
    chandle ch;
    $display("%0d", $bits(ch));
  end

  initial begin
    event ev;
    $display("%0d", $bits(ev));
  end

  typedef real real_t;
  initial begin
    real_t rtd;
    $display("%0d", $bits(real_t));
    $display("%0d", $bits(rtd));
  end

  typedef struct {
    bit [3:0] b;
    real r;
  } s_t;
  initial begin
    s_t s;
    $display("%0d", $bits(s));
    $display("%0d", $bits(s_t));
  end

  typedef union {
    real r;
    int i;
  } u_t;
  initial $display("%0d", $bits(u_t));

  typedef union {
    int i;
    bit [7:0] b;
  } uu_t;
  initial $display("%0d", $bits(uu_t));

  initial begin
    real ra[3];
    $display("%0d", $bits(ra));
  end

  typedef struct {
    real q[$];
    int i;
  } sq_t;
  initial $display("%0d", $bits(sq_t));

  initial begin
    real qa[2][$];
    $display("%0d", $bits(qa));
  end

  initial begin
    real aa[int];
    $display("%0d", $bits(aa));
  end
endmodule
