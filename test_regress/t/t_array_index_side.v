// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Cls;
  int m_index;

  function automatic int get_index();
    int rtn;
    rtn = m_index;
    ++m_index;
`ifdef VERILATOR
    return $c(rtn);  // Avoid optimizations
`else
    return rtn;
`endif
  endfunction
endclass

module t;

  Cls cls;
  int array[10];

  typedef logic [64:0] wide_t[3:1];
  typedef logic [6:0] narrow_t[1:3];
  typedef logic [6:0] narrow2_t[1:2][3:1];

  class ArrCls;
    wide_t m_arr;
  endclass

  // Each unpacked array value is popped from its queue exactly once
  task automatic test_assign();
    wide_t q[$];
    wide_t w;
    mailbox #(wide_t) mbx = new;
    int got;
    wide_t mem[2];
    int idxq[$];
    ArrCls cq[$];
    ArrCls c0 = new;
    ArrCls c1 = new;
    q.push_back('{65'h1_0000_0000_0000_0003, 65'h5, 65'h7});
    q.push_back('{65'h11, 65'h13, 65'h1_0000_0000_0000_0017});
    w = q.pop_front();
    `checkh(w[3], 65'h1_0000_0000_0000_0003);
    `checkh(w[1], 65'h7);
    `checkd(q.size(), 1);
    w = q.pop_back();
    `checkh(w[2], 65'h13);
    `checkh(w[1], 65'h1_0000_0000_0000_0017);
    `checkd(q.size(), 0);
    void'(mbx.try_put('{65'h21, 65'h23, 65'h25}));
    got = mbx.try_get(w);
    `checkd(got, 1);
    `checkh(w[3], 65'h21);
    `checkh(w[1], 65'h25);
    `checkd(mbx.num(), 0);
    mem[0] = '{65'h31, 65'h33, 65'h35};
    mem[1] = '{65'h41, 65'h43, 65'h1_0000_0000_0000_0045};
    idxq.push_back(1);
    idxq.push_back(0);
    w = mem[idxq.pop_front()];
    `checkh(w[3], 65'h41);
    `checkh(w[1], 65'h1_0000_0000_0000_0045);
    `checkd(idxq.size(), 1);
    w = idxq.pop_front() != 0 ? mem[0] : mem[1];
    `checkh(w[3], 65'h41);
    `checkd(idxq.size(), 0);
    cq.push_back(c0);
    cq.push_back(c1);
    cq.pop_front().m_arr = '{65'h51, 65'h53, 65'h1_0000_0000_0000_0055};
    `checkh(c0.m_arr[3], 65'h51);
    `checkh(c0.m_arr[1], 65'h1_0000_0000_0000_0055);
    `checkd(cq.size(), 1);
  endtask

  task automatic test_compare();
    narrow_t q[$];
    narrow2_t q2[$];
    narrow_t n = '{7'h11, 7'h22, 7'h33};
    narrow2_t n2 = '{'{7'h1, 7'h2, 7'h3}, '{7'h4, 7'h5, 7'h6}};
    bit eq;
    repeat (4) q.push_back(n);
    q2.push_back(n2);
    eq = q.pop_front() == n;
    `checkd(eq, 1'b1);
    `checkd(q.size(), 3);
    eq = q.pop_front() != n;
    `checkd(eq, 1'b0);
    `checkd(q.size(), 2);
    eq = n === q.pop_back();
    `checkd(eq, 1'b1);
    `checkd(q.size(), 1);
    eq = q2.pop_front() == n2;
    `checkd(eq, 1'b1);
    `checkd(q2.size(), 0);
  endtask

  int calls;
  function automatic narrow_t next_narrow();
    ++calls;
    return '{7'(calls), 7'(calls + 1), 7'(calls + 2)};
  endfunction

  task automatic test_reduce();
    wide_t q[$];
    narrow_t m[$];
    logic [64:0] w;
    logic [6:0] r;
    q.push_back('{65'h1_0000_0000_0000_0003, 65'h5, 65'h7});
    q.push_back('{65'h1_0000_0000_0000_0003, 65'h5, 65'h7});
    m.push_back('{7'h3, 7'h5, 7'h7});
    w = q.pop_front().sum();
    `checkh(w, 65'h1_0000_0000_0000_000f);
    `checkd(q.size(), 1);
    w = q.pop_front().xor();
    `checkh(w, 65'h1_0000_0000_0000_0001);
    `checkd(q.size(), 0);
    r = m.pop_front().product();
    `checkh(r, 7'h69);
    `checkd(m.size(), 0);
    calls = 0;
    r = next_narrow().sum();
    `checkh(r, 7'h6);
    `checkd(calls, 1);
  endtask

  initial begin
    cls = new;
    // Common UVM construct 'id_cnt[get_id()]++;'
    // Properly avoid/handle SIDEEFF warnings
    cls.m_index = 5;
    array[5] = 50;
    array[6] = 60;
    array[7] = 70;
    array[8] = 80;

    array[cls.get_index()]++;
    `checkd(array[5], 51);
    array[cls.get_index()]++;
    `checkd(array[6], 61);

    ++array[cls.get_index()];
    `checkd(array[7], 71);
    ++array[cls.get_index()];
    `checkd(array[8], 81);

    test_assign();
    test_compare();
    test_reduce();

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
