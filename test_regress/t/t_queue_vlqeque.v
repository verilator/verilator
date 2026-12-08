// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);

`define CHECK_QUEUE(q, sort, rsort) \
  begin \
    element_t found[$]; \
    int indices[$]; \
    bit changed; \
    `checkd(q.size(), Count); \
    q.shuffle(); \
    changed = 0; \
    `checkd(q.size(), Count); \
    foreach (q[i]) changed |= q[i] != expected[i]; \
    `checkd(changed, 1'b1); \
    q.sort; \
    foreach (q[i]) `checkd(q[i] == expected[i], 1'b1); \
    q.rsort; \
    foreach (q[i]) `checkd(q[i] == expected[Count - 1 - i], 1'b1); \
    q.reverse(); \
    foreach (q[i]) `checkd(q[i] == expected[i], 1'b1); \
    found = q.find_first with (item == expected[1] || item == expected[Count / 3]); \
    `checkd(found.size(), 1); \
    `checkd(found[0] == expected[1], 1'b1); \
    found = q.find_last with (item == expected[1] || item == expected[Count / 3]); \
    `checkd(found.size(), 1); \
    `checkd(found[0] == expected[Count / 3], 1'b1); \
    indices = q.find_first_index with (item == expected[1] || item == expected[Count / 3]); \
    `checkd(indices.size(), 1); \
    `checkd(indices[0], 1); \
    indices = q.find_last_index with (item == expected[1] || item == expected[Count / 3]); \
    `checkd(indices.size(), 1); \
    `checkd(indices[0], Count / 3); \
    found = q.find_first with (item == expected[1] && item == expected[2]); \
    `checkd(found.size(), 0); \
    found = q.find_last with (item == expected[1] && item == expected[2]); \
    `checkd(found.size(), 0); \
    indices = q.find_first_index with (item == expected[1] && item == expected[2]); \
    `checkd(indices.size(), 0); \
    indices = q.find_last_index with (item == expected[1] && item == expected[2]); \
    `checkd(indices.size(), 0); \
  end

`define CHECK_PACKED(width) \
  begin \
    typedef bit [width-1:0] element_t; \
    element_t expected[Count]; \
    element_t unbounded_q[$]; \
    element_t bounded_q[$:Count-1]; \
    \
    foreach (expected[i]) expected[i] = element_t'(i); \
    for (int i = 0; i < Count; ++i) begin \
      unbounded_q.push_back(expected[i]); \
      bounded_q.push_back(expected[i]); \
    end \
    bounded_q.push_back('1); // push on full queue \
    `CHECK_QUEUE(unbounded_q, sort(), rsort()) \
    `CHECK_QUEUE(bounded_q, sort(), rsort()) \
  end
// verilog_format: on

module t;
  localparam int Count = 257;

  class Entry;
    int key;
    function new(int key);
      this.key = key;
    endfunction
  endclass

  initial begin
    // bit queues
    `CHECK_PACKED(16)
    `CHECK_PACKED(32)
    `CHECK_PACKED(33)
    `CHECK_PACKED(65)
    `CHECK_PACKED(95)

    // string queue
    begin
      typedef string element_t;
      element_t expected[Count];
      element_t unbounded_q[$];
      element_t bounded_q[$:Count-1];

      foreach (expected[i]) expected[i] = $sformatf("queue element %d", i);
      for (int i = 0; i < Count; ++i) begin
        unbounded_q.push_back(expected[i]);
        bounded_q.push_back(expected[i]);
      end
      `CHECK_QUEUE(unbounded_q, sort(), rsort())
      `CHECK_QUEUE(bounded_q, sort(), rsort())
    end

    // class queue
    begin
      typedef Entry element_t;
      element_t expected[Count];
      element_t unbounded_q[$];
      element_t bounded_q[$:Count-1];

      foreach (expected[i]) expected[i] = new(i);
      for (int i = 0; i < Count; ++i) begin
        unbounded_q.push_back(expected[i]);
        bounded_q.push_back(expected[i]);
      end
      `CHECK_QUEUE(unbounded_q, sort() with (item.key), rsort() with (item.key))
      `CHECK_QUEUE(bounded_q, sort() with (item.key), rsort() with (item.key))
    end

    // queue of queues
    begin
      typedef int bounded_t[$:2];
      bounded_t outer[$];
      bounded_t a, b;

      a.push_back(11);
      b.push_back(22);
      outer.push_back(a);
      outer.push_back(b);
      outer.reverse();
      `checkd(outer.size(), 2);
      `checkd(outer[0].size(), 1);
      `checkd(outer[1].size(), 1);
      `checkd(outer[0][0], 22);
      `checkd(outer[1][0], 11);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
