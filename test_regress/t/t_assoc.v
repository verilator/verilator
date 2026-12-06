// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2019 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkp(gotv,expv_s) do begin string gotv_s; gotv_s = $sformatf("%p", gotv); if ((gotv_s) != (expv_s)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv_s), (expv_s)); `stop; end end while(0);
// verilog_format: on

module t (
    input clk
);

  class Base;
  endclass

  class Derived extends Base;
  endclass

  class QueueMembers;
    int q[int][$];
    int w[*][$];
    int d[][$];
    int qq[$][$];
    int f[2][$];
  endclass

  class QueueMembersNested;
    QueueMembers inner;
  endclass

  integer cyc = 0;

  integer i;

  function automatic int bump(ref int n);
    ++n;
    return 0;
  endfunction

  // Element writes and reads keep their effects
  initial begin
    begin
      typedef int arr_t[4];
      arr_t aa[int];
      aa[0][0] = 0;
      aa[0][1:1] = '{5};
      `checkh(aa[0][1], 5);
    end
    begin
      int ia[int];
      int n;
      int x;
      ia[0] = 5;
      n = 0;
      x = ia[bump(n)] * 0;
      `checkh(n, 1);
    end
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    begin
      // Type
      typedef bit [3:0] nibble_t;
      typedef string dict_t[nibble_t];
      dict_t a;
      string b[nibble_t];
      nibble_t k;
      string v;

      a[4'd3] = "fooed";
      a[4'd2] = "bared";
      i = a.num();
      `checkh(i, 2);
      i = a.size;
      `checkh(i, 2);  // Also checks no parens
      v = a[4'd3];
      `checks(v, "fooed");
      v = a[4'd2];
      `checks(v, "bared");
      i = a.exists(4'd0);
      `checkh(i, 0);
      if (a.exists(4'd0)) $stop;  // Check no width warning
      i = a.exists(4'd2);
      `checkh(i, 1);
      if (!a.exists(4'd2)) $stop;  // Check no width warning
      i = a.first(k);
      `checkh(i, 1);
      `checks(k, 4'd2);
      i = a.next(k);
      `checkh(i, 1);
      `checks(k, 4'd3);
      i = a.next(k);
      `checkh(i, 0);
      i = a.last(k);
      `checkh(i, 1);
      `checks(k, 4'd3);
      i = a.prev(k);
      `checkh(i, 1);
      `checks(k, 4'd2);
      i = a.prev(k);
      `checkh(i, 0);
      `checkp(a, "'{'h2:\"bared\", 'h3:\"fooed\"}");

      a.first(k);
      `checks(k, 4'd2);
      a.next(k);
      `checks(k, 4'd3);
      a.next(k);
      a.last(k);
      `checks(k, 4'd3);
      a.prev(k);
      `checks(k, 4'd2);

      a.delete(4'd2);
      i = a.size();
      `checkh(i, 1);

      b = a;  // Copy assignment
      i = b.size();
      `checkh(i, 1);
    end

    begin
      // Strings
      string a[string];
      string k;
      string v;

      a["foo"] = "fooed";
      a["bar"] = "bared";
      i = a.num();
      `checkh(i, 2);
      i = a.size();
      `checkh(i, 2);
      v = a["foo"];
      `checks(v, "fooed");
      v = a["bar"];
      `checks(v, "bared");
      i = a.exists("baz");
      `checkh(i, 0);
      i = a.exists("bar");
      `checkh(i, 1);
      i = a.first(k);
      `checkh(i, 1);
      `checks(k, "bar");
      i = a.next(k);
      `checkh(i, 1);
      `checks(k, "foo");
      i = a.next(k);
      `checkh(i, 0);
      i = a.last(k);
      `checkh(i, 1);
      `checks(k, "foo");
      i = a.prev(k);
      `checkh(i, 1);
      `checks(k, "bar");
      i = a.prev(k);
      `checkh(i, 0);
      `checkp(a["foo"], "\"fooed\"");
      `checkp(a, "'{\"bar\":\"bared\", \"foo\":\"fooed\"}");

      a.delete("bar");
      i = a.size();
      `checkh(i, 1);
      a.delete();
      i = a.size();
      `checkh(i, 0);
      i = a.first(k);
      `checkh(i, 0);
      i = a.last(k);
      `checkh(i, 0);

      // Patterns & default
      a = '{"f": "fooed", "b": "bared", default: "defaulted"};
      i = a.size();
      `checkh(i, 2);  // Default doesn't count
      v = a["f"];
      `checks(v, "fooed");
      v = a["b"];
      `checks(v, "bared");
      v = a["NEXISTS"];
      `checks(v, "defaulted");

      a = '{"x": "xed"};  // No default
      i = a.size();
      `checkh(i, 1);
      v = a["x"];
      `checks(v, "xed");

      a = '{};
      i = a.size();
      `checkh(i, 0);
    end

    begin
      // Wide-wides - need special array container classes, ick.
      logic [91:2] a[logic [65:1]];
      int b[bit [99:0]];
      a[~65'hfe] = ~90'hfee;
      `checkh(a[~65'hfe], ~90'hfee);
      b[100'b1] = 1;
      `checkh(b[100'b1], 1);
    end

    begin
      int a[string];
      int sum;
      sum = 0;
      a["one"] = 1;
      a["two"] = 2;
      foreach (a[i]) sum += a[i];
      `checkh(sum, 1 + 2);
    end

    begin  // Issue #5435
      int a;
      int ok;
      int dict[int];

      dict[3] = 'h13;
      dict[4] = 'h14;
      dict[5] = 'h15;

      a = 4;
      ok = dict.first(a);
      if (a != 3) $stop;
      if (ok != 1) $stop;
      a = 4;
      ok = dict.next(a);
      if (a != 5) $stop;
      if (ok != 1) $stop;
      a = 4;
      ok = dict.last(a);
      if (a != 5) $stop;
      if (ok != 1) $stop;
    end

    begin  // Traversal methods accept arguments equivalent to the index type
      typedef enum int {
        RED,
        GREEN
      } color_t;
      typedef color_t color_alias_t;
      typedef bit [31:0] data_t;
      int by_data[data_t];
      int by_class[Base];
      int by_string[string];
      int by_enum[color_t];
      bit [3:0][7:0] equivalent_type;
      bit [31:0] index_select[2];
      bit [31:0] index_select3[3];
      Base base_handle;
      Derived derived_handle;
      string string_key;
      color_alias_t enum_key;

      by_data[5] = 1;
      by_data[9] = 2;
      i = by_data.first(equivalent_type);
      `checkh(i, 1);
      `checkh(equivalent_type, 5);
      i = by_data.last(index_select[cyc+1]);
      `checkh(i, 1);
      `checkh(index_select[1], 9);
      i = by_data.last(index_select3[cyc+1]);  // Bounds checked, as not a power of 2
      `checkh(i, 1);
      `checkh(index_select3[1], 9);
      // Index 3 is out of bounds of index_select3[3], so last() does not write it
      i = by_data.last(index_select3[cyc+3]);
      `checkh(i, 1);
      `checkp(index_select3, "'{'h0, 'h9, 'h0}");
      // Each next() reads the default index 0, not the key that the previous one wrote
      by_data[0] = 3;
      repeat (3) begin
        i = by_data.next(index_select3[cyc+3]);
        `checkh(i, 1);
      end
      `checkp(index_select3, "'{'h0, 'h9, 'h0}");
      derived_handle = new;
      by_class[derived_handle] = 1;
      i = by_class.first(base_handle);
      `checkh(i, 1);
      if (base_handle != derived_handle) $stop;
      by_string["key"] = 1;
      i = by_string.first(string_key);
      `checkh(i, 1);
      `checks(string_key, "key");
      by_enum[GREEN] = 1;
      i = by_enum.first(enum_key);
      `checkh(i, 1);
      `checkh(enum_key, GREEN);
    end

    begin  // Non-constant values whose expression is wider than the element
      byte b;
      byte m[int];
      byte w[*];
      b = byte'($urandom_range(16, 16));
      m = '{1: b + 8'h2, default: b + 8'h1};
      `checkh(m[1], 8'h12);
      `checkh(m[5], 8'h11);
      w = '{"a": b + 8'h2, default: b + 8'h1};
      `checkh(w["a"], 8'h12);
      `checkh(w["z"], 8'h11);
    end

    begin  // The default of array elements applies to their elements
      int ua[string][2];
      int uw[*] [2];
      ua = '{"x": '{1, 2}, default: 5};
      `checkh(ua["x"][1], 2);
      `checkh(ua["y"][0], 5);
      `checkh(ua["y"][1], 5);
      uw = '{"x": '{3, 4}, default: 6};
      `checkh(uw["x"][0], 3);
      `checkh(uw["y"][1], 6);
    end

    begin  // An integral key is evaluated as if cast to the key type
      int lm[longint];
      lm = '{1 << 40: 5};
      `checkh(lm[64'h100_0000_0000], 5);
    end

    begin  // Identifier keys are converted to the key type like other keys
      localparam int P = 5;
      localparam int N = 9;
      int a2[bit [1:0]];
      int a4[longint unsigned];
      a2 = '{P: 3};
      `checkh(a2[2'd1], 3);
      a4 = '{N: 7};
      `checkh(a4[64'd9], 7);
    end

    begin  // Struct keys, typed or not
      typedef struct {
        int a;
        int b;
      } s_t;
      int sa[s_t];
      s_t s;
      sa = '{s_t'{1, 2} : 3, '{4, 5} : 6};
      `checkh(sa.size(), 2);
      s = '{1, 2};
      `checkh(sa[s], 3);
      s = '{4, 5};
      `checkh(sa[s], 6);
    end

    begin  // Unpacked array keys
      typedef int a_t[2];
      int aa[a_t];
      a_t k;
      aa = '{a_t'{1, 2} : 7, '{3, 4} : 8};
      `checkh(aa.size(), 2);
      k = '{3, 4};
      `checkh(aa[k], 8);
    end

    begin  // Keys with a queue or dynamic array in them
      typedef struct {
        int a;
        int q[$];
      } sq_t;
      typedef struct {
        int a;
        int d[];
      } sd_t;
      typedef int q_t[$];
      typedef q_t qa_t[2];
      int msq[sq_t];
      int msd[sd_t];
      int mqa[qa_t];
      sq_t ksq;
      sd_t ksd;
      qa_t kqa;
      msq = '{'{a: 1, q: '{2, 3}} : 10};
      ksq = '{1, '{2, 3}};
      `checkh(msq[ksq], 10);
      msd = '{'{a: 1, d: '{2, 3}} : 20};
      ksd = '{1, '{2, 3}};
      `checkh(msd[ksd], 20);
      mqa = '{'{'{1}, '{2, 3}} : 30};
      kqa = '{'{1}, '{2, 3}};
      `checkh(mqa[kqa], 30);
    end

    begin  // Enum identifier keys of an integral key type
      typedef enum {
        E0,
        E5 = 5
      } e_t;
      int ae[int];
      ae = '{E5: 1, E0: 2};
      `checkh(ae[5], 1);
      `checkh(ae[0], 2);
    end

    begin  // Wide keys, with non-constant values whose expression is wider than the element
      byte b;
      byte wm[bit [127:0]];
      b = byte'($urandom_range(16, 16));
      wm = '{128'h1: b + 8'h1};
      `checkh(wm[128'h1], 8'h11);
    end

    begin  // Values are truncated to the element width
      bit [3:0] c4;
      bit [3:0] m4[int];
      bit [3:0] w4[*];
      c4 = 4'($urandom_range(15, 15));
      m4 = '{0: c4 + 4'd2, default: c4 + 4'd3};
      `checkh(m4[0], 4'h1);
      `checkh(m4[9], 4'h2);
      w4 = '{"a": c4 + 4'd2, default: c4 + 4'd3};
      `checkh(w4["a"], 4'h1);
      `checkh(w4["z"], 4'h2);
    end

    begin  // Queue methods on associative-array elements of a class member
      QueueMembers m;
      m = new;
      `checkh(m.q[9].size(), 0);
      `checkh(m.q.exists(9), 0);
      m.q[4].push_back(21);
      m.q[4].push_front(12);
      `checkh(m.q.num(), 1);
      `checkh(m.q[4].pop_back(), 21);
      `checkh(m.q[4][0], 12);
      m.q[4].delete();
      `checkh(m.q.exists(4), 1);
      m.w["k"].push_back(3);
      `checkh(m.w["k"][0], 3);
      m.d = new[2];
      m.d[1].push_back(5);
      m.d[1].insert(0, 4);
      `checkh(m.d[0].size(), 0);
      `checkh(m.d[1].pop_front(), 4);
      `checkh(m.d[1][0], 5);
      m.qq.push_back('{});
      m.qq[0].push_back(7);
      m.qq[0].push_front(6);
      `checkh(m.qq[0].pop_back(), 7);
      `checkp(m.qq, "'{'{'h6}}");
      m.f[1].push_back(9);
      m.f[1].push_front(8);
      `checkh(m.f[1].pop_back(), 9);
      `checkp(m.f, "'{'{}, '{'h8}}");
    end

    begin  // Queue methods on associative-array elements of a nested class member
      QueueMembersNested n;
      n = new;
      n.inner = new;
      `checkh(n.inner.q[9].size(), 0);
      `checkh(n.inner.q.exists(9), 0);
      n.inner.q[4].push_back(21);
      n.inner.q[4].push_front(12);
      `checkh(n.inner.q.num(), 1);
      `checkh(n.inner.q[4].pop_back(), 21);
      `checkh(n.inner.q[4][0], 12);
      n.inner.q[4].delete();
      `checkh(n.inner.q.exists(4), 1);
      n.inner.w["k"].push_back(3);
      `checkh(n.inner.w["k"][0], 3);
      n.inner.d = new[2];
      n.inner.d[1].push_back(5);
      n.inner.d[1].insert(0, 4);
      `checkh(n.inner.d[0].size(), 0);
      `checkh(n.inner.d[1].pop_front(), 4);
      `checkh(n.inner.d[1][0], 5);
      n.inner.qq.push_back('{});
      n.inner.qq[0].push_back(7);
      n.inner.qq[0].push_front(6);
      `checkh(n.inner.qq[0].pop_back(), 7);
      `checkp(n.inner.qq, "'{'{'h6}}");
      n.inner.f[1].push_back(9);
      n.inner.f[1].push_front(8);
      `checkh(n.inner.f[1].pop_back(), 9);
      `checkp(n.inner.f, "'{'{}, '{'h8}}");
    end

    begin
      // An element that is an unpacked array of wide values
      bit [95:0] aw[int][2];
      bit [95:0] w[2];
      aw[3][0] = 96'h1234_5678_9abc_def0_1234_5678;
      aw[3][1] = 96'h8765_4321_0fed_cba9_8765_4321;
      w = aw[3];
      `checkh(w[0], 96'h1234_5678_9abc_def0_1234_5678);
      `checkh(w[1], 96'h8765_4321_0fed_cba9_8765_4321);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
