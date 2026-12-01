// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2008 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (/*AUTOARG*/
  // Inputs
  clk
  );

  input clk;

  reg  toggle;
  initial toggle=0;

  integer cyc;
  initial cyc=1;

  wire [7:0] cyc_copy = cyc[7:0];

  alpha a1 (/*AUTOINST*/
            // Inputs
            .clk                        (clk),
            .toggle                     (toggle));
  alpha a2 (/*AUTOINST*/
            // Inputs
            .clk                        (clk),
            .toggle                     (toggle));
  beta  b1 (/*AUTOINST*/
            // Inputs
            .clk                        (clk),
            .toggle                     (toggle));
  beta  b2 (/*AUTOINST*/
            // Inputs
            .clk                        (clk),
            .toggle                     (toggle));
  tsk  t1 (/*AUTOINST*/
           // Inputs
           .clk                         (clk),
           .toggle                      (toggle));
  off  o1 (/*AUTOINST*/
           // Inputs
           .clk                         (clk),
           .toggle                      (toggle));
  tab tab1 (/*AUTOINST*/
            // Inputs
            .clk                        (clk));
  par par1 (/*AUTOINST*/);
  cond cond1 (/*AUTOINST*/
              // Inputs
              .clk                      (clk),
              .cyc                      (cyc));

  always @ (posedge clk) begin
    if (cyc!=0) begin
      cyc <= cyc + 1;
      toggle <= '0;
      // Single and multiline if
      if (cyc==3) $write("");
      if (cyc==3)
        begin
          $write("");
        end
      // Single and multiline else
      if (cyc==3) ; else $write("");
      if (cyc==3) ;
      else
        begin
          $write("");
        end
      // Single and multiline if else
      if (cyc==3) $write(""); else $write("");
      if (cyc==3)
        begin
          $write("");
        end
      else
        begin
          $write("");
        end
      //  multiline elseif
      if (cyc==3)
        begin
          $write("");
        end
      else if (cyc==4)
        begin
          $write("");
        end
      else if (cyc==5)
        begin
          $write("");
        end
      else
        begin
          $write("");
        end
      // Single and multiline while
      while (0);
      while (0) begin
        $write("");
      end
      do ; while (0);
      do begin
        $write("");
      end while (0);
      //===
      // Task and complicated
      if (cyc==3) begin
        toggle <= '1;
      end
      else if (cyc==5) begin
`ifdef VERILATOR
        $c("this->call_task();");
`else
        call_task();
`endif
      end
      else if (cyc==10) begin
        $write("*-* All Finished *-*\n");
        $finish;
      end
    end
  end

  task call_task;
    /* verilator lint_off UNOPTPUBLIC */ /* verilator public */
    t1.center_task(1'b1);
  endtask

endmodule

module alpha (/*AUTOARG*/
  // Inputs
  clk, toggle
  );
  input clk;
  input toggle;
  always @ (posedge clk) begin
    if (toggle) begin  // CHECK_COVER(0,"top.t.a*",18)
      $write("");
      // t.a1 and t.a2 collapse to a count of 2
    end
    if (toggle) begin  // *** t_cover_line.vlt turns this off
      $write("");  // CHECK_COVER_MISSING(0)
      // This doesn't even get added
`ifdef ATTRIBUTE
      // verilator coverage_block_off
`endif
    end
  end
endmodule

module beta (/*AUTOARG*/
  // Inputs
  clk, toggle
  );
  input clk;
  input toggle;

  /* verilator no_inline_module */

  always @ (posedge clk) begin
    $write("");  // Always covered
    if (0) begin  // CHECK_COVER(0,"top.t.b*",0)
      // Make sure that we don't optimize away zero buckets
      $write("");
    end
    if (toggle) begin  // CHECK_COVER(0,"top.t.b*",2)
      // t.b1 and t.b2 collapse to a count of 2
      $write("");
    end
    if (toggle) begin : block
      // This doesn't
`ifdef ATTRIBUTE
      // verilator coverage_block_off
`endif
      begin end  // *** t_cover_line.vlt turns this off (so need begin/end)
      if (1) begin end  // CHECK_COVER_MISSING(0)
      $write("");  // CHECK_COVER_MISSING(0)
    end
  end
endmodule

class Cls;
  bit m_toggle;
  function new(bit toggle);
    m_toggle = toggle;
    if (m_toggle) begin  // CHECK_COVER(0,"top.$unit::Cls",1)
      $write("");
    end
  endfunction
  static function void fstatic(bit toggle);
    if (1) begin  // CHECK_COVER(0,"top.$unit::Cls",1)
      $write("");
    end
  endfunction
  function void fauto();
    if (m_toggle) begin  // CHECK_COVER(0,"top.$unit::Cls",11)
      $write("");
    end
  endfunction
endclass

module tsk (/*AUTOARG*/
  // Inputs
  clk, toggle
  );
  input clk;
  input toggle;

  /* verilator no_inline_module */

  always @ (posedge clk) begin
    center_task(1'b0);
  end

  task automatic center_task;
    input external;
    begin
      if (toggle) begin  // CHECK_COVER(0,"top.t.t1",1)
        $write("");
      end
      if (external) begin  // CHECK_COVER(0,"top.t.t1",1)
        $write("[%0t] Got external pulse\n", $time);
      end
    end
    begin
      Cls c;
      c = new(1'b1);
      c.fauto();
      Cls::fstatic(1'b1);
    end
  endtask
endmodule

module off (/*AUTOARG*/
  // Inputs
  clk, toggle
  );
  input clk;
  input toggle;

  // verilator coverage_off
  always @ (posedge clk) begin
    if (toggle) begin
      $write("");  // CHECK_COVER_MISSING(0)
      // because under coverage_module_off
    end
  end
  // verilator coverage_on
  always @ (posedge clk) begin
    if (toggle) begin
      // because under coverage_module_off
      $write("");
      if (0) ;  // CHECK_COVER(0,"top.t.o1",1)
    end
  end
endmodule

module tab (input clk);
  bit [3:0] cyc4;
  int decoded;

  always @ (posedge clk) begin
    case (cyc4)
      1: decoded = 10;
      2: decoded = 20;
      3: decoded = 30;
      4: decoded = 40;
      5: decoded = 50;
      default: decoded = 0;
    endcase
  end

  always @ (posedge clk) begin
    cyc4 <= cyc4 + 1;
  end
endmodule

module par();
  localparam int CALLS_FUNC = param_func(1);

  // We don't currently count elaboration time use towards coverage.  This
  // seems safer for functions used both at elaboration time and not - but may
  // revisit this.
  function automatic int param_func(int i);
    if (i == 0) begin
      i = 99;  // Uncovered
    end
    else begin
      i = i + 1;
    end
    return i;
  endfunction

endmodule

package my_pkg;
  int x = 1 ? 1 : 0;
endpackage

class Getter1;
  function int get_1;
    return 1;
  endfunction
endclass

module cond(input logic clk, input int cyc);
  logic a, b, c, d, e, f, g, h, k, l, m;
  logic [5:0] tab;
  typedef logic [7:0] arr_t[1:0];
  arr_t data[1:0];
  Getter1 getter1 = new;
  string s;

  struct packed {
     logic unsigned [15:0] a;
     logic unsigned [15:0] b;
  } pstruct;

  function logic func_side_effect;
    $display("SIDE EFFECT");
    return 1;
  endfunction

  function arr_t get_arr;
    arr_t arr;
    return arr;
  endfunction

  assign a = (cyc == 0) ? clk : 1'bz;
  assign b = (cyc == 1) ? clk : 0;
  assign c = func_side_effect() ? clk : 0;
  always @(posedge clk) begin
    d = (cyc % 3 == 0) ? 1 : 0;
    s = (getter1.get_1() == 0) ? "abcd" : $sformatf("%d", getter1.get_1()[4:0]);
  end
  assign e = (cyc % 3 == 1) ? (clk ? 1 : 0) : 1;

  // ternary operator in condition shouldn't be included to the coverae
  assign f = (cyc != 0 ? 1 : 0) ? 1 : 0;
  // the same as in index
  assign tab[clk ? 1 : 0] = 1;
  assign m = tab[clk ? 3 : 4];

  for (genvar i = 0; i < 2; i++) begin
    assign g = clk ? 1 : 0;
  end

  always_comb begin
    if (cyc == 5) h = cyc > 5 ? 1 : 0;
    else h = 1;

    data[0] = (cyc == 2) ? '{8'h01, 8'h02} : get_arr();

    // ternary operator in conditions should be skipped
    for (int i = 0; (i < 5) ? 1 : 0; i++) begin
      k = 1'(i);
    end
    for (int i = 0; i < 7; i = (i > 4) ? i + 1 : i + 2) begin
      k = 1'(i);
    end

    if (k ? 1 : 0) k = 1;
    else k = 0;
  end

  assign pstruct.a = cyc == 1 ? 16'd2 : 16'd3;
  assign pstruct.b = 16'd0;

  // An enum register, so the case below keeps its enum type
  typedef enum logic [2:0] {
    E_A,
    E_B,
    E_C,
    E_D,
    E_E
  } e_t;
  e_t ev;
  always @(posedge clk) ev <= e_t'(cyc[2:0]);

  always @(posedge clk) begin
    if (cyc == 2) $display("%08x", pstruct);
    // An else-if chain and an if/else on one line
    if (cyc == 3) l = 1; else if (cyc == 4) l = 0; else l = 1; if (cyc == 5) l = 0; else l = 1;
    // An else-if chain with an if/else nested in an arm
    if (cyc == 3) l = 1;
    else if (cyc[0]) begin
      if (cyc == 5) l = 0;
      else l = 1;
    end
    else l = 0;
    // $stop turns coverage off in its leg, which drops the branch points of its whole chain
    if (cyc == 3) l = 1;
    else if (cyc != 100) l = 0;
    else $stop;
    if (cyc == 100) $stop;
    else if (cyc == 3) l = 1;
    else l = 0;
    // A case without a default gets a point for no item matching, unless its items match
    // every value or a pragma says one matches
    // verilator lint_off CASEINCOMPLETE
    case (cyc[2:0])
      3'd3: l = 1;
      3'd4: l = 0;
    endcase
    // verilator lint_on CASEINCOMPLETE
    case (cyc[0])
      1'b0: l = 1;
      1'b1: l = 0;
    endcase
    casez (cyc[1:0])
      2'b1?: l = 1;
      2'b0?: l = 0;
    endcase
    unique case (1'b1)
      cyc[0]: l = 1;
      !cyc[0]: l = 0;
    endcase
    case (1'b1)  /* verilator full_case */
      cyc[0]: l = 1;
      !cyc[0]: l = 0;
    endcase
    priority case (1'b1)
      cyc[0]: l = 1;
      !cyc[0]: l = 0;
    endcase
    // Items that aren't constants can't be proven to match every value
    case (cyc[0])
      cyc[1]: l = 1;
    endcase
    // unique0 allows no item to match, and items naming every value of an enum don't cover
    // its unnamed values
    unique0 case (ev)
      E_A: l = 1;
      E_B: l = 0;
      E_C: l = 1;
      E_D: l = 0;
      E_E: l = 1;
    endcase
  end

  // A $error in an assertion's action block turns coverage off only inside the assertion
  logic n;
  always @(posedge clk) begin
    assert (cyc < 100) else $error("cyc too large");
    if (cyc[0]) begin
      assert (cyc < 100) else $error("cyc too large");
      n = 1;
    end
    else n = 0;
  end

  // Likewise for $stop and $fatal, including in a case item followed by statements
  logic n2;
  always @(posedge clk) begin
    case (cyc[1:0])
      2'd0: begin
        assert (cyc < 100) else $stop;
        n2 = 0;
      end
      default: begin
        assert (cyc < 100) else $fatal(1, "cyc too large");
        n2 = 1;
      end
    endcase
  end
endmodule
