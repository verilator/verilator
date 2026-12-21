// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0

module sub_hoist (
    input logic clk,
    input logic en1,
    input logic en2,
    input logic en3,
    input logic [7:0] a,
    input logic [7:0] b,
    output logic [7:0] out1,
    output logic [7:0] out2,
    output logic [7:0] out3
);
    // Three immediate assertions separated by non-assert state updates so
    // V3Assert cannot combine them adjacently; V3FuncOpt should hoist the
    // invariant assertCtlGet calls to function-local variables.
    always_ff @(posedge clk) begin
        if (en1) begin
            out1 <= a;
            assert (a != 8'hff) else $stop;
        end
        if (en2) begin
            out2 <= b;
            assert (b != 8'hff) else $stop;
        end
        if (en3) begin
            out3 <= a + b;
            assert ((a + b) != 8'hff) else $stop;
        end
    end
endmodule

module sub_no_hoist_ctl (
    input logic clk,
    input logic toggle,
    output int fail_cnt
);
    initial fail_cnt = 0;

    // Must NOT hoist across $assertoff / $asserton in the same block.
    always @(posedge clk) begin
        if (toggle) begin
            int tmp;
            tmp = fail_cnt;
            assert (1'b0) else begin
                $display("ctl_assert1");
                tmp = tmp + 1;
            end
            $assertoff;
            assert (1'b0) else begin
                $display("ctl_assert2");
                tmp = tmp + 100;
            end
            $asserton;
            fail_cnt <= tmp;
        end
    end
endmodule

module sub_no_hoist_call (
    input logic clk,
    input logic toggle,
    output int fail_cnt
);
    initial fail_cnt = 0;

    task automatic disable_asserts();
        /*verilator no_inline_task*/
        $assertoff;
    endtask

    task automatic enable_asserts();
        /*verilator no_inline_task*/
        $asserton;
    endtask

    // Must NOT hoist across a non-inlined task call that mutates assert control.
    always @(posedge clk) begin
        if (toggle) begin
            int tmp;
            tmp = fail_cnt;
            assert (1'b0) else tmp = tmp + 1;
            disable_asserts();
            assert (1'b0) else tmp = tmp + 100;
            enable_asserts();
            fail_cnt <= tmp;
        end
    end
endmodule

module t (/*AUTOARG*/
    // Inputs
    clk
);
    input clk;

    int cyc = 0;
    logic en1, en2, en3;
    logic [7:0] a, b, out1, out2, out3;
    logic toggle_ctl = 1'b0;
    logic toggle_call = 1'b0;
    int fail_ctl;
    int fail_call;

    assign en1 = (cyc >= 1);
    assign en2 = (cyc >= 2);
    assign en3 = (cyc >= 3);
    assign a = cyc[7:0];
    assign b = cyc[7:0] + 8'd1;

    sub_hoist u_hoist (
        .clk(clk), .en1(en1), .en2(en2), .en3(en3), .a(a), .b(b),
        .out1(out1), .out2(out2), .out3(out3)
    );
    sub_no_hoist_ctl u_no_hoist_ctl (
        .clk(clk), .toggle(toggle_ctl), .fail_cnt(fail_ctl)
    );
    sub_no_hoist_call u_no_hoist_call (
        .clk(clk), .toggle(toggle_call), .fail_cnt(fail_call)
    );

    always_ff @(posedge clk) begin
        cyc <= cyc + 1;
        toggle_ctl <= (cyc == 2);
        toggle_call <= (cyc == 4);
        if (cyc == 7) begin
            if (out1 != 8'd6 || out2 != 8'd7 || out3 != 8'd13) $stop;
            if (fail_ctl != 1) $stop;
            if (fail_call != 1) $stop;
            $write("*-* All Finished *-*\n");
            $finish;
        end
    end
endmodule
