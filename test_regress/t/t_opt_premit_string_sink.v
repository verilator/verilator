// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0

module t (/*AUTOARG*/
    // Inputs
    clk
);
    input clk;

    typedef enum logic [1:0] {
        ST_IDLE = 2'd0,
        ST_RUN  = 2'd1,
        ST_ERR  = 2'd2
    } state_e;

    int cyc = 0;
    int errs = 0;
    int limit = 3;
    string pfx = "P";
    string sfx = "S";
    state_e st = ST_IDLE;
    string last_msg = "";

    always @(posedge clk) begin
        cyc <= cyc + 1;
        st <= state_e'(cyc[1:0] % 3);

        // Cold branch: non-VarRef string arguments create V3Premit std::string __Vtemp_*
        // locals that should sink into this if-branch.
        if (cyc == 3) begin
            $display("cold1: %s %s", {pfx, "_", sfx}, st.name());
            errs <= errs + 1;
        end else if (cyc == 4) begin
            $display("cold2: %s", {pfx, "-", st.name()});
            errs <= errs + 1;
        end

        // Loop inside conditional: string temp inside loop must sink into the
        // enclosing if-branch, NOT inside the loop body.
        if (cyc == 5) begin
            for (int i = 0; i < limit; ++i) begin
                if (i == 1) begin
                    $display("loop: %s", st.name());
                end
            end
        end

        // Ternary string used in condition itself: must remain outside the if.
        if (({pfx, sfx} == "PS") && (cyc == 2)) begin
            $display("cond_ok");
        end

        // Shared across branches: must remain visible after if/else.
        begin
            string shared;
            if (cyc[0]) begin
                shared = {pfx, "_odd"};
            end else begin
                shared = {pfx, "_even"};
            end
            last_msg <= shared;
        end

        if (cyc == 6) begin
            if (errs != 2) $stop;
            if (last_msg != "P_odd") $stop;
            $write("*-* All Finished *-*\n");
            $finish;
        end
    end
endmodule
