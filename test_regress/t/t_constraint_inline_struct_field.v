// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aditya Shevade
// SPDX-License-Identifier: CC0-1.0

// A struct field select over a rand_mode-gated member (inline randomize, rand_mode(0)).

typedef struct {
  bit [3:0] tag;
} TagStruct;

typedef struct {
  TagStruct inner;
} MidStruct;

typedef struct {
  rand bit [7:0] f;
} RandInner;

typedef struct {
  rand RandInner in;
} RandOuter;

class Flat;
  rand TagStruct s;
  rand int n;
  constraint c { s.tag == 4'h5; }
endclass

class Nested;
  rand MidStruct m;
  rand int n;
  constraint c { m.inner.tag == 4'h5; }
endclass

class NestedRandField;
  rand RandOuter r;
  rand bit [7:0] y;
  constraint c { y == r.in.f; }
endclass

module t;
  initial begin
    automatic Flat o = new;
    automatic Nested o2 = new;
    automatic NestedRandField o3 = new;

    // Inline randomize of the sibling only: s keeps its preset value.
    o.s.tag = 4'h5;
    repeat (20) begin
      if (o.randomize(n) == 0) $stop;
      if (o.s.tag != 4'h5) $stop;
    end

    // Inline randomize including the struct: solver assigns the field.
    o.s.tag = 4'h0;
    repeat (20) begin
      if (o.randomize(s, n) == 0) $stop;
      if (o.s.tag != 4'h5) $stop;
    end

    // rand_mode(0) on the struct: preset value preserved, still passes.
    o.s.tag = 4'h5;
    o.s.rand_mode(0);
    repeat (20) begin
      if (o.randomize() == 0) $stop;
      if (o.s.tag != 4'h5) $stop;
    end

    // rand_mode back on: solver assigns the field again.
    o.s.tag = 4'h0;
    o.s.rand_mode(1);
    repeat (20) begin
      if (o.randomize() == 0) $stop;
      if (o.s.tag != 4'h5) $stop;
    end

    // Nested field under inline randomize of the sibling only.
    o2.m.inner.tag = 4'h5;
    repeat (20) begin
      if (o2.randomize(n) == 0) $stop;
      if (o2.m.inner.tag != 4'h5) $stop;
    end

    // Nested field under inline randomize including the struct.
    o2.m.inner.tag = 4'h0;
    repeat (20) begin
      if (o2.randomize(m, n) == 0) $stop;
      if (o2.m.inner.tag != 4'h5) $stop;
    end

    // A nested field of rand-qualified struct members, read under both gates.
    o3.r.in.f = 8'h31;
    if (o3.randomize(y) == 0) $stop;
    if (o3.y != 8'h31 || o3.r.in.f != 8'h31) $stop;
    o3.r.rand_mode(0);
    if (o3.randomize() == 0) $stop;
    if (o3.y != 8'h31) $stop;

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
