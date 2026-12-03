<!-- DESCRIPTION: Verilator: test_regress/ guidelines for AI coding agents
     SPDX-FileCopyrightText: 2026-2026 Wilson Snyder
     SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0 -->

# test_regress/ -- regression tests

Covers `.v`/`.sv` sources, `.py` drivers, and `.out` golden files under
`test_regress/`. Read the repository-root [AGENTS.md](../AGENTS.md) first. This
file has two parts: **Orientation** explains how the harness runs a test;
**Before you open a PR** is the test-authoring checklist.

______________________________________________________________________

# Orientation: how the harness works

- **A test is a `.v`/`.sv` source plus a matching `.py` driver in `t/`.** The
  driver calls `test.compile()`, `test.execute()`, and/or `test.lint()`. Without a
  `.py` the source never runs and is dead code giving false coverage confidence.
- **Golden output lives in `.out` files**, compared via `expect_filename`.
  Generate them with `HARNESS_UPDATE_GOLDEN=1 python3 t/<name>.py` -- never
  hand-write them; the harness normalizes paths, version markers, and line numbers
  that hand edits get wrong.
- **Run one test from the repository root:** `test_regress/t/t_<name>.py`.
- **Run multiple tests from the repository root:** `test_regress/t/t_<name>.py` followed
  by all other test `.py` on the same command line.
- When running tests, **do not pipe** to `head` as termination will truncate
  results, redirect output to a file and read that.
- When running from a checkout, set `VERILATOR_ROOT` to the checkout root first so the
  harness compiles the generated C++ against the right headers.
- **`test.compile()` defaults are richer than they look:** the vlt driver
  auto-injects `--exe` and a generated main, and `assert property` fires its
  action blocks without `--assert` -- try the simple form before adding flags.
- **The `t_dist_*` tests enforce repository conventions** (file headers, sorted
  lists, warning documentation, ASCII-only) -- run the relevant ones before
  submitting.

______________________________________________________________________

# Before you open a PR

## Naming

- Name tests `t_{category}_{description}` in snake_case; the first word groups the
  category (`t_lint_unused_func_bad`, not `t_unused_func_lint_bad`) so related
  tests are findable and runnable together. Try to use an existing category.
- Use `_bad` when the code is illegal SystemVerilog, `_unsup` when it is legal but
  unsupported, `_off` for disabled-behavior tests -- never `_fail`.
- Keep filenames under roughly 30-35 characters.

## Files and `.py` drivers

- Every `.v` needs a matching `.py` driver that actually calls `test.compile()`
  and `test.execute()` (or `test.lint()` for static-analysis-only tests) -- a
  driver that sets up but never runs hides coverage gaps silently.
- Keep `.py` driver files minimal -- test logic belongs in the `.v`.
- Copy the license header from an existing file: `.v` tests carry the CC0 notice,
  `.py` drivers carry the standard driver header -- distribution tests check
  headers on every committed file.
- Use `--binary` instead of `--exe --main --timing` -- it implies the others.
- Error tests use `test.lint(fails=True, expect_filename=test.golden_filename)`
  and must not call `test.execute()`.
- Error tests should use `test.lint(fails=True, ...` instead of `test.compile(fails=True, ...)`.
- Make multiple `.py` driver files instead of calling `test.compile` multiple
  times in the same `.py`, unless there is lots of setup needed.
- Use `.out` golden files with `expect_filename` instead of inline `expect`
  regex strings -- goldens are diffable and maintainable.
- Avoid grep of generated C++ or solver logs; prefer to check behavior from
  the Verilog so the test is not sensitive to internal changes.
- Use `test.glob_one()`/`test.glob_some()` and `test.timeout()` instead of raw
  `glob.glob()` and manual `time.time()` measurements.
- Use `test.name` or another appropriate `test.` variable (e.g
  `test.obj_dir`, `test.pli_filename`) instead of hardcoding the test name in the .py.
- Coverage tests run `verilator_coverage` and verify individual bins and points,
  not just aggregate percentages.
- Tests of optimization (`t_opt_*`) should have stats that are grep-checked in the .py.
- Assert optimization stats with exact expected counts:
  `test.file_grep(test.stats, r'Optimizations, ...\s+(\d+)', N)`.
- Add a `_protect_ids` variant when a feature emits user identifiers or filenames.
- Use conservative thread counts (2 or fewer) in multithreaded tests.
- Do not use `-O0`; disable only the needed optimization with `-fno-<opt>`.
- Avoid `-Wno-` warning disables unless saves making multiple .v files,
  instead disable using `verilator lint_off`/`verilator lint_on` around the
  appropriate lines in the `.v`.
- Match neighboring drivers: a blank line after the license header in every new
  file, a blank line before each `test.run` and `test.passes`, and `test.name`.

## Golden .out files

- Never hand-write or hand-edit `.out` goldens -- regenerate with
  `HARNESS_UPDATE_GOLDEN=1`.
- Never use a `.tree` file as a `.out` golden, it will result in too many
  differences as the internals change.
- When a feature lands, remove its now-supported entries from `t_*_unsup.v` /
  `t_*_bad.v` in the same change and regenerate the goldens -- stale entries no
  longer error and reviewers will flag them.

## Verilog style

- 2-space indentation, no tabs.

- Declarations are flush-left with a single space between type and name; never
  column-align:

  ```systemverilog
  // WRONG: column-aligned
  bit [63:0] crc    = 64'h5aef0c8d_d70a4497;
  int        cyc    = 0;
  // RIGHT: flush-left
  bit [63:0] crc = 64'h5aef0c8d_d70a4497;
  int cyc = 0;
  ```

- Run `nodist/verilog_format` on new `.v` files; wrap macro definitions in
  `// verilog_format: off`/`on` so the formatter does not split them.

- Use `$display("%0d", ...)` not `%d` -- avoids leading-space padding.

- Wrap Verilator-specific test code (e.g. `$c`) in `` `ifdef VERILATOR ``.

- Use inline `// verilator lint_off WARNCODE` only when that warning is itself
  under test -- fix root causes otherwise.

- Use only IEEE 1800-compliant constructs other simulators also accept -- tests
  validate standard behavior, not Verilator's parser leniency.

- Omit optional end labels on `endmodule`/`endclass`/`endtask`/`endfunction`.

## Verilog test design

- Extend existing test files with related cases instead of creating new files.
  When fixing a bug in existing code, find the test that already covers that
  feature (search `t/` for the construct) and add the case there. Create a new
  test only when the case does not fit cleanly, e.g. it needs different flags, a
  different top-level structure, or is an error case that would stop an existing
  passing test; then combine related cases into it rather than adding many
  single-purpose files.
- Include the issue's own reproducer as a committed test, and verify it fails
  without the fix.
- Keep each case self-contained: declare its variables next to the stimulus and
  checks that use them (e.g. in its own `initial begin ... end` block, preceded
  by any function, task or instance it needs), not in a list at the top of the
  module far from their use. Share only what several cases genuinely use. Where
  the language forces a declaration elsewhere (ports, module-level items), keep
  it as close as it can be rather than contorting the test.
- Use the `checkh`/`checkd`/`checks` assertion macros, not manual
  `if`/`$display`/`$stop` sequences. Accept `checkd` or `checkh` as nearly
  interchangable for small numbers; use `checkh` for large hex values.
- Use the `` `stop `` macro rather than direct `$stop`.
- Drive logic with runtime-varying inputs (counters, CRC/LFSR registers) so
  constant folding cannot pre-evaluate the logic under test; check behavior across
  multiple clock cycles, not just initial values.
- For a test whose pass/fail depends on varying or random values, loop enough
  iterations that the values demonstrably differ and size the value space so a
  failure is probable per run, then confirm the test fails on an un-fixed tree
  before submitting.
- Use non-power-of-2, non-word-aligned widths (7, 15, 31, 33, 63, 65, 95) --
  exposes masking and word-boundary bugs that 32/64/128 hide.
- Test both `[high:low]` and `[low:high]` orderings plus non-zero bounds like
  `[3:1]`; use different ranges for each axis of multidimensional arrays.
- When adding type support, test all basic types (chandle, string, real) and
  typedef-wrapped variants.
- Assert non-blocking-assignment results in the cycle immediately after they take
  effect, before later overwrites, using indices that change post-NBA.
- Do not number tests e.g. `Test 1: ` just use `Test: `, to make it easier
  to resolve conflicts and later add tests in the middle.
- Comments in tests describe expected behavior, never how the implementation works.
- For array features cover fixed, dynamic (`[]`), queue (`[$]`), and associative
  (`[int]`) forms.
