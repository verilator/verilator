..
   SPDX-FileCopyrightText: 2003-2026 Wilson Snyder
   SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

*****
Files
*****

.. _files in the distribution:

Files in the Git Tree
=====================

The following is a summary of the files in the Git Tree (distribution) of
Verilator:

::

   Changes                     => Version history
   README.rst                  => This document
   bin/verilator               => Compiler wrapper invoked to Verilate code
   docs/                       => Additional documentation
   examples/                   => Examples (see manual for descriptions)
   include/                    => Files that should be in your -I compiler path
   include/verilated*.cpp      => Global routines to link into your simulator
   include/verilated*.h        => Global headers
   include/verilated.mk        => Common Makefile
   src/                        => Translator source code
   test_regress                => Internal tests


.. _files read/written:

Files Read/Written
==================

All output files are placed in the output directory specified with the
:vlopt:`--Mdir` option, or "obj_dir" if not specified.

Verilator reads SystemVerilog sources, and optionally C++ sources. C++20
module interface units are given as ``.cppm`` or ``.ixx`` files on the
command line; see :vlopt:`--cxx-modules`.

Verilator creates the following files in the output directory:

For --cc/--sc, it creates:

.. list-table::

   - - *{prefix}*.json
     - JSON build definition compiling (from --make json)
   - - *{prefix}*.mk
     - Make include file for compiling (from --make gmake)
   - - *{prefix}*\ _classes.mk
     - Make include file with class names (from --make gmake)
   - - *{prefix}*.h
     - Model header
   - - *{prefix}*.cpp
     - Model C++ file
   - - *{prefix}*\ ___024root.h
     - Top-level internal header file (from SystemVerilog $root)
   - - *{prefix}*\ ___024root.cpp
     - Top-level internal C++ file (from SystemVerilog $root)
   - - *{prefix}*\ ___024root\ *{__n}*.cpp
     - Additional top-level internal C++ files
   - - *{prefix}*\ ___024root__Slow\ *{__n}*.cpp
     - Infrequent cold routines
   - - *{prefix}*\ __Classes\_\ *{index}{__n}*.cpp
     - Internal C++ files of classes
   - - *{prefix}*\ __Dpi.h
     - DPI import and export declarations (from --dpi)
   - - *{prefix}*\ __Dpi.cpp
     - Global DPI export wrappers (from --dpi)
   - - *{prefix}*\ __Dpi_Export\ *{__n}*.cpp
     - DPI export wrappers scoped to this particular model (from --dpi)
   - - *{prefix}*\ __Inlines.h
     - Inline support functions
   - - *{prefix}*\ __Rtmd\ *{table}*\ Table\ *{__n}*\ __Slow.cpp
     - Run time model descriptor tables (from --rtmd or --trace-\*)
   - - *{prefix}*\ __Syms.h
     - Global symbol table header
   - - *{prefix}*\ __Syms.cpp
     - Global symbol table C++
   - - *{prefix}{each_verilog_module}*.h
     - Lower level internal header files
   - - *{prefix}{each_verilog_module}*.cpp
     - Lower level internal C++ files
   - - *{prefix}{each_verilog_module}{__n}*.cpp
     - Additional lower C++ files

For --precompiled-create, it also creates:

.. list-table::

   - - *{prefix}*.sv
     - Header declaring the packages and classes the library provides

For --hierarchical mode, it creates:

.. list-table::

   - - V\ *{hier_block}*/
     - Directory to Verilate each hierarchical block (from --hierarchical)
   - - *{prefix}*\ __hierVer.d
     - Make dependencies of the top module (from --hierarchical)
   - - *{prefix}*\ _hier.mk
     - Make file for hierarchical blocks (from --make gmake)
   - - *{prefix}*\ __hierMkJsonArgs.f
     - Arguments for hierarchical Verilation (from --make json)
   - - *{prefix}*\ __hierMkArgs.f
     - Arguments for hierarchical Verilation (from --make gmake)
   - - *{prefix}*\ __hierParameters.v
     - Module parameters for hierarchical blocks
   - - *{prefix}*\ __hier.dir
     - Directory to store .dot, .vpp, .tree of top module (from
       --hierarchical)

In specific debug and other modes, it also creates:

.. list-table::

   - - *{prefix}*.sarif
     - SARIF diagnostics (from --diagnostics-sarif)
   - - *{prefix}*.tree.json
     - JSON tree information (from --json-only)
   - - *{prefix}*.tree.meta.json
     - JSON tree metadata (from --json-only)
   - - *{prefix}*\ __cdc.txt
     - Clock Domain Crossing checks (from --cdc)
   - - *{prefix}*\ __stats.txt
     - Statistics (from --stats)
   - - *{prefix}*\ __idmap.txt
     - Symbol demangling (from --protect-ids)
   - - *{prefix}*\ __ver.d
     - Make dependencies (from -MMD)
   - - *{prefix}*\ __verFiles.dat
     - Timestamps (from --skip-identical)
   - - *{prefix}{misc}*.dot
     - Debugging graph files (from --debug)
   - - *{prefix}{misc}*.tree
     - Debugging files (from --debug)
   - - *{prefix}*\ __inputs.vpp
     - Pre-processed verilog for all files (from --debug)
   - - *{prefix}*\ _ *{each_verilog_base_filename}*.vpp
     - Pre-processed verilog for each file (from --debug)

After running Make, the C++ compiler may produce the following:

.. list-table::

   - - verilated{misc}*.d
     - Intermediate dependencies
   - - verilated{misc}*.o
     - Intermediate objects
   - - {mod_prefix}{misc}*.d
     - Intermediate dependencies
   - - {mod_prefix}{misc}*.o
     - Intermediate objects
   - - *{prefix}*\
     - Final executable (from --exe)
   - - lib\ *{prefix}*.a
     - Final archive (default lib mode)
   - - libverilated.a
     - Runtime for verilated model (default lib mode)
   - - *{prefix}*\ __ALL.a
     - Library of all Verilated objects
   - - *{prefix}*\ __ALL.cpp
     - Include of all code for single compile
   - - *{prefix}{misc}*.d
     - Intermediate dependencies
   - - *{prefix}{misc}*.o
     - Intermediate objects

The Verilated executable may produce the following:

.. list-table::

   - - coverage.dat
     - Code coverage output, and default input filename for
       :command:`verilator_coverage`
   - - gmon.out
     - GCC/clang code profiler output, often fed into
       :command:`verilator_profcfunc`
   - - profile.vlt
     - --prof-pgo data file for :ref:`Thread PGO`
   - - profile_exec.dat
     - --prof-exec data file for :command:`verilator_gantt`

Verilator_gantt may produce the following:

.. list-table::

   - - profile_exec.vcd
     - Gantt report waveform output
