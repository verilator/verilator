# DESCRIPTION: Process this file with autoconf to produce a configure script.
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2003-2027 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

# When releasing, also update header of Changes file, and CMakeLists.txt,
# and commit using "devel release" or "Version bump" message
# Then 'make distclean' 'autoconf' './configure' 'make' 'make test'
# Then 'make maintainer-dist'
#AC_INIT([Verilator],[#.### YYYY-MM-DD])
#AC_INIT([Verilator],[#.### devel])
AC_INIT([Verilator],[5.055 devel],
        [https://verilator.org],
        [verilator],[https://verilator.org])

AC_CONFIG_HEADERS(src/config_package.h)
AC_CONFIG_FILES(Makefile src/Makefile src/Makefile_obj include/verilated.mk include/verilated_config.h verilator.pc verilator-config.cmake verilator-config-version.cmake)

# Version
AC_MSG_RESULT([configuring for $PACKAGE_STRING])
PACKAGE_VERSION_NUMBER=`AS_ECHO("$PACKAGE_VERSION") | sed 's/ .*//g'`
AC_SUBST(PACKAGE_VERSION_NUMBER)
AC_DEFINE_UNQUOTED([PACKAGE_VERSION_NUMBER_STRING],["$PACKAGE_VERSION_NUMBER"],[Package version as a number])
VERILATOR_VERSION_INTEGER=`AS_ECHO("$PACKAGE_VERSION") | [sed 's/\([0-9]\)\.\([0-9][0-9][0-9]\) .*/\1\2000/g']`
AC_SUBST(VERILATOR_VERSION_INTEGER)
AC_DEFINE_UNQUOTED([PACKAGE_VERSION_STRING_CHAR],
        [static const char* const PACKAGE_STRING_UNUSED = "$PACKAGE_STRING";],
        [Package version as a number])
AC_SUBST(PACKAGE_VERSION_STRING_CHAR)

######################################################################
## Arguments/flag checking

# Ignore automake flags passed by Ubuntu builds
AC_ARG_ENABLE([dependency-tracking],
              [AS_HELP_STRING([--disable-dependency-tracking], [ignored])])
AC_ARG_ENABLE([maintainer-mode],
              [AS_HELP_STRING([--enable-maintainer-mode], [ignored])])
AC_ARG_ENABLE([silent-rules],
              [AS_HELP_STRING([--disable-silent-rules], [ignored])])

# Flag to enable linking specific libraries statically
AC_MSG_CHECKING(whether to perform partial static linking of Verilator binary)
AC_ARG_ENABLE([partial-static],
              [AS_HELP_STRING([--disable-partial-static],
                              [By default, for Verilation performance, Verilator
                               is linked against some of its dependencies
                               statically. Use this to link the Verilator binary
                               fully dynamically.])],
              [case "${enableval}" in
                yes) CFG_ENABLE_PARTIAL_STATIC=yes ;;
                no)  CFG_ENABLE_PARTIAL_STATIC=no ;;
                *)   AC_MSG_ERROR([bad value '${enableval}' for --disable-partial-static]) ;;
               esac],
               CFG_ENABLE_PARTIAL_STATIC=yes)
AC_MSG_RESULT($CFG_ENABLE_PARTIAL_STATIC)

# Flag to enable compiling with AddressSanitizer
AC_MSG_CHECKING(whether to use AddressSanitizer)
AC_ARG_ENABLE([dev-asan],
              [AS_HELP_STRING([--enable-dev-asan@<:@=writes@:>@],
                              [Enable compiling Verilator with ASAN
                               AddressSanitizer for memory error detection.
                               This disables tcmalloc and jemalloc.  Does not
                               affect Verilated models using ASAN.  With
                               'writes', disable read checks throughout the
                               compiler for --debug-template-protect. Use
                               plain --enable-dev-asan for full checking.])],
              [case "${enableval}" in
                yes) CFG_WITH_DEV_ASAN=yes ;;
                writes) CFG_WITH_DEV_ASAN=yes; CFG_WITH_DEV_ASAN_WRITES=yes ;;
                no)  CFG_WITH_DEV_ASAN=no ;;
                *)   AC_MSG_ERROR([bad value '${enableval}' for --enable-dev-asan]) ;;
               esac],
               CFG_WITH_DEV_ASAN=no)
AC_MSG_RESULT($CFG_WITH_DEV_ASAN)

# Flag to enable linking Verilator with tcmalloc if available
AC_MSG_CHECKING(whether to use tcmalloc)
AC_ARG_ENABLE([tcmalloc],
              [AS_HELP_STRING([--enable-tcmalloc],
                              [Use libtcmalloc_minimal for faster dynamic memory
                               management in Verilator binary @<:@default=check@:>@])],
              [case "${enableval}" in
                yes) CFG_WITH_TCMALLOC=yes ;;
                no)  CFG_WITH_TCMALLOC=no ;;
                *)   AC_MSG_ERROR([bad value '${enableval}' for --enable-tcmalloc]) ;;
               esac],
              [CFG_WITH_TCMALLOC=check;])
if test "$CFG_WITH_DEV_ASAN" = "yes"; then
  CFG_WITH_TCMALLOC=no
  AC_MSG_RESULT("disabled by --enable-dev-asan")
else
  AC_MSG_RESULT($CFG_WITH_TCMALLOC)
fi

# Flag to enable linking Verilator with jemalloc if available
AC_MSG_CHECKING(whether to use jemalloc)
AC_ARG_ENABLE([jemalloc],
              [AS_HELP_STRING([--enable-jemalloc],
                              [Use libjemalloc for faster dynamic memory
                               management in Verilator binary. Preferred over
                               tcmalloc when both are available
                               @<:@default=check@:>@])],
              [case "${enableval}" in
                yes) CFG_WITH_JEMALLOC=yes ;;
                no)  CFG_WITH_JEMALLOC=no ;;
                *)   AC_MSG_ERROR([bad value '${enableval}' for --enable-jemalloc]) ;;
               esac],
              [CFG_WITH_JEMALLOC=check;])
if test "$CFG_WITH_DEV_ASAN" = "yes"; then
  CFG_WITH_JEMALLOC=no
  AC_MSG_RESULT("disabled by --enable-dev-asan")
else
  AC_MSG_RESULT($CFG_WITH_JEMALLOC)
fi

# Flag to enable code coverage build with gcov
AC_MSG_CHECKING(whether to build for gcov code coverage collection)
AC_ARG_ENABLE([dev-gcov],
              [AS_HELP_STRING([--enable-dev-gcov],
                              [Build Verilator for code coverage collection with gcov.
                               For developers only.])],
              [case "${enableval}" in
                yes) CFG_WITH_DEV_GCOV=yes ;;
                no)  CFG_WITH_DEV_GCOV=no ;;
                *)   AC_MSG_ERROR([bad value '${enableval}' for --enable-dev-gcov]) ;;
               esac],
               CFG_WITH_DEV_GCOV=no)
AC_SUBST(CFG_WITH_DEV_GCOV)
AC_MSG_RESULT($CFG_WITH_DEV_GCOV)

# Flag to reduce the debug info in the debug executable to minimize its size
AC_MSG_CHECKING(whether to reduce debug info in the debug executable)
AC_ARG_ENABLE([light-debug],
              [AS_HELP_STRING([--enable-light-debug],
                              [Reduce the amount of debug information in the debug
                               Verilator executable to minimize its size. Enable
                               slight optimization. Enough for backtraces only.])],
              [case "${enableval}" in
                yes) CFG_WITH_LIGHT_DEBUG=yes ;;
                no)  CFG_WITH_LIGHT_DEBUG=no ;;
                *)   AC_MSG_ERROR([bad value '${enableval}' for --enable-light-debug]) ;;
               esac],
               CFG_WITH_LIGHT_DEBUG=no)
AC_MSG_RESULT($CFG_WITH_LIGHT_DEBUG)

# Special Substitutions - CFG_WITH_DEFENV
AC_MSG_CHECKING(whether to use hardcoded paths)
AC_ARG_ENABLE([defenv],
              [AS_HELP_STRING([--disable-defenv],
                              [disable using some hardcoded data paths extracted
                              from some default environment variables (the default
                              is to use hardcoded paths) in Verilator binary])],
              [case "${enableval}" in
                yes) CFG_WITH_DEFENV=yes ;;
                no)  CFG_WITH_DEFENV=no ;;
                *)   AC_MSG_ERROR([bad value ${enableval} for --disable-defenv]) ;;
               esac],
              CFG_WITH_DEFENV=yes)
AC_SUBST(CFG_WITH_DEFENV)
AC_MSG_RESULT($CFG_WITH_DEFENV)

# Special Substitutions - CFG_WITH_CCWARN
AC_MSG_CHECKING(whether to show and stop on compilation warnings)
AC_ARG_ENABLE([ccwarn],
              [AS_HELP_STRING([--enable-ccwarn],
                              [enable showing and stopping on compilation warnings
                               in Verilator binary and Verilated makefiles])],
              [case "${enableval}" in
                yes) CFG_WITH_CCWARN=yes ;;
                no)  CFG_WITH_CCWARN=no ;;
                *)   AC_MSG_ERROR([bad value ${enableval} for --enable-ccwarn]) ;;
               esac],
              [case "x${VERILATOR_AUTHOR_SITE}" in
                x)   CFG_WITH_CCWARN=no ;;
                *)   CFG_WITH_CCWARN=yes ;;
               esac]
              )
AC_SUBST(CFG_WITH_CCWARN)
AC_MSG_RESULT($CFG_WITH_CCWARN)

# Special Substitutions - CFG_WITH_LONGTESTS
AC_MSG_CHECKING(whether to run long tests)
AC_ARG_ENABLE([longtests],
              [AS_HELP_STRING([--enable-longtests],
                              [enable running long developer tests])],
              [case "${enableval}" in
                yes) CFG_WITH_LONGTESTS=yes ;;
                no)  CFG_WITH_LONGTESTS=no ;;
                *)   AC_MSG_ERROR([bad value ${enableval} for --enable-longtests]) ;;
               esac],
              [case "x${VERILATOR_AUTHOR_SITE}" in
                x)   CFG_WITH_LONGTESTS=no ;;
                *)   CFG_WITH_LONGTESTS=yes ;;
               esac]
              )
AC_SUBST(CFG_WITH_LONGTESTS)
AC_MSG_RESULT($CFG_WITH_LONGTESTS)

AC_CHECK_PROG(HAVE_Z3,z3,yes)
AC_CHECK_PROG(HAVE_CVC5,cvc5,yes)
AC_CHECK_PROG(HAVE_CVC4,cvc4,yes)

# Special Substitutions - CFG_WITH_SOLVER
AC_MSG_CHECKING(for SMT solver)
AC_ARG_WITH([solver],
              [AS_HELP_STRING([--with-solver='z3 --in'],
                              [set default SMT solver for constrained randomization])],
              [CFG_WITH_SOLVER="${withval}"],
              [CFG_WITH_SOLVER=no
               if test "x$HAVE_Z3" = "xyes"; then
                CFG_WITH_SOLVER="z3 --in"
               elif test "x$HAVE_CVC5" = "xyes"; then
                CFG_WITH_SOLVER="cvc5 --incremental"
               elif test "x$HAVE_CVC4" = "xyes"; then
                CFG_WITH_SOLVER="cvc4 --lang=smt2 --incremental"
               fi]
              )
AC_SUBST(CFG_WITH_SOLVER)
AC_MSG_RESULT($CFG_WITH_SOLVER)

# Special Substitutions - CFG_WITH_RAND_SAMPLER
AC_MSG_CHECKING(for default randomize() sampler)
AC_ARG_WITH([rand-sampler],
              [AS_HELP_STRING([--with-rand-sampler=default|solver],
                              [set default sampler of randomize() results
                               (defaults to 'default')])],
              [case "${withval}" in
                default|solver) CFG_WITH_RAND_SAMPLER="${withval}" ;;
                *) AC_MSG_ERROR([bad value ${withval} for --with-rand-sampler]) ;;
               esac],
              [CFG_WITH_RAND_SAMPLER=default]
              )
AC_SUBST(CFG_WITH_RAND_SAMPLER)
AC_MSG_RESULT($CFG_WITH_RAND_SAMPLER)

######################################################################
## Compiler checks

AC_MSG_RESULT([compiler CXX inbound is set to... $CXX])

# Compiler flags (ensure they are not empty to avoid configure defaults)
CFLAGS="$CFLAGS "
CPPFLAGS="$CPPFLAGS "
CXXFLAGS="$CXXFLAGS "
LDFLAGS="$LDFLAGS "

# Checks for programs.
AC_PROG_CC
AC_PROG_CXX
AC_PROG_INSTALL

AC_LANG_PUSH(C++)
CFG_CXX_VERSION=`$CXX --version | head -1`
AC_MSG_RESULT([compiler version... $CXX --version = $CFG_CXX_VERSION])
AC_SUBST(CFG_CXX_VERSION)

AC_MSG_CHECKING([that C++ compiler can compile simple program])
AC_RUN_IFELSE(
   [AC_LANG_SOURCE([int main() { return 0; }])],
    AC_MSG_RESULT(yes),
    AC_MSG_RESULT(no);AC_MSG_ERROR([a working C++ compiler is required]),
    AC_MSG_RESULT(yes))

AC_CHECK_PROG(AR,ar,ar)
if test "x$AR" = "x" ; then
   AC_MSG_ERROR([Cannot find "ar" in your PATH, please install it])
fi

AC_CHECK_PROG(PERL,perl,perl)
if test "x$PERL" = "x" ; then
   AC_MSG_ERROR([Cannot find "perl" in your PATH, please install it])
fi

AC_CHECK_PROG(PYTHON3,python3,python3)
if test "x$PYTHON3" = "x" ; then
   AC_MSG_ERROR([Cannot find "python3" in your PATH, please install it])
fi
python3_version=$($PYTHON3 --version | head -1)
AC_MSG_RESULT([$PYTHON3 --version = $python3_version])
# Windows often installs python under "Program Files", which GNU make cannot
# use unquoted in verilated.mk; use the space-free 8.3 short name instead.
PYTHON3=`echo "$PYTHON3" | sed 's/Program Files/PROGRA~1/g'`

AC_ARG_VAR([LEX], [Flex executable])
AC_CHECK_PROG(LEX,flex,flex)
if test "x$LEX" = "x" ; then
   AC_MSG_ERROR([Cannot find "flex" in your PATH, please install it])
fi
flex_version=$($LEX --version | head -1)
AC_MSG_RESULT([$LEX --version = $flex_version])

# Use the header installed with the selected generator.
flex_include=$($PYTHON3 -c '
import pathlib
import shutil
import sys
print(pathlib.Path(shutil.which(sys.argv@<:@1@:>@) or sys.argv@<:@1@:>@).resolve().parent.parent / "include")
' "$LEX")
if test -f "$flex_include/FlexLexer.h"; then
   if test -n "$MSYSTEM"; then
      # Search MSYS Flex headers after the active toolchain's system headers.
      CPPFLAGS="$CPPFLAGS -idirafter $flex_include"
   else
      CPPFLAGS="$CPPFLAGS -I$flex_include"
   fi
fi

AC_CHECK_PROG(YACC,bison,bison)
if test "x$YACC" = "x" ; then
   AC_MSG_ERROR([Cannot find "bison" in your PATH, please install it])
fi
bison_version=$($YACC --version | head -1)
AC_MSG_RESULT([$YACC --version = $bison_version])

AC_CHECK_PROG(OBJCACHE,ccache,ccache)
if test "x$OBJCACHE" != "x" ; then
  objcache_version=$($OBJCACHE --version | head -1)
  AC_MSG_RESULT([objcache is $OBJCACHE --version = $objcache_version])
fi

# Wavetools is required for waveform tests, but not for building Verilator.
AC_ARG_VAR([WAVECAT], [wavecat executable from wavetools])
AC_ARG_VAR([WAVEDIFF], [wavediff executable from wavetools])
if test "x$CFG_WITH_LONGTESTS" = "xyes" ; then
  . "$srcdir/ci/docker/buildenv/wavetools.conf"
  REQUIRED_WAVETOOLS_VERSION=${WAVETOOLS_VERSION#v}
  AC_CHECK_PROG(WAVECAT,wavecat,wavecat)
  AC_CHECK_PROG(WAVEDIFF,wavediff,wavediff)
  for wavetools_tool in WAVECAT WAVEDIFF; do
    case "$wavetools_tool" in
      WAVECAT) wavetools_command=$WAVECAT; wavetools_name=wavecat ;;
      WAVEDIFF) wavetools_command=$WAVEDIFF; wavetools_name=wavediff ;;
    esac
    AC_MSG_CHECKING([for $wavetools_name >= $REQUIRED_WAVETOOLS_VERSION])
    wavetools_version=
    if test "x$wavetools_command" != "x" ; then
      wavetools_version=$($wavetools_command --version 2>/dev/null | sed -n 's/^wave[[a-z]]* \([[0-9]][[0-9]]*\.[[0-9]][[0-9]]*\.[[0-9]][[0-9]]*\).*$/\1/p')
    fi
    AS_VERSION_COMPARE([$wavetools_version], [$REQUIRED_WAVETOOLS_VERSION], [
      AC_MSG_RESULT([no])
      AC_MSG_ERROR([$wavetools_name >= $REQUIRED_WAVETOOLS_VERSION is required for waveform tests and golden updates; install wavetools from https://github.com/hudson-trading/wavetools or set $wavetools_tool])
    ], [AC_MSG_RESULT([$wavetools_version])], [AC_MSG_RESULT([$wavetools_version])])
  done
fi

# Checks for libraries.

# Checks for typedefs, structures
AC_CHECK_TYPE(size_t,unsigned int)
AC_TYPE_SIZE_T

# Checks for compiler characteristics.
AC_C_INLINE

AC_LINK_IFELSE(
     [AC_LANG_PROGRAM([#include <new>], [[int* a=new int; delete a; ]])],
     [], [AC_MSG_ERROR([$CXX does not seem to successfully compile a simple C++ program])])

AC_DEFUN([_MY_CXX_CHECK_FLAG],
   [# _MY_CXX_CHECK_FLAG(flag) -- Check if compiler supports specific options
    # Set $_my_result appropriately
    ACO_SAVE_CXXFLAGS="$CXXFLAGS"
    # -Werror needed otherwise unknown -Wno-div-by-zero won't report problems
    # new/delete is needed to find -faligned-new link problem on Darwin
    CXXFLAGS="$CXXFLAGS $1 -Werror"
    AC_MSG_CHECKING([whether $CXX accepts $1])
    AC_LINK_IFELSE(
         [AC_LANG_PROGRAM([#include <new>], [[int* a=new int; delete a; ]])],
         [_my_result=yes
          if test -s conftest.err; then
            if grep -e "$1" conftest.err >/dev/null; then
              _my_result=no
            fi
          fi],
         [_my_result=no])
    # GCC is annoying, trying to be helpful, it postpones unknown -Wno-
    # options if there's no error We want to see them regardless, so try
    # forcing an error and see if we get a gcc warning
    AC_COMPILE_IFELSE(
         [AC_LANG_PROGRAM([[an_error "intentional-error-for-test.h"
                          ]],[])],
         [], # Ignore ok exit
         [if test -s conftest.err; then
            if grep -e "$1" conftest.err >/dev/null; then
              _my_result=no
            fi
          fi])
    AC_MSG_RESULT($_my_result)
    CXXFLAGS="$ACO_SAVE_CXXFLAGS"
   ])

AC_DEFUN([_MY_CXX_CHECK_IFELSE],
   [# _MY_CXX_CHECK_IFELSE(option,action-if-supported,action-if-not-supported)
    # Check if compiler supports specific option. If it does,
    # do action-if-supported, otherwise do action-if-not-supported
    _MY_CXX_CHECK_FLAG($1)
    if test "$_my_result" = "yes" ; then
      true
      $2
    else
      true
      $3
    fi
   ])

AC_DEFUN([_MY_CXX_CHECK_SET],
   [# _MY_CXX_CHECK_SET(variable,option)
    # Check if compiler supports specific option. If it does,
    # set variable to option, only if not previously set.
    if test "$$1" = ""; then
       _MY_CXX_CHECK_IFELSE($2, $1="$2")
    fi
   ])

AC_DEFUN([_MY_CXX_CHECK_OPT],
   [# _MY_CXX_CHECK_OPT(variable,option)
    # Check if compiler supports specific option. If it does,
    # append option to variable
    _MY_CXX_CHECK_IFELSE($2, $1="$$1 $2")
   ])

AC_DEFUN([_MY_CXX_CHECK_CORO_SET],
   [# _MY_CXX_CHECK_CORO_SET(variable,option)
    # Check if compiler supports coroutines with specific option. If it does,
    # set variable to option, only if not previously set.
    # Define HAVE_COROUTINES if supported.
    if test "$$1" = ""; then
      if test "$2" != ""; then
        _my_msg_opt=" with $2"
      else
        _my_msg_opt=""
      fi
      AC_MSG_CHECKING([whether coroutines are supported by $CXX$_my_msg_opt])
      ACO_SAVE_CXXFLAGS="$CXXFLAGS"
      CXXFLAGS="$CXXFLAGS $2"
      AC_LINK_IFELSE(
         [AC_LANG_PROGRAM([
            #if defined(__clang__) && !defined(__cpp_impl_coroutine)
            #define __cpp_impl_coroutine 1
            #endif
            #include <coroutine>
          ],[[std::coroutine_handle<> h;]])],
         [_my_result=yes],
         [AC_LINK_IFELSE(
             [AC_LANG_PROGRAM(
                [#include <experimental/coroutine>],
                [[std::experimental::coroutine_handle<> h;]])],
             [_my_result=yes],
             [_my_result=no])])
      AC_MSG_RESULT($_my_result)
      CXXFLAGS="$ACO_SAVE_CXXFLAGS"
      if test "$_my_result" = "yes" ; then
        $1="$2"
        AC_DEFINE([HAVE_COROUTINES],[1],[Defined if coroutines are supported by $CXX])
      fi
    fi
  ])

AC_DEFUN([_MY_LDLIBS_CHECK_FLAG],
   [# _MY_LDLIBS_CHECK_FLAG(flag) -- Check if linker supports specific options
    # Set $_my_result appropriately
    ACO_SAVE_LIBS="$LIBS"
    LIBS="$LIBS $1"
    AC_MSG_CHECKING([whether $CXX linker accepts $1])
    AC_LINK_IFELSE(
         [AC_LANG_PROGRAM([[]])],
         [_my_result=yes
          if test -s conftest.err; then
            if grep -e "$1" conftest.err >/dev/null; then
              _my_result=no
            fi
          fi],
         [_my_result=no])
    AC_MSG_RESULT($_my_result)
    LIBS="$ACO_SAVE_LIBS"
   ])

AC_DEFUN([_MY_LDLIBS_CHECK_IFELSE],
   [# _MY_LDLIBS_CHECK_IFELSE(flag,action-if-supported,action-if-not-supported)
    # Check if linker supports specific flag, if it does do action-if-supported
    # otherwise do action-if-not-supported
    _MY_LDLIBS_CHECK_FLAG($1)
    if test "$_my_result" = "yes" ; then
      true
      $2
    else
      true
      $3
    fi
   ])

AC_DEFUN([_MY_LDLIBS_CHECK_OPT],
   [# _MY_LDLIBS_CHECK_OPT(variable, flag) -- Check if linker supports specific
    # options. If it does, append flag to variable.
    _MY_LDLIBS_CHECK_IFELSE($2, $1="$$1 $2")
   ])

AC_DEFUN([_MY_LDLIBS_CHECK_SET],
   [# _MY_LDLIBS_CHECK_SET(variable, flag) -- Check if linker supports specific
    # options. If it does, set variable to flag, only if not previously set
    # (so the first supported flag wins and the rest are not tested).
    if test "$$1" = ""; then
       _MY_LDLIBS_CHECK_IFELSE($2, $1="$2")
    fi
   ])

# Add the coverage flags early as they influence later checks.
if test "$CFG_WITH_DEV_GCOV" = "yes"; then
  CFG_GCOV_CXX="$CXX"
  _MY_CXX_CHECK_OPT(CXX,--coverage)
  # Otherwise inline may not show as uncovered
  #  If we use this then e.g. verilated.h functions properly show up
  #  if unused.
  #  However, VerilatedSerialize::write then changes from covered
  #  to uncovered (in G++ 9.3.0) even with all inlining turned off.
  #  Having false negative coverage is more effort then missing negatives.
  #  Also this seems to explode the runtime (since a lot more data).
  #  _MY_CXX_CHECK_OPT(CXX,-fkeep-inline-functions)
  # Otherwise static may not show as uncovered
  _MY_CXX_CHECK_OPT(CXX,-fkeep-static-functions)
  # Similarly for inline functions. - This is too slow. See Makefile_obj instead.
  #_MY_CXX_CHECK_OPT(CXX,-fkeep-inline-functions)
  # Make sure profiling is thread-safe
  _MY_CXX_CHECK_OPT(CXX,-fprofile-update=atomic)
  # Save source files as absolute paths in gcno files
  _MY_CXX_CHECK_OPT(CXX,-fprofile-abs-path)
  # Define so compiled code can know
  _MY_CXX_CHECK_OPT(CXX,-DVL_GCOV)
  AC_DEFINE([HAVE_DEV_GCOV],[1],[Defined if compiled with code coverage collection for gcov])
  if test "x$GCOV" = "x"; then GCOV=gcov; fi
  AC_MSG_CHECKING([whether $GCOV reads coverage data from $CFG_GCOV_CXX])
  CFG_GCOV_DIR=conftest.gcov.dir
  rm -rf $CFG_GCOV_DIR
  AS_MKDIR_P([$CFG_GCOV_DIR])
  echo 'int main() { return 0; }' > $CFG_GCOV_DIR/conftest_gcov.cpp
  CFG_GCOV_RES=no
  if (cd $CFG_GCOV_DIR \
      && $CFG_GCOV_CXX --coverage -o conftest_gcov conftest_gcov.cpp \
      && ./conftest_gcov) >/dev/null 2>&1; then
    (cd $CFG_GCOV_DIR && $GCOV conftest_gcov.gcda) >/dev/null 2>&1
    if test -s $CFG_GCOV_DIR/conftest_gcov.cpp.gcov; then CFG_GCOV_RES=yes; fi
  else
    CFG_GCOV_RES=untested
  fi
  rm -rf $CFG_GCOV_DIR
  AC_MSG_RESULT($CFG_GCOV_RES)
  if test "$CFG_GCOV_RES" = "no"; then
    AC_MSG_ERROR(['$GCOV' cannot read coverage data written by '$CFG_GCOV_CXX'.
  Coverage collection would silently produce no data.
  Pass a matching tool, e.g. GCOV=gcov-<version>
  or configure without --enable-dev-gcov.])
  fi
fi
AC_SUBST(GCOV)
AC_SUBST(HAVE_DEV_GCOV)

# Compiler flags to enable profiling
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_PROFILE,-pg)
AC_SUBST(CFG_CXXFLAGS_PROFILE)

# Compiler flag to disable C++ modules, matching the enabled module flag
CFG_CXXFLAGS_NO_MODULES=
_MY_CXX_CHECK_SET(CFG_CXXFLAGS_NO_MODULES,-fno-modules)
if test "$CFG_CXXFLAGS_NO_MODULES" = ""; then
  _MY_CXX_CHECK_SET(CFG_CXXFLAGS_NO_MODULES,-fno-modules-ts)
fi
AC_SUBST(CFG_CXXFLAGS_NO_MODULES)

# Flag to select newest language standard supported
# Macros work such that first option that passes is the one we take
# Currently enable c++17/c++14 due to packaged SystemC dependency
# c++17 is the newest that Verilator is regularly tested to support
# c++14 is the oldest that Verilator supports
# gnu is required for Cygwin to compile verilated.h successfully
#_MY_CXX_CHECK_SET(CFG_CXXFLAGS_STD_NEWEST,-std=gnu++20)
#_MY_CXX_CHECK_SET(CFG_CXXFLAGS_STD_NEWEST,-std=c++20)
_MY_CXX_CHECK_SET(CFG_CXXFLAGS_STD_NEWEST,-std=gnu++17)
_MY_CXX_CHECK_SET(CFG_CXXFLAGS_STD_NEWEST,-std=c++17)
_MY_CXX_CHECK_SET(CFG_CXXFLAGS_STD_NEWEST,-std=gnu++14)
_MY_CXX_CHECK_SET(CFG_CXXFLAGS_STD_NEWEST,-std=c++14)
AC_SUBST(CFG_CXXFLAGS_STD_NEWEST)

# Flags for compiling Verilator internals including parser, and Verilated files
# These turn on extra warnings and are only used with 'configure --enable-ccwarn'
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_WEXTRA,-Wextra)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_WEXTRA,-Wfloat-conversion)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_WEXTRA,-Wlogical-op)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_WEXTRA,-Wthread-safety)
AC_SUBST(CFG_CXXFLAGS_WEXTRA)

# Flags for coroutine support for dynamic scheduling
_MY_CXX_CHECK_CORO_SET(CFG_CXXFLAGS_COROUTINES, "")
_MY_CXX_CHECK_CORO_SET(CFG_CXXFLAGS_COROUTINES,-fcoroutines-ts)
_MY_CXX_CHECK_CORO_SET(CFG_CXXFLAGS_COROUTINES,-fcoroutines)
_MY_CXX_CHECK_CORO_SET(CFG_CXXFLAGS_COROUTINES,-fcoroutines-ts -Wno-deprecated-experimental-coroutine)
_MY_CXX_CHECK_CORO_SET(CFG_CXXFLAGS_COROUTINES,-std=gnu++20)
AC_SUBST(CFG_CXXFLAGS_COROUTINES)
AC_SUBST(HAVE_COROUTINES)

# Check if the C++ compiler supports ThreadSanitizer
_MY_CXX_CHECK_IFELSE(-fsanitize=thread,
  [AC_DEFINE([HAVE_TSAN],[1],[Defined if ThreadSanitizer is supported by $CXX])])
AC_SUBST(HAVE_TSAN)

# Flags for compiling Verilator internals including parser always
if test "$CFG_WITH_DEV_ASAN" = "yes"; then
  if test "$CFG_WITH_DEV_ASAN_WRITES" = "yes"; then
    # NOTE: --enable-dev-asan=writes passes -asan-instrument-reads=0, which
    # disables ASan read checking throughout the entire verilator_bin binary.
    # It is only for --debug-template-protect, NOT a general ASan build; use
    # plain --enable-dev-asan for full read and write checking.
    # Only the copy callbacks have destination-only wrappers; keep scalar stores inline.
    asan_flags="-fsanitize=address -DVL_ASAN -DVL_ASAN_WRITES -fsanitize-recover=address \
-mllvm -asan-instrument-reads=0 -mllvm -asan-memory-access-callback-prefix=__vlasan_ \
-mllvm -asan-instrumentation-with-call-threshold=-1"
    AC_MSG_CHECKING([whether $CXX links a store with $asan_flags])
    _my_save_cxxflags="$CXXFLAGS"
    CXXFLAGS="$CXXFLAGS $CFG_CXXFLAGS_SRC $asan_flags -Werror"
    AC_LINK_IFELSE(
      [AC_LANG_PROGRAM([[void store(volatile int* p) { *p = 1; }]],
                       [[int value; store(&value); return value;]])],
      [AC_MSG_RESULT(yes)
       CFG_CXXFLAGS_SRC="$CFG_CXXFLAGS_SRC $asan_flags"
       CFG_LDFLAGS_SRC="$CFG_LDFLAGS_SRC -fsanitize=address"
       AC_DEFINE([HAVE_DEV_ASAN],[1],[Defined if built with AddressSanitizer])],
      [AC_MSG_RESULT(no)
       AC_MSG_ERROR([--enable-dev-asan=writes requires Clang to link an instrumented store without an outlined store callback])])
    CXXFLAGS="$_my_save_cxxflags"
  else
    _MY_CXX_CHECK_IFELSE(-fsanitize=address -DVL_ASAN,
      [CFG_CXXFLAGS_SRC="$CFG_CXXFLAGS_SRC -fsanitize=address -DVL_ASAN"
       CFG_LDFLAGS_SRC="$CFG_LDFLAGS_SRC -fsanitize=address"
       AC_DEFINE([HAVE_DEV_ASAN],[1],[Defined if built with AddressSanitizer])]
    )
  fi
fi
AC_SUBST(HAVE_DEV_ASAN)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-Qunused-arguments)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-Wno-shadow)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-Wno-unnecessary-virtual-specifier)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-Wno-unused-parameter)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-Xclang -fno-pch-timestamp)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-faligned-new)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-fno-exceptions)
AC_SUBST(CFG_CXXFLAGS_SRC)

# Flags for compiling Verilator parser always (in addition to above CFG_CXXFLAGS_SRC)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_PARSER,-Wno-char-subscripts)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_PARSER,-Wno-null-conversion)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_PARSER,-Wno-parentheses-equality)
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_PARSER,-Wno-unused)
AC_SUBST(CFG_CXXFLAGS_PARSER)

# Flags for compiling the debug version of Verilator (in addition to above CFG_CXXFLAGS_SRC)
if test "$CFG_WITH_LIGHT_DEBUG" = "yes"; then
  # Slight optimization and minimal compressed debug info. This is enough for
  # --gdb/--gdbbt backtraces, but omits the bulk of the debug info, which
  # significantly reduces object file sizes. For CI or release builds.
  if test "$CFG_WITH_DEV_GCOV" = "no"; then # Do not optimize for the coverage build
    _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_DBG,-Og)
  fi
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_DBG,-ggdb1)
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_DBG,-fdebug-info-for-profiling) # For fully-qualified names with clang
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_DBG,-gz)
else
  # Full debug: no optimization, full debug info, for development.
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_DBG,-O0)
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_DBG,-ggdb)
fi
AC_SUBST(CFG_CXXFLAGS_DBG)

# Flags for linking the debug version of Verilator (in addition to above CFG_LDFLAGS_SRC)
if test "$CFG_WITH_LIGHT_DEBUG" = "yes"; then
  _MY_LDLIBS_CHECK_OPT(CFG_LDFLAGS_DBG,-gz)
fi
AC_SUBST(CFG_LDFLAGS_DBG)

# Flags for compiling the optimized version of Verilator (in addition to above CFG_CXXFLAGS_SRC)
if test "$CFG_WITH_DEV_GCOV" = "no"; then # Do not optimize for the coverage build
_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_OPT,-O3)
fi
AC_SUBST(CFG_CXXFLAGS_OPT)

# Flags for Verilated makefile
# For example, -Wno-div-by-zero isn't in 4.1.2
# Random code often does / 0.  Unfortunately VL_DIV_I(0,0) will warn
# without this flag, even though there's a conditional to prevent the divide.
# We still don't add no-div-by-zero as it throws message to stdout, though doesn't die.
#_MY_CXX_CHECK_OPT(-Wno-div-by-zero)
# For some reason -faligned-new does not work under Travis w/ clang but the
# configure test doesn't catch this either
AS_IF([test "x$TRAVIS_COMPILER" != xclang], [_MY_CXX_CHECK_OPT(CFG_CXXFLAGS_NO_UNUSED,-faligned-new)])
CFG_CXX_FLAGS_CMAKE="-faligned-new"
m4_foreach([cflag],[
        [-fbracket-depth=4096],
        [-fcf-protection=none],
        [-Xclang -fno-pch-timestamp],
        [-mno-cet],
        [-Qunused-arguments],
        [-Wno-bool-operation],
        [-Wno-c++11-narrowing],
        [-Wno-constant-logical-operand],
        [-Wno-int-in-bool-context],
        [-Wno-non-pod-varargs],
        [-Wno-parentheses-equality],
        [-Wno-shadow],
        [-Wno-sign-compare],
        [-Wno-subobject-linkage],
        [-Wno-tautological-bitwise-compare],
        [-Wno-tautological-compare],
        [-Wno-uninitialized],
        [-Wno-unnecessary-virtual-specifier],
        [-Wno-unused-but-set-parameter],
        [-Wno-unused-but-set-variable],
        [-Wno-unused-parameter],
        [-Wno-unused-variable],
        [-Wno-vla-cxx-extension]],[
    _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_NO_UNUSED,cflag)
    # CMake will test what flags work itself, so pass all flags through to it
    CFG_CXX_FLAGS_CMAKE="$CFG_CXX_FLAGS_CMAKE cflag"
    ])
AC_SUBST(CFG_CXXFLAGS_NO_UNUSED)
AC_SUBST(CFG_CXX_FLAGS_CMAKE)

# Find multithread linker flags
m4_foreach([ldflag], [
        [-mt],
        [-pthread],
        [-lpthread],
        [-latomic]],[
    _MY_LDLIBS_CHECK_OPT(CFG_LDLIBS_THREADS,ldflag)
    # CMake will test what flags work itself, so pass all flags through to it
    CFG_LDFLAGS_THREADS_CMAKE="$CFG_LDFLAGS_THREADS_CMAKE ldflag"
    ])
AC_SUBST(CFG_LDLIBS_THREADS)
AC_SUBST(CFG_LDFLAGS_THREADS_CMAKE)

# Find link flags for runtime VPI library loading (+verilator+vpi+<lib>).
# The model executable must export its VPI symbols so the dlopen'd library can
# resolve them: -rdynamic (GNU ld) or -Wl,-export_dynamic (Darwin); the first the
# linker accepts wins.  -ldl provides dlopen/dlsym where it is a separate library.
_MY_LDLIBS_CHECK_SET(CFG_LDFLAGS_DYNAMIC, -rdynamic)
# -Wl,-export_dynamic contains a comma, so probe it directly rather than through
# the _MY_LDLIBS_CHECK_* macros (which re-expand their flag argument unquoted).
if test "$CFG_LDFLAGS_DYNAMIC" = ""; then
  ACO_SAVE_LIBS="$LIBS"
  LIBS="$LIBS -Wl,-export_dynamic"
  AC_MSG_CHECKING([whether $CXX linker accepts -Wl,-export_dynamic])
  AC_LINK_IFELSE(
       [AC_LANG_PROGRAM([[]])],
       [_my_result=yes
        if test -s conftest.err; then
          if grep -e "-export_dynamic" conftest.err >/dev/null; then
            _my_result=no
          fi
        fi],
       [_my_result=no])
  AC_MSG_RESULT($_my_result)
  LIBS="$ACO_SAVE_LIBS"
  if test "$_my_result" = "yes"; then CFG_LDFLAGS_DYNAMIC="-Wl,-export_dynamic"; fi
fi
AC_SUBST(CFG_LDFLAGS_DYNAMIC)
_MY_LDLIBS_CHECK_OPT(CFG_LDLIBS_DYNAMIC, -ldl)
AC_SUBST(CFG_LDLIBS_DYNAMIC)

# If 'mold' is installed, use it to link for faster buildtimes
_MY_LDLIBS_CHECK_OPT(CFG_LDFLAGS_SRC, -fuse-ld=mold)
_MY_LDLIBS_CHECK_OPT(CFG_LDFLAGS_VERILATED, -fuse-ld=mold)

# When linking partially statically
if test "$CFG_ENABLE_PARTIAL_STATIC" = "yes"; then
  _MY_LDLIBS_CHECK_OPT(CFG_LDFLAGS_SRC, -static-libgcc)
  _MY_LDLIBS_CHECK_OPT(CFG_LDFLAGS_SRC, -static-libstdc++)
  _MY_LDLIBS_CHECK_OPT(CFG_LDFLAGS_SRC, -Xlinker -gc-sections)
fi
AC_SUBST(CFG_LDFLAGS_SRC)
AC_SUBST(CFG_LDFLAGS_VERILATED)

# The pthread library is required by tcmalloc, so add it if it exists. If it
# does not, the tcmalloc check below will fail anyway, and linking against
# pthreads is harmless otherwise.
CFG_LIBS="$LIBS $CFG_LIBS"
_MY_LDLIBS_CHECK_OPT(CFG_LIBS, -lpthread)
_MY_LDLIBS_CHECK_OPT(CFG_LIBS, -latomic)

# Check libraries for MingW
_MY_LDLIBS_CHECK_OPT(CFG_LIBS, -lbcrypt)
_MY_LDLIBS_CHECK_OPT(CFG_LIBS, -lpsapi)

# Figure out which malloc library to use:
# - Prefer jemalloc over tcmalloc (it's faster)
# - If partial static link enabled, prefer static libraries,
#   but fall back on dynamic if static is not available

# Test for jemalloc
CFG_HAVE_JEMALLOC=no
if test "$CFG_WITH_JEMALLOC" != "no"; then
  if test "$CFG_ENABLE_PARTIAL_STATIC" = "yes"; then
    _MY_LDLIBS_CHECK_SET(CFG_LIBS_MALLOC, -Xlinker --whole-archive -l:libjemalloc.a -Xlinker --no-whole-archive)
  fi
  _MY_LDLIBS_CHECK_SET(CFG_LIBS_MALLOC, -ljemalloc)
  if test "$CFG_LIBS_MALLOC" != ""; then
    CFG_HAVE_JEMALLOC=yes
    AC_DEFINE([HAVE_JEMALLOC],[1],[Defined if have jemalloc])
  elif test "$CFG_WITH_JEMALLOC" = "yes"; then
    AC_MSG_ERROR([--enable-jemalloc was given but jemalloc is not available])
  fi
fi
AC_SUBST(HAVE_JEMALLOC)

# Test for tcmalloc
CFG_HAVE_TCMALLOC=no
if test "$CFG_HAVE_JEMALLOC" = "yes"; then
  AC_MSG_NOTICE([jemalloc found, skipping check for tcmalloc])
elif test "$CFG_WITH_TCMALLOC" != "no"; then
  if test "$CFG_ENABLE_PARTIAL_STATIC" = "yes"; then
    _MY_LDLIBS_CHECK_SET(CFG_LIBS_MALLOC, -Xlinker --whole-archive -l:libtcmalloc_minimal.a -Xlinker --no-whole-archive)
  fi
  _MY_LDLIBS_CHECK_SET(CFG_LIBS_MALLOC, -ltcmalloc_minimal)
  if test "$CFG_LIBS_MALLOC" != ""; then
    CFG_HAVE_TCMALLOC=yes
    AC_DEFINE([HAVE_TCMALLOC],[1],[Defined if have tcmalloc])
  elif test "$CFG_WITH_TCMALLOC" = "yes"; then
    AC_MSG_ERROR([--enable-tcmalloc was given but tcmalloc is not available])
  fi
fi
AC_SUBST(HAVE_TCMALLOC)

if test "$CFG_HAVE_JEMALLOC" = "yes" || test "$CFG_HAVE_TCMALLOC" = "yes"; then
  # If using custom malloc, add some extra options to make the compiler not assume
  # it is using its own versions of the standard library functions
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-fno-builtin-malloc)
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-fno-builtin-calloc)
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-fno-builtin-realloc)
  _MY_CXX_CHECK_OPT(CFG_CXXFLAGS_SRC,-fno-builtin-free)
fi

# Finished with libraries
CFG_LIBS="$CFG_LIBS_MALLOC $CFG_LIBS"
AC_SUBST(CFG_LIBS)

# Need C++14 at least
#Alternative: AX_CXX_COMPILE_STDCXX([14])
AC_DEFUN([_MY_CXX_CHECK_CXX_VER],
   [# _MY_CXX_CHECK_CXX_VER(flag) -- Check if compiler runs C++14
    # Set $_my_result
    AC_RUN_IFELSE(
     [AC_LANG_PROGRAM([#include <thread>
#if (__cplusplus < 201402L)
# error "Too old"
#endif
    ], [[
     ]])],
     [_my_result=yes],
     [_my_result=no],
     [_my_result=no])
   ])

# Add $CFG_CXXFLAGS_STD only if can't compile correctly otherwise,
# as adding std= when not needed can cause errors with the C++ std library.
CFG_CXXFLAGS_STD=$CFG_CXXFLAGS_STD_NEWEST
AC_MSG_CHECKING(whether $CXX supports C++14)
_MY_CXX_CHECK_CXX_VER()
AC_MSG_RESULT($_my_result)
if test "$_my_result" = "no" ; then
   CXXFLAGS="$CXXFLAGS $CFG_CXXFLAGS_STD"
   CFG_CXX_FLAGS_CMAKE="$CFG_CXX_FLAGS_CMAKE $CFG_CXXFLAGS_STD"
   AC_MSG_CHECKING(whether $CXX supports C++14 with $CFG_CXXFLAGS_STD)
   _MY_CXX_CHECK_CXX_VER()
   AC_MSG_RESULT($_my_result)
else
   # CFG_CXXFLAGS_STD is also propagated to include/verilated.mk.in
   # make sure we use the same std flag while compiling verilator and verilated design
   CFG_CXXFLAGS_STD=""
fi
if test "$_my_result" = "no" ; then
   AC_MSG_NOTICE([[]])
   AC_MSG_ERROR([[the $CXX compiler appears to not support C++14.

Verilator requires a C++14 or newer compiler.]])

fi
AC_SUBST(CFG_CXXFLAGS_STD)

# Work around GCC PR 125359 when a C++20 string move fails to link at -Os.
AC_MSG_CHECKING([whether $CXX needs a workaround for GCC PR 125359])
vl_save_CXXFLAGS="$CXXFLAGS"
CXXFLAGS="$CXXFLAGS -std=gnu++20 -Os"
vl_need_no_declone=no
m4_pushdef([vl_string_move], [AC_LANG_PROGRAM([[#include <string>
#include <utility>]], [[
  std::string source("test");
  std::string destination(std::move(source));
  return destination.empty();
]])])
AC_LINK_IFELSE([vl_string_move], [], [
  CXXFLAGS="$CXXFLAGS -fno-declone-ctor-dtor"
  AC_LINK_IFELSE([vl_string_move], [
    CFG_CXXFLAGS_NO_UNUSED="$CFG_CXXFLAGS_NO_UNUSED -fno-declone-ctor-dtor"
    vl_need_no_declone=yes
  ])
])
m4_popdef([vl_string_move])
CXXFLAGS="$vl_save_CXXFLAGS"
AC_MSG_RESULT([$vl_need_no_declone])

# Compiler precompiled header options (assumes either gcc or clang++)
AC_MSG_CHECKING([for $CXX precompile header include option])
if $CXX --help | grep include-pch >/dev/null 2>/dev/null ; then
   # clang
   CFG_CXXFLAGS_PCH_I=-include-pch
   CFG_GCH_IF_CLANG=.gch
else
   # GCC
   CFG_CXXFLAGS_PCH_I=-include
   CFG_GCH_IF_CLANG=
fi
AC_MSG_RESULT($CFG_CXXFLAGS_PCH_I)
AC_SUBST(CFG_CXXFLAGS_PCH_I)
AC_SUBST(CFG_GCH_IF_CLANG)

# Checks for library functions.
AC_CHECK_MEMBER([struct stat.st_mtim.tv_nsec],
    [AC_DEFINE([HAVE_STAT_NSEC],[1],[Defined if struct stat has st_mtim.tv_nsec])],
    [], [#include <sys/stat.h>])

# HAVE_SYSTEMC
# - If found the default search path has it, so support is always enabled.
# - If not found or not system-wide, user can set SYSTEMC_INCLUDE.
# AC_CHECK_HEADERS seems to not locate on Travis-CI but include does work.
AC_MSG_CHECKING([whether SystemC is found (in system path)])
ACO_SAVE_LIBS="$LIBS"
LIBS="$LIBS -lsystemc"
AC_LINK_IFELSE(
    [AC_LANG_PROGRAM([[#include <systemc.h>
                     extern "C" int sc_main(int argc, char* argv[]) { return 0; }
                     ]],[[sc_version()]])],
    [_my_result=yes
     AC_DEFINE([HAVE_SYSTEMC],[1],[Defined if have SystemC library])],
    [_my_result=no])
AC_MSG_RESULT($_my_result)
LIBS="$ACO_SAVE_LIBS"
AC_SUBST(HAVE_SYSTEMC)

# Checks for system services

######################################################################
## Output

# Other install directories
pkgdatadir=${datadir}/verilator
AC_SUBST(pkgdatadir)
pkgconfigdir=${datadir}/pkgconfig
AC_SUBST(pkgconfigdir)

AC_OUTPUT

AC_MSG_RESULT([])
AC_MSG_RESULT([Now type 'make' (or sometimes 'gmake') to build Verilator.])
AC_MSG_RESULT([])
