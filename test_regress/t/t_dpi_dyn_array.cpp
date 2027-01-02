// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

#include "svdpi.h"
#include VM_PREFIX_INCLUDE_DPI

int digits(const int* values) { return 100 * values[0] + 10 * values[1] + values[2]; }

void fill(int* values) {
    for (int i = 0; i < 3; ++i) values[i] = 7 + i;
}

void increment(int* values) {
    for (int i = 0; i < 3; ++i) ++values[i];
}
