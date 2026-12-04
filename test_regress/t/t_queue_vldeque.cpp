// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************

#include "verilated.h"

#include <algorithm>
#include <array>
#include <cassert>
#include <set>
#include <string>
#include <vector>

template <size_t size>
struct TestStruct final {
    std::array<uint8_t, size> data;
    TestStruct() = default;
    TestStruct(int val) {
        for (auto& c : data) c = val;
    }
    bool operator==(const TestStruct& rhs) const { return data == rhs.data; }
};

using LargeStruct = TestStruct<4097>;
using OddStruct1 = TestStruct<33>;
using OddStruct2 = TestStruct<65>;
using OddStruct3 = TestStruct<95>;

template <typename T, void (VlDeque<T>::*pushFn)(const T&), void (VlDeque<T>::*popFn)()>
void testPushPop(size_t size = 32768) {
    VlDeque<T> deque;
    for (int i = 0; i < size; i++) (deque.*pushFn)(i);
    assert(deque.size() == size);
    if (pushFn == static_cast<decltype(pushFn)>(&VlDeque<T>::push_back)) {
        for (int i = 0; i < size; i++) assert(deque[i] == T(i));
    } else {
        for (int i = 0; i < size; i++) assert(deque[i] == T(size - 1 - i));
    }
    for (int i = 0; i < size; i++) (deque.*popFn)();
    assert(deque.size() == 0);
}

template <typename T>
void testPushPop() {
    testPushPop<T, &VlDeque<T>::push_back, &VlDeque<T>::pop_back>();
    testPushPop<T, &VlDeque<T>::push_back, &VlDeque<T>::pop_front>();
    testPushPop<T, &VlDeque<T>::push_front, &VlDeque<T>::pop_front>();
    testPushPop<T, &VlDeque<T>::push_front, &VlDeque<T>::pop_back>();
}

template <typename T>
void testErase(const std::set<size_t>& offsets, size_t size = 32768) {
    VlDeque<T> deque;
    for (int i = 0; i < size; i++) deque.push_back(T(i));
    for (auto offset : offsets) deque.erase(deque.begin() + offset);
    assert(deque.size() == size - offsets.size());
    std::vector<T> expected;
    for (int i = 0; i < size; i++) expected.push_back(T(i));
    for (auto offset : offsets) expected.erase(expected.begin() + offset);
    for (int i = 0; i < deque.size(); i++) assert(deque[i] == expected[i]);
}

template <typename T>
void testErase() {
    testErase<T>({0}, 32768);
    testErase<T>({1}, 32768);
    testErase<T>({32766}, 32768);
    testErase<T>({32767}, 32768);
    testErase<T>({15, 32713}, 32768);
    testErase<T>({509, 1027, 9643, 18094, 27983}, 32768);
}

template <typename T>
void testInsert(const std::set<size_t>& offsets, size_t size = 32768) {
    VlDeque<T> deque;
    for (int i = 0; i < size; i++) deque.push_back(T(i));
    size_t insert_val = size;
    for (auto offset : offsets) deque.insert(deque.begin() + offset, T(insert_val++));
    assert(deque.size() == size + offsets.size());
    std::vector<T> expected;
    for (int i = 0; i < size; i++) expected.push_back(T(i));
    size_t insert_val2 = size;
    for (auto offset : offsets) expected.insert(expected.begin() + offset, T(insert_val2++));
    for (int i = 0; i < deque.size(); i++) assert(deque[i] == expected[i]);
}

template <typename T>
void testInsert() {
    testInsert<T>({0}, 32768);
    testInsert<T>({1}, 32768);
    testInsert<T>({32767}, 32768);
    testInsert<T>({32768}, 32768);
    testInsert<T>({15, 32713}, 32768);
    testInsert<T>({509, 1027, 9643, 18094, 27983}, 32768);
}

template <typename T>
void testResize(size_t init_size, size_t resize_size) {
    VlDeque<T> deque;
    for (int i = 0; i < init_size; i++) deque.push_back(T(i));
    deque.resize(resize_size);
    assert(deque.size() == resize_size);
    for (int i = 0; i < std::min(init_size, resize_size); i++) { assert(deque[i] == T(i)); }
    for (int i = init_size; i < resize_size; i++) { assert(deque[i] == T()); }

    VlDeque<T> deque2;
    for (int i = 0; i < init_size; i++) deque2.push_back(T(i));
    deque2.resize(resize_size, T(42));
    assert(deque2.size() == resize_size);
    for (int i = 0; i < std::min(init_size, resize_size); i++) { assert(deque2[i] == T(i)); }
    for (int i = init_size; i < resize_size; i++) { assert(deque2[i] == T(42)); }
}

template <typename T>
void testResize() {
    testResize<T>(0, 2);
    testResize<T>(2, 0);
    testResize<T>(2, 2);
    testResize<T>(4095, 4096);
    testResize<T>(4096, 4095);
    testResize<T>(509, 4097);
    testResize<T>(4097, 509);
}

template <typename T, typename Deque, typename Begin, typename End>
void testIter(Deque& deque, Deque& emptyDeque, Begin begin, End end) {
    auto it = begin(deque);
    assert(*it == T(0));
    assert(*(it + 1) == T(1));
    assert(*(it + 42) == T(42));
    assert(*(it + 1025) == T(1025));
    assert(*(++it) == T(1));
    assert(*(it++) == T(1));
    assert(*it == T(2));
    assert(*(it += 1935) == T(1937));
    assert(*it == T(1937));

    auto it2 = end(deque);
    assert(*(it2 - 1) == T(4095));
    assert(*(it2 - 42) == T(4054));
    assert(*(it2 - 1025) == T(3071));
    assert(*(--it2) == T(4095));
    assert(*(it2--) == T(4095));
    assert(*it2 == T(4094));
    assert(*(it2 -= 1935) == T(2159));
    assert(*it2 == T(2159));

    auto it3 = begin(deque);
    while (it3 < end(deque) - 1) {
        it3++;
        assert(*it3 == T(it3 - begin(deque)));
        assert(&*it3 == &deque[it3 - begin(deque)]);
        it3--;
        assert(*it3 == T(it3 - begin(deque)));
        assert(&*it3 == &deque[it3 - begin(deque)]);
        it3++;
    }

    assert(begin(deque) == begin(deque));
    assert(begin(deque) != end(deque));
    assert(begin(deque) < end(deque));
    assert(end(deque) > begin(deque));
    assert(begin(deque) >= begin(deque));
    assert(begin(deque) + 1 >= begin(deque));
    assert(begin(deque) <= begin(deque));
    assert(begin(deque) <= begin(deque) + 1);
    assert(begin(deque) + 4096 == end(deque));
    assert(end(deque) - 4096 == begin(deque));
    assert(end(deque) - begin(deque) == 4096);

    assert(begin(emptyDeque) == begin(emptyDeque));
    assert(end(emptyDeque) == end(emptyDeque));
    assert(begin(emptyDeque) == end(emptyDeque));
    assert(end(emptyDeque) - begin(emptyDeque) == 0);
}

template <typename T>
void testIter() {
    VlDeque<T> deque;
    for (int i = 0; i < 4096; i++) deque.push_back(T(i));
    VlDeque<T> emptyDeque;

    const auto begin = [](auto& queue) { return queue.begin(); };
    const auto end = [](auto& queue) { return queue.end(); };
    const auto cbegin = [](auto& queue) { return queue.cbegin(); };
    const auto cend = [](auto& queue) { return queue.cend(); };

    testIter<T>(deque, emptyDeque, begin, end);
    testIter<T>(deque, emptyDeque, cbegin, cend);

    const VlDeque<T>& constDeque = deque;
    const VlDeque<T>& constEmptyDeque = emptyDeque;
    testIter<T>(constDeque, constEmptyDeque, begin, end);
}

template <typename T>
void testAssign(size_t size = 1025) {
    std::vector<T> data;
    for (int i = 0; i < size; i++) data.push_back(i);

    VlDeque<T> deque(data.begin(), data.end());
    assert(deque.size() == size);
    for (int i = 0; i < size; i++) assert(deque[i] == data[i]);

    VlDeque<T> deque2;
    deque2.assign(data.begin(), data.end());
    assert(deque2.size() == size);
    for (int i = 0; i < size; i++) assert(deque2[i] == data[i]);

    VlDeque<T> deque3(deque);
    assert(deque3.size() == size);
    for (int i = 0; i < size; i++) assert(deque3[i] == data[i]);

    VlDeque<T> deque4(std::move(deque));
    assert(deque4.size() == size);
    for (int i = 0; i < size; i++) assert(deque4[i] == data[i]);

    VlDeque<T> deque5;
    deque5 = deque2;
    assert(deque5.size() == size);
    for (int i = 0; i < size; i++) assert(deque5[i] == data[i]);

    VlDeque<T> deque6;
    deque6 = std::move(deque2);
    assert(deque6.size() == size);
    for (int i = 0; i < size; i++) assert(deque6[i] == data[i]);

    // cast to prevent self assignment compiler warning
    deque6 = (VlDeque<T>&)deque6;
    assert(deque6.size() == size);
    for (int i = 0; i < size; i++) assert(deque6[i] == data[i]);

    deque6 = (VlDeque<T>&&)std::move(deque6);
    assert(deque6.size() == size);
    for (int i = 0; i < size; i++) assert(deque6[i] == data[i]);
}

int main() {
    testPushPop<CData>();
    testPushPop<SData>();
    testPushPop<IData>();
    testPushPop<QData>();
    testPushPop<LargeStruct>();
    testPushPop<OddStruct1>();
    testPushPop<OddStruct2>();
    testPushPop<OddStruct3>();

    testErase<CData>();
    testErase<SData>();
    testErase<IData>();
    testErase<QData>();
    testErase<LargeStruct>();
    testErase<OddStruct1>();
    testErase<OddStruct2>();
    testErase<OddStruct3>();

    testInsert<CData>();
    testInsert<SData>();
    testInsert<IData>();
    testInsert<QData>();
    testInsert<LargeStruct>();
    testInsert<OddStruct1>();
    testInsert<OddStruct2>();
    testInsert<OddStruct3>();

    testResize<CData>();
    testResize<SData>();
    testResize<IData>();
    testResize<QData>();
    testResize<LargeStruct>();
    testResize<OddStruct1>();
    testResize<OddStruct2>();
    testResize<OddStruct3>();

    testIter<CData>();
    testIter<SData>();
    testIter<IData>();
    testIter<QData>();
    testIter<LargeStruct>();
    testIter<OddStruct1>();
    testIter<OddStruct2>();
    testIter<OddStruct3>();

    testAssign<CData>();
    testAssign<SData>();
    testAssign<IData>();
    testAssign<QData>();
    testAssign<LargeStruct>();
    testAssign<OddStruct1>();
    testAssign<OddStruct2>();
    testAssign<OddStruct3>();

    printf("*-* All Finished *-*\n");
}
