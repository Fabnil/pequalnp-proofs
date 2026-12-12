#!/usr/bin/env python3
"""Exhaustive small replay of the width-four ordered clipped selector."""

from itertools import product


RESET = (2, 2, 2, 3)
LIVE_LOW = (0, 1, 1, 3)
LIVE_HIGH = (0, 2, 2, 3)
KILL = (0, 0, 2, 3)
LATCH = (0, 3, 3, 3)
IDENTITY = (0, 1, 2, 3)


def compose(first, second):
    return tuple(second[x] for x in first)


def reflection(table):
    return tuple(3 - table[3 - x] for x in IDENTITY)


def build_clock(sizes):
    identifier_bits = len(sizes).bit_length()
    tag = 1 << identifier_bits
    maximum = 2 * tag - 1
    codes = []
    choices = []
    guard_group = {}
    boundary_group = {}
    for group, count in enumerate(sizes, 1):
        choice_slots = []
        for _ in range(count):
            choice_slots.append(len(codes))
            codes.append(tag)
            guard_group[len(codes)] = group
            codes.append(group)
        choices.append(choice_slots)

        helper_code = tag
        codes.append(helper_code)
        for index in range(identifier_bits):
            helper_code ^= 1 << index
            codes.append(helper_code)
        boundary_group[len(codes)] = group
        codes.append(tag)

    size = 1 << len(codes)
    boundary_mask = sum(1 << slot for slot in boundary_group)
    cutoff = (size - 1) ^ boundary_mask
    columns = [value ^ (codes[index - 1] if index else 0)
               for index, value in enumerate(codes)]
    profiles = [0] * size
    pieces = [0] * size
    parity = bytearray(size)
    for address in range(1, size):
        bit = address & -address
        profiles[address] = profiles[address ^ bit] ^ columns[bit.bit_length() - 1]
        pieces[address] = boundary_group.get((address & boundary_mask).bit_length() - 1, 0)
        parity[address] = parity[address >> 1] ^ (address & 1)

    assert pieces[cutoff] == 0 and pieces[cutoff + 1] == 1
    assert all(pieces[cutoff + 1:])
    return choices, guard_group, boundary_group, maximum, profiles, pieces, parity, cutoff


def scalar_mask(assignments, choices, boundary_group):
    value = sum(1 << slot for slot in boundary_group)
    for values, slots in zip(assignments, choices):
        for index, slot in enumerate(slots):
            value |= (values[index] ^ values[index + 1]) << slot
    return value


def valid_selectors(assignments):
    return all(all(left <= right for left, right in zip(values, values[1:]))
               for values in assignments)


def actual_motif_test(clock, values):
    _, guard_group, _, maximum, profiles, pieces, parity, cutoff = clock
    size = len(profiles)
    groups = max(pieces)
    seen = False
    for old in range(cutoff + 1, size - 1):
        new = old + 1
        old_piece, new_piece = pieces[old], pieces[new]
        old_colour = (1 + groups - old_piece) % 2
        new_colour = (1 + groups - new_piece) % 2
        if (profiles[old] == maximum and parity[old & values] == old_colour
                and profiles[new] == (maximum ^ new_piece)
                and parity[new & values] == (new_colour ^ 1)):
            carry = (new & -new).bit_length() - 1
            assert old_piece == new_piece == guard_group.get(carry)
            seen = True
    return seen


def run_candidate(clock, values):
    _, _, _, maximum, profiles, pieces, parity, cutoff = clock
    groups = max(pieces)
    word_product = IDENTITY
    for address, (profile, piece) in enumerate(zip(profiles, pieces)):
        bit = parity[address & values]
        colour = (1 + groups - piece) % 2
        if piece == 0:
            table = RESET
        elif profile == (maximum ^ piece) and bit == (colour ^ 1):
            table = KILL
        elif profile == maximum and bit == colour:
            table = LIVE_LOW
        else:
            table = LIVE_HIGH
        a, b, c, d = word_product
        word_product = table[a], table[b], table[c], table[d]
        if address == cutoff:
            assert word_product == RESET
    return compose(word_product, LATCH)


def check_pass(candidates, expected):
    pass_map = IDENTITY
    for table in candidates:
        pass_map = compose(pass_map, table)
    assert pass_map[0] == (3 if expected else 0)
    assert pass_map[3] == 3
    suffix = reflection(pass_map)
    assert compose(pass_map, suffix)[0] == 0
    assert suffix[3] == (0 if expected else 3)


def main():
    for letter in RESET, LIVE_LOW, LIVE_HIGH, KILL, LATCH:
        assert list(letter) == sorted(letter)
        assert len(set(letter)) <= 3
        assert compose(letter, letter) == letter

    sizes = (3, 2)
    clock = build_clock(sizes)
    choices, _, boundaries, _, profiles, _, _, cutoff = clock
    good_tables = []
    bad_tables = []
    masks = []
    for a, b, c in product(range(2), repeat=3):
        assigned = ((0, a, b, 1), (0, c, 1))
        mask = scalar_mask(assigned, choices, boundaries)
        table = run_candidate(clock, mask)
        accepted = valid_selectors(assigned)
        assert actual_motif_test(clock, mask) == (not accepted)
        assert table == ((3, 3, 3, 3) if accepted else (0, 0, 0, 3))
        masks.append(mask)
        good_tables.append(table)
        if (a, b) == (1, 0):
            bad_tables.append(table)
    # The second pass check has a negative affine parameter slice: fix a=1,b=0.
    check_pass(good_tables, True)
    check_pass(bad_tables, False)
    base = masks[0]
    assert all(mask == base ^ ((base ^ masks[4]) if i & 4 else 0)
               ^ ((base ^ masks[2]) if i & 2 else 0)
               ^ ((base ^ masks[1]) if i & 1 else 0)
               for i, mask in enumerate(masks))
    print(f"{len(masks)} parameter values, {len(profiles)} slots each, cutoff {cutoff}")
    print("selector monitor, quadratic coefficients, and both safe reflected probe outcomes verified")


if __name__ == "__main__":
    main()
