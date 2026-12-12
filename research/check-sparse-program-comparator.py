#!/usr/bin/env python3
"""Replay the sparse quartic program prefix and compare–uncompare tape."""

from itertools import product
from pathlib import Path
from runpy import run_path


def find_comparator():
    filename = "check-streamed-cubic-comparison.py"
    here = Path(__file__).resolve()
    for directory in here.parents:
        for candidate in (directory / filename, directory / "research" / filename):
            if candidate.is_file():
                return run_path(str(candidate), run_name="streamed_comparison")
    raise RuntimeError(f"could not find {filename}")


COMPARATOR = find_comparator()
forward = COMPARATOR["forward"]
backward = COMPARATOR["backward"]
encode = COMPARATOR["encode"]
joint_degree = COMPARATOR["joint_degree"]


def program_step(program, width):
    quarter = 1 << (width - 2)
    if program < quarter:
        return 2 * program
    if program < 2 * quarter:
        return program + quarter
    return 3 * quarter + (program - 2 * quarter) // 2


def work_step(program, state, program_width, work_payload, bit, tap, pad):
    top = program >> (program_width - 1)
    low = program & 1
    direction = low ^ tap
    raw_width = work_payload + 2
    complement = (1 << raw_width) - 1
    fwd = forward(state, bit, pad, work_payload)
    inv = backward(state, bit, pad, work_payload)
    helper = fwd & (1 << (raw_width - 1))
    return (
        ((1 ^ top) * inv)
        ^ (direction * (fwd ^ inv))
        ^ ((top & direction) * (helper ^ fwd ^ inv))
        ^ ((top & (1 ^ direction) & low) * complement)
    )


def check_raw_order():
    for program_width, work_payload in product(range(3, 8), range(1, 5)):
        program_size = 1 << program_width
        work_size = 1 << (work_payload + 2)
        table = []
        for pad in (0, 1):
            row = []
            for program in range(program_size):
                bit = (program ^ (program >> (program_width - 1))) & 1
                tap = ((program >> 1) ^ (program >> (program_width - 1))) & 1
                low_outputs = [
                    work_step(program, state, program_width, work_payload, bit, tap, pad)
                    for state in range(work_size)
                ]
                cont = program_step(program, program_width) * work_size
                row.extend(cont + output for output in low_outputs)
            assert row == sorted(row)
            assert 0 <= row[0] <= row[-1] < program_size * work_size
            table.extend(row)
        assert joint_degree(table) <= 4


def tape(target, comparisons):
    forward_bits = [(target >> j) & 1 for j in reversed(range(comparisons))]
    comparison_bits = forward_bits + list(reversed(forward_bits))
    passes = [1] * comparisons + [0] * comparisons
    total = 2 * comparisons
    buffer = (
        sum(bit << (total - i) for i, bit in enumerate(comparison_bits))
        + sum(direction << (2 * total - i) for i, direction in enumerate(passes))
    )
    return buffer, comparison_bits, passes, 3 * total + 3


def check_tapes():
    examples = 0
    for comparisons in range(1, 13):
        limit = 1 << comparisons
        targets = range(limit) if comparisons <= 6 else (0, 1, limit // 2, limit - 2, limit - 1)
        works = range(limit) if comparisons <= 4 else (0, 1, limit // 2, limit - 1)
        for target in targets:
            start, bits, passes, width = tape(target, comparisons)
            for source, pad in product(works, (0, 1)):
                program = start
                payload = 2 * comparisons
                initial = encode(source, comparisons, pad)
                state = initial
                for i, (bit, direction) in enumerate(zip(bits, passes)):
                    assert program == start << i
                    assert program < 1 << (width - 2)
                    assert program & 1 == 0
                    assert ((program >> (2 * comparisons)) & 1) == bit
                    assert ((program >> (4 * comparisons)) & 1) == direction
                    next_state = work_step(program, state, width, payload, bit, direction, pad)
                    expected = (forward if direction else backward)(state, bit, pad, payload)
                    assert next_state == expected
                    state = next_state
                    program = program_step(program, width)
                assert program == start << (2 * comparisons)
                assert program < 1 << (width - 2)
                assert state == initial
                examples += 1
    return examples


if __name__ == "__main__":
    check_raw_order()
    print("Complete raw order and joint degree at most four for all tested program/work widths.")
    examples = check_tapes()
    print(f"Exact forward/reverse tape and program buffer in {examples} cases.")
