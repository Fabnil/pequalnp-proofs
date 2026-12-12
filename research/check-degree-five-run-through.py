"""Replay a joint-degree-five word with arithmetic during verification."""

from itertools import product
from pathlib import Path
from runpy import run_path
from sys import argv


primitive = Path(argv[1]) if len(argv) > 1 else Path(__file__).with_name("check-binary-carry.py")
cell = run_path(str(primitive))["cell"]
PAD_M = ((0, 1, 5, 5, 6, 7, 7, 7), (0, 1, 1, 1, 2, 3, 7, 7))
PAD_N = ((0, 2, 2, 2, 4, 6, 6, 6), (0, 1, 1, 2, 4, 5, 5, 6))
KEEP = {0, 3, 4, 7}


def pad(value, p, table):
    tail_size = 1 << (p - 1)
    high, tail = divmod(value, tail_size)
    upper, local = divmod(high, 8)
    new_tail = tail if local in KEEP else 0
    return (8 * upper + table[local]) * tail_size + new_tail


def replace_low(value, flag):
    return (value & ~1) | flag


def letter(value, p, direction, commit, trace_failure, work_failure, phase, slot):
    top = (1 << (2 * p + 2)) - 1
    marker = (value >> 1) & 1
    scratch = value & 1
    fresh = 1 ^ direction ^ trace_failure
    if phase == 0:
        return replace_low(value, marker if commit else direction)
    if phase == 1:
        return value if slot else min(2 * value, top)
    if phase == 2:
        return value // 2 if slot else cell(value, p + 1, "borrow" if direction else "carry")
    if phase == 3:
        return min(2 * value, top) if slot else cell(value, p, "copy1" if direction else "copy0")
    if phase == 4:
        return replace_low(value if slot else value // 2, fresh)
    if phase == 5:
        new_marker = (marker | scratch) if direction else (marker & scratch)
        return (value & ~3) | (2 * new_marker) | (fresh ^ work_failure(value // 4))
    if phase == 6:
        return value if slot else pad(value, p, PAD_M[direction])
    return value if slot else pad(value, p, PAD_N[direction])


def challenge(value, p, direction, commit, trace_failure, work_failure):
    for phase, _, slot in product(range(8), range(p), (0, 1)):
        value = letter(value, p, direction, commit, trace_failure, work_failure, phase, slot)
    return value


def scan(value, p, direction, trace_fails, target):
    neutral = lambda work: 0
    compare = lambda work: int(work != target)
    challenges = ((0, neutral), (trace_fails, neutral), (0, compare), (0, neutral))
    for commit, (trace_failure, work_failure) in product((0, 1), challenges):
        value = challenge(value, p, direction, commit, trace_failure, work_failure)
    return value


def check_raw_letters():
    p = 4
    biases = (lambda work: 0, lambda work: 1, lambda work: (work // 3) & 1)
    size = 1 << (2 * p + 2)
    count = 0
    for direction, commit, trace_fail, work_fail, phase, slot in product(
            (0, 1), (0, 1), (0, 1), biases, range(8), (0, 1)):
        values = [letter(x, p, direction, commit, trace_fail, work_fail, phase, slot)
                  for x in range(size)]
        assert values == sorted(values) and 0 <= values[0] <= values[-1] < size
        count += 1
    return count


def check_rounds():
    cases = 0
    for p in (4, 8, 16):
        work_count = (1 << (p - 3)) - 1
        work_states = (range(work_count) if p <= 8 else
                       tuple(range(7)) + tuple(range(work_count // 2 - 3, work_count // 2 + 3)) +
                       tuple(range(work_count - 7, work_count)))
        for work, direction, marker, commit, trace_failure, work_failure, scratch in product(
                work_states, (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)):
            value = 4 * work + 2 * marker + scratch
            moves = commit and marker != direction
            new_work = work + (1 - 2 * direction) * moves
            if not 0 <= new_work < work_count:
                continue
            new_marker = direction if commit or trace_failure or work_failure else marker
            expected = 4 * new_work + 2 * new_marker + (1 ^ direction ^ trace_failure ^ work_failure)
            actual = challenge(value, p, direction, commit, trace_failure, lambda w: work_failure)
            assert actual == expected, (p, work, direction, marker, commit, actual, expected)
            cases += 1
    return cases


def check_factors():
    count = 0
    for work, direction, target, valid_trace_index in product(range(5), (0, 1), range(5), range(3)):
        if target == (0 if direction else 4):
            continue
        value = 4 * work + 2
        for trace, sign in product(range(3), (0, 1)):
            accepted = trace == valid_trace_index and sign == direction
            value = scan(value, 8, sign, int(not accepted), target)
        expected = 4 * (work + (1 - 2 * direction) * (work == target)) + 2
        assert value == expected, (work, direction, target, valid_trace_index, value, expected)
        count += 1
    return count


if __name__ == "__main__":
    print("global order on 1024 raw states", check_raw_letters(), "letter instances")
    print("challenge packets", check_rounds(), "arithmetic and validation instances")
    print("complete factor blocks", check_factors(), "three-trace instances")
