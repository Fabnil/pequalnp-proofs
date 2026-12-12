"""Replay the new single-pass rounding, persistent mode, and validation lag."""
from itertools import product
from pathlib import Path
from runpy import run_path
from sys import argv


# A public checkout keeps this file beside the periodic-carry implementation.
primitive_file = (Path(argv[1]) if len(argv) > 1 else
                  Path(__file__).with_name("check-binary-carry.py"))
cell = run_path(str(primitive_file))["cell"]

PAD_M = ((0, 1, 5, 5, 6, 7, 7, 7), (0, 1, 1, 1, 2, 3, 7, 7))
PAD_N = ((0, 2, 2, 2, 4, 6, 6, 6), (0, 1, 1, 2, 4, 5, 5, 6))
KEEP = {0, 3, 4, 7}


def pad(x, p, table):
    tail_size = 1 << (p - 1)
    high, tail = divmod(x, tail_size)
    upper, local = divmod(high, 8)
    new_tail = tail if local in KEEP else 0
    return (8 * upper + table[local]) * tail_size + new_tail


def emit(x, p, direction):
    top = (1 << (2 * p + 2)) - 1
    x = (x & ~1) | (1 - direction)
    for _ in range(p):
        x = min(2 * x, top)
    for _ in range(p):
        x = cell(x, p + 1, "carry" if direction == 0 else "borrow") // 2
    for _ in range(p):
        x = min(2 * cell(x, p, "copy0" if direction == 0 else "copy1"), top)
    for _ in range(p):
        x //= 2
    x = (x & ~3) | (2 * direction)
    for table in (PAD_M[direction], PAD_N[direction]):
        for _ in range(p):
            x = pad(x, p, table)
    return x


def trace_marker(direction, marker, scratch, chi):
    effective = scratch | chi
    return (marker & effective) if direction == 0 else (marker | effective)


def verify(direction, trace_failures, work_failures):
    marker, chi = 1 - direction, 1 - direction
    for trace_fail, work_fail in zip(trace_failures, work_failures):
        # Each challenge has at least two pairs of consecutive low slots.
        for _ in range(2):
            marker = trace_marker(direction, marker, 0, chi)
            chi = 1 ^ direction ^ trace_fail
            if work_fail:
                marker = direction
    return marker


checked = 0
for p in (4, 8, 16):
    work_count = 1 << (p - 4)
    cases = (range(work_count) if p < 16 else
             tuple(range(8)) + tuple(range((work_count // 2) - 4, (work_count // 2) + 4)) +
             tuple(range(work_count - 8, work_count)))
    count = 0
    for w, direction, marker in product(cases, (0, 1), (0, 1)):
        work_after = w + (0 if marker == direction else 1 - 2 * direction)
        if not 0 <= work_after < work_count:
            continue
        x = emit(4 * w + 2 * marker, p, direction)
        expected = 4 * work_after + 2 * direction
        assert x == expected and emit(x, p, direction) == expected
        count += 1
    print("p =", p, "rounding and repeat cases =", count)
    checked += count

verification_cases = 0
for direction, trace_middle, work_middle in product(
        (0, 1), product((0, 1), repeat=5), product((0, 1), repeat=5)):
    marker = verify(direction, (0,) + trace_middle + (0,), (0,) + work_middle + (0,))
    assert marker == (direction if any(trace_middle) or any(work_middle) else 1 - direction)
    verification_cases += 1

# Full raw local order, including arbitrary scratch values in the trace slot.
for direction in (0, 1):
    outputs = [trace_marker(direction, (x >> 2) & 1, (x >> 1) & 1, x & 1)
               for x in range(8)]
    assert outputs == sorted(outputs)

print("checked total rounding", checked, "validation sequences", verification_cases)
