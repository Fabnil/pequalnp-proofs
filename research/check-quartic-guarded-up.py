"""Replay the quartic guarded upward and dummy-reset packets."""

from itertools import product
from pathlib import Path
from runpy import run_path
from sys import argv


primitive = Path(argv[1]) if len(argv) > 1 else Path(__file__).with_name("check-binary-carry.py")
cell = run_path(str(primitive))["cell"]


def letter(x, p, execution, reset, q, failure, phase, slot):
    top = (1 << (2 * p + 2)) - 1
    left = (phase, slot) in ((0, 0), (2, 1))
    right = (phase, slot) in ((1, 1), (3, 0))
    if left:
        saturated = x >= 1 << (2 * p + 1)
        prefix = (top if saturated else 2 * x) & ~3
        v = saturated or ((x >> 2) & 1)
        return prefix | 2 * (q ^ v)
    if right:
        work = x >> 4
        v = reset or ((x >> 3) & 1)
        return 8 * work + 4 * v + 2 * (q ^ v ^ failure(work))
    carry = phase in (1, 3)
    shifted = cell(x, p + 1 if carry else p, "carry" if carry else "copy0")
    v, b = (x >> 2) & 1, (x >> 1) & 1
    new_v = v & b
    new_b = (v & (1 ^ b ^ execution)) ^ (execution & reset)
    return (shifted & ~7) | (0 if (x >> p) & 1 else 4 * new_v + 2 * new_b)


def packet(x, p, execution, reset, q, failure):
    for phase, _, slot in product(range(4), range(p), (0, 1)):
        x = letter(x, p, execution, reset, q, failure, phase, slot)
    return x


def raw_order(p):
    width = 1 << (2 * p + 2)
    tests = (lambda w: 0, lambda w: 1, lambda w: (w // 3) & 1)
    count = 0
    for execution, reset, q, failure, phase, slot in product((0, 1), (0, 1), (0, 1), tests, range(4), (0, 1)):
        outputs = [letter(x, p, execution, reset, q, failure, phase, slot) for x in range(width)]
        assert outputs == sorted(outputs) and 0 <= outputs[0] <= outputs[-1] < width
        count += 1
    return count


def packet_cases():
    count = 0
    for p in (4, 8, 16):
        works = (range(1) if p == 4 else range(13) if p == 8 else (0, 1, 31, 127, 255, 4091))
        for execution, reset, q, work, mask, offset in product((0, 1), (0, 1), (0, 1), works, range(8), (0, 1)):
            failure = lambda w: bin(w & mask).count("1") % 2 ^ offset
            flags = ((0, 0), (0, 1), (1, 0)) if reset else ((0, 0), (1, 0))
            for v, b in flags:
                if execution and not reset and v and (q or failure(work)):
                    continue
                # Nonmatching continuations after a real execution have v=0.
                if p == 4 and execution and not reset and v:
                    continue
                delta = q ^ failure(work)
                if reset:
                    expected = 8 * work + 4 * (1 ^ delta) + 2 * delta
                elif execution:
                    expected = 8 * (work + v)
                else:
                    expected = 8 * work + 4 * (v & (1 ^ delta))
                actual = packet(8 * work + 4 * v + 2 * b, p, execution, reset, q, failure)
                assert actual == expected, (p, execution, reset, q, work, mask, offset, v, b)
                count += 1
    return count


if __name__ == "__main__":
    print("Global raw order through all 1024 states", raw_order(4), "letter tables")
    print("Real and dummy packet behavior", packet_cases(), "cases")
