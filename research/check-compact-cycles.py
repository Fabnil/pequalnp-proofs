"""Replay the repeated candidate clock through all raw microsteps."""

from pathlib import Path
from runpy import run_path


RESEARCH = Path(__file__).resolve().parents[3] / "research"
UPDATE = run_path(str(RESEARCH / "check-cubic-stateful-latch.py"))["update"]


def run_candidate(p, state, outputs, tap):
    for mode, output in zip((1, 0, 0, 1), outputs):
        # The published checker writes 1 ^ colour ^ mode ^ tap.
        colour = 1 ^ mode ^ output
        for micro_slot in range(2 * p):
            state = UPDATE(p, state, int(micro_slot >= p), colour, 0, tap, mode)
    return state


def uniform_colours(colour, work, tap):
    return [colour] * 4, colour ^ (work & int(bool(tap)))


def two_tests(a, work, tap):
    first = (a >> 2) & 1
    second = int((a & 3) == 3)
    return [first, second, second, 0], first & second


def run_schedule(p, values, program, tap):
    m = 1 << (p - 1)
    state = 4 * m
    work = 0
    for value in values:
        outputs, accepted = program(value, work, tap)
        state = run_candidate(p, state, outputs, tap)
        work += accepted
        assert state // 2 == 2 * m + 2 * work + (1 - accepted), (value, work, state)
        assert not (((state // 2) & 1) & (state & 1)), (value, work, state)
    return work


def run_quadratic_challenges(p):
    m = 1 << (p - 1)
    state = 4 * m
    work = 0
    for index in range(32):
        p1 = int((index & 3) == 3)
        p2 = int((index & 12) == 12)
        for r in range(8):
            r0, r1, r2 = r & 1, (r >> 1) & 1, r >> 2
            mode = 1 ^ r2 ^ r0
            colour = (p1 & (r1 ^ r0)) ^ (p2 & (r2 ^ r0))
            d = int(r not in (0, 7))
            for slot in range(2 * p):
                state = UPDATE(p, state, int(slot >= p), 1 ^ mode ^ colour ^ d, 0, 0, mode)
        work += int(not (p1 or p2))
        assert state == 2 * (2 * m + 2 * work + 1), (index, work, state)
    return work


if __name__ == "__main__":
    p = 8
    counts = []
    values = [int((a & 7) == 7) for a in range(32)]
    for tap in (0, 4):
        counts.append(run_schedule(p, values, uniform_colours, tap))
    counts.append(run_schedule(p, list(range(32)), two_tests, 0))
    counts.append(run_quadratic_challenges(p))
    print("128 complete candidate cycles through raw layers verified")
    print("final work values for cubic, parity feedback, two tests, and full quadratic challenges:", *counts)
