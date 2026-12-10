"""Replay the overflow stages and the singleton-start saturated prefix."""

from itertools import product
from pathlib import Path
from runpy import run_path


folder = Path(__file__).resolve().parent
library = folder / "check-cubic-live-transport.py"
if not library.exists():
    library = folder.parents[2] / "research" / "check-cubic-live-transport.py"
update = run_path(str(library))["update"]


def packet(p, raw, fresh):
    for slot in range(2 * p):
        raw = update(p, raw, int(slot >= p), fresh[slot])
    return raw


def overflow_cases():
    tested = 0
    for p in (4, 8, 16):
        m = 1 << (p - 1)
        width = 8 * m * m
        tapes = ([0] * (2 * p), [1] * (2 * p), [0, 1] * p, [1, 0] * p)
        for b, tape in product((0, 1), tapes):
            assert packet(p, 2 * (3 * m - 1) + b, tape) // 2 == 3 * m
            assert packet(p, 2 * (3 * m) + b, tape) // 2 == 4 * m + 2 * b
            for work in (4 * m, 4 * m + 1, 7 * m, width // 2, width - 1):
                assert packet(p, 2 * work + b, tape) // 2 == 7 * m
            tested += 7
    return tested


def prefix_cases():
    tested = 0
    for p, total in ((4, 2), (8, 4), (8, 8)):
        m = 1 << (p - 1)
        for rest in product((0, 1), repeat=total - 1):
            colors = (*rest, 0)
            for threshold in range(1, total + 1):
                raw = 2 * (3 * m - 4 * threshold)
                for q in colors:
                    for _ in range(4):
                        raw = packet(p, raw, [q] * (2 * p))
                count = sum(colors)
                expected = 7 * m if count >= threshold else 3 * m + 4 * (count - threshold)
                assert raw == 2 * expected
                tested += 1
    return tested


if __name__ == "__main__":
    print("Exact overflow packet calls:", overflow_cases())
    print("Singleton saturated prefixes:", prefix_cases())
