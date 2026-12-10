"""Check the whole-chain prefix image and exact rank on a compiled small word."""

from itertools import product
from pathlib import Path
from runpy import run_path


root = Path(__file__).resolve().parent
rotation = root / "check-quartic-rotated-compiler.py"
if not rotation.exists():
    rotation = root.parent / "quartic-rotated-compiler" / rotation.name
rotated = run_path(str(rotation))
phase_word = rotated["phase_word"]
guarded_factor = rotated["guarded_factor"]
bookend = rotated["bookend"]
moves = rotated["moves"]


def rejecting_factor(x, p, bits, reflected):
    mask = (1 << bits) - 1 if reflected else 0
    for rho, u, reference, trace_tap, work_tap in product((0, 1), repeat=5):
        q = reference ^ trace_tap
        test = lambda w: ((w >> 1) & 1) * (reference ^ work_tap)
        x = mask ^ phase_word(x ^ mask, p, u, rho, q, test, (1, 2, 3, 0), bits=bits)
    return x


def check_projection():
    samples = 0
    overflow_packets = 0
    for p, bits in ((4, 8), (8, 12), (8, 13), (8, 15), (8, 16), (16, 24), (16, 31)):
        c = 1 << p
        h = 1 << (bits - p - 4)
        n = 1 << bits
        anchor = n - c // 2
        for rho, u, q, bit, twist in product((0, 1), repeat=5):
            test = lambda w: bit ^ (twist * (w & 1))
            assert phase_word(anchor, p, u, rho, q, test, (1, 2, 3, 0), bits=bits) == anchor
            overflow_packets += 1
        works = range(h) if h < 64 else (0, 1, 2, 31, 37, h // 2, h - 3, h - 2, h - 1)
        for w in works:
            lo = max(0, 16 * c * w - c)
            hi = 16 * c * (w + 1) - c - 1
            samples_for_work = range(lo, hi + 1) if p == 4 else (lo, hi, (lo + hi) // 2)
            for raw in samples_for_work:
                assert rejecting_factor(raw, p, bits, False) == bookend(w, p)
                samples += 1
            assert rejecting_factor(bookend(w, p), p, bits, True) == bookend(w, p, True)
        for raw in (range(n - c, n) if p == 4 else (n - c, n - 1)):
            assert rejecting_factor(raw, p, bits, False) == anchor
            samples += 1
        assert rejecting_factor(anchor, p, bits, True) == bookend(h - 1, p, True)
    return samples, overflow_packets


def image_factor(image, p, bits, target, reflected):
    return {guarded_factor(x, p, target, reflected, bits) for x in image}


def check_compiled_ranks():
    ranks = []
    p = 8
    for bits, m, base, maps in (
        (16, 3, 4, ((2, 2, 2), (0, 1, 1), (0, 1, 2))),
        (15, 2, 2, ((1, 1), (0, 1))),
    ):
        h = 1 << (bits - p - 4)
        image = {bookend(w, p, True) for w in range(h)}
        for target in range(base):
            image = image_factor(image, p, bits, target, False)
        for target in range(h - 1, base + m - 1, -1):
            image = image_factor(image, p, bits, target, True)
        assert image == {bookend(base + w, p, True) for w in range(m)}
        for old_map in maps:
            current = image
            for target in moves(range(base, base + m), (2 * base + j for j in old_map), True):
                current = image_factor(current, p, bits, target, False)
            for target in moves(range(2 * base, 2 * base + m), range(base, base + m), False):
                current = image_factor(current, p, bits, target, True)
            assert current == {bookend(base + w, p, True) for w in old_map}
            ranks.append((bits, len(current)))
    return ranks


if __name__ == "__main__":
    samples, overflow_packets = check_projection()
    print("Raw initialization samples:", samples, flush=True)
    print("Overflow anchor mode and flag cases:", overflow_packets, flush=True)
    print("Compiled full-image ranks:", check_compiled_ranks(), flush=True)
