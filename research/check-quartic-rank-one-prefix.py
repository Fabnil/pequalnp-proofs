"""Replay the full-chain rank-one prefix and low-work interval normalization."""

from itertools import product
from pathlib import Path
from runpy import run_path
from sys import argv


research = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent
argv[1:] = [str(research / "check-binary-carry.py")]
ordinary = run_path(str(research / "check-quartic-guarded-up.py"))["letter"]


def left_prefix(x, p, q):
    half = 1 << (2 * p + 1)
    if x < half:
        return 2 * q
    y = x - half
    return 4 * (y // 2) + 2 * (q ^ (y >> 2 & 1))


def packet(x, p, execution, reset, q, failure, prefix):
    for phase, _, slot in product(range(4), range(p), (0, 1)):
        if prefix and (phase, slot) in ((0, 0), (2, 1)):
            x = left_prefix(x, p, q)
        else:
            x = ordinary(x, p, execution, reset, q, failure, phase, slot)
    return x


left_order_checks = 0
for p, q in product(range(4, 7), (0, 1)):
    values = [left_prefix(x, p, q) for x in range(1 << (2 * p + 2))]
    assert values == sorted(values) and values[-1] < len(values)
    left_order_checks += len(values)

raw_starts = 0
for p in (4, 8, 16):
    size = 1 << (2 * p + 2)
    starts = range(size) if p == 4 else [i * (size - 1) // 250 for i in range(251)]
    for x in starts:
        assert packet(x, p, 1, 1, 0, lambda _w: 0, True) == 4
        raw_starts += 1

other_packets = 0
for u, rho, q, mask in product((0, 1), (0, 1), (0, 1), (0, 1, 3, 9)):
    failure = lambda w: bin(w & mask).count("1") % 2
    values = {packet(x, 4, u, rho, q, failure, True) for x in range(1024)}
    assert len(values) == 1
    other_packets += 1

interval_starts = 0
for p, count in ((8, 12), (16, 40)):
    for x in range(8 * count):
        w, tail = divmod(x, 8)
        assert packet(x, p, 0, 0, 0, lambda _w: 0, False) == 8 * w + 4 * (tail // 4)
        x = packet(x, p, 0, 0, 1, lambda _w: 0, False)
        assert x == 8 * w
        x = packet(x, p, 1, 0, 0, lambda _w: 0, False)
        x = packet(x, p, 1, 1, 0, lambda _w: 0, False)
        assert x == 8 * w + 4
        interval_starts += 1

print("left-letter full-chain order samples:", left_order_checks)
print("final prefix packet starting states:", raw_starts)
print("other prefix packets with all 1024 raw starts:", other_packets)
print("raw interval starts normalized:", interval_starts)
