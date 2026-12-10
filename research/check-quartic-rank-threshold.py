"""Replay the two-track preparation, anchor, terminal move and full-rank sweep."""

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


def local_letter(x, p, execution, dummy, q, failure, phase, slot, prefix):
    size = 1 << (2 * p + 2)
    lane, value = divmod(x, size)
    if prefix and (phase, slot) in ((0, 0), (2, 1)):
        return lane * size + left_prefix(value, p, q)
    out = ordinary(value, p, execution, dummy, q, failure, phase, slot)
    if not prefix and (phase, slot) in ((1, 1), (3, 0)):
        return lane * (size // 2) + out
    return lane * size + out


def packet(x, p, execution, dummy, q, failure, prefix=False, phases=None):
    for phase in range(4):
        for _, slot in product(range(p), (0, 1)):
            x = local_letter(x, p, execution, dummy, q, failure, phase, slot, prefix)
        if phases is not None:
            phases.append(x)
    return x


def zero(_w):
    return 0


def parity(x):
    return bin(x).count("1") % 2


prefix_raw = 0
for p in (4, 8, 16):
    size = 1 << (2 * p + 2)
    starts = range(2 * size) if p == 4 else [i * (2 * size - 1) // 128 for i in range(129)]
    for x in starts:
        assert packet(x, p, 1, 1, 0, zero, prefix=True) == (x // size) * size + 4
        prefix_raw += 1
    scan_base = 1 << p
    boundaries = []
    x = packet(size + 4, p, 0, 0, 0, zero, phases=boundaries)
    assert boundaries == [size + 8 * scan_base, 4 * scan_base + 6, size - 2, 2 * scan_base]
    x = packet(x, p, 0, 0, 0, zero)
    assert x == scan_base
    x = packet(x, p, 0, 0, 0, zero)
    assert x == scan_base // 2
    assert packet(4, p, 0, 0, 0, zero) == 4

transfer_order_trials = 0
size = 1024
for rho, q, mask in product((0, 1), (0, 1), (0, 1, 7, 23)):
    failure = lambda w: parity(mask & w)
    before = [local_letter(x, 4, 0, rho, q, failure, 1, 1, True) for x in range(2 * size)]
    after = [local_letter(x, 4, 0, rho, q, failure, 1, 1, False) for x in range(2 * size)]
    assert after == sorted(after)
    assert all(a ^ b == (i // size) * (size + size // 2) for i, (a, b) in enumerate(zip(before, after)))
    transfer_order_trials += 1

anchor_trials = 0
terminal_trials = 0
for p in (4, 8, 16):
    bound = 1 << (p - 4)
    for tail, u, rho, q, mask, offset in product(range(8), (0, 1), (0, 1), (0, 1), (0, 1, 7, 23), (0, 1)):
        failure = lambda w: parity(mask & w) ^ offset
        x = 8 * bound + tail
        result = packet(x, p, u, rho, q, failure)
        assert result // 8 == bound
        assert packet(result, p, 1, 1, 0, zero) == 8 * bound + 4
        anchor_trials += 1
    for mask in (0, 1, 2, 3, 7, 15, bound):
        start = bound - 1
        failure = lambda w: parity(mask & (w ^ start))
        x = packet(8 * start + 4, p, 0, 0, 0, failure)
        assert x == 8 * start + 4
        x = packet(x, p, 1, 0, 0, failure)
        assert x == 8 * bound
        x = packet(x, p, 1, 0, 0, failure)
        assert x == 8 * bound
        assert packet(x, p, 1, 1, 0, zero) == 8 * bound + 4
        terminal_trials += 1


def elementary(x, p, target):
    masks = [0] + [1 << i for i in range(p)] + [0]
    for u, rho in ((0, 0), (1, 0), (0, 1), (1, 1)):
        for mask in masks:
            failure = lambda w: parity(mask & (w ^ target))
            x = packet(x, p, u, rho, 0, failure)
    return x


threshold_trials = 0
for initial in (0, 1, 7, 14):
    for decision in (0, 1):
        image = {8 * (initial + decision) + 4, 8 * 16 + 4}
        for target in range(initial + 1, 16):
            image = {elementary(x, 8, target) for x in image}
        assert len(image) == 2 - decision
        assert 8 * 16 + 4 in image
        threshold_trials += 1

print("raw lane-prefix starts:", prefix_raw)
print("whole-chain R′ transfer order and affine differences:", transfer_order_trials)
print("anchor strip cases:", anchor_trials)
print("terminal edge commit/continue/dummy cases:", terminal_trials)
print("rank-one versus rank-two sweeps:", threshold_trials)
