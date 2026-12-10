"""Replay the rotated guarded packet, both polarities, and a compiled word."""

from itertools import product
from pathlib import Path
from runpy import run_path


root = Path(__file__).resolve().parent
carry_path = root / "check-binary-carry.py"
if not carry_path.exists():
    carry_path = root.parents[2] / "research" / "check-binary-carry.py"
cell = run_path(str(carry_path))["cell"]


def letter(x, p, u, rho, q, test, phase, slot, bits=None):
    bits = 2 * p if bits is None else bits
    top = (1 << bits) - 1
    if (phase, slot) in ((0, 0), (2, 1)):
        saturated = x >= (1 << (bits - 1))
        prefix = (top if saturated else 2 * x) & ~3
        v = saturated or ((x >> 2) & 1)
        return prefix | 2 * (q ^ v)
    if (phase, slot) in ((1, 1), (3, 0)):
        w = x >> 4
        v = rho or ((x >> 3) & 1)
        return 8 * w + 4 * v + 2 * (q ^ v ^ test(w))
    carry = phase in (1, 3)
    shifted = cell(x, p + 1 if carry else p, "carry" if carry else "copy0")
    v, b = (x >> 2) & 1, (x >> 1) & 1
    new_v = v & b
    new_b = (v & (1 ^ b ^ u)) ^ (u & rho)
    low = 0 if (x >> p) & 1 else 4 * new_v + 2 * new_b
    return (shifted & ~7) | low


def phase_word(x, p, u, rho, q, test, phases, live=False, bits=None):
    bits = 2 * p if bits is None else bits
    for phase, _, slot in product(phases, range(p), (0, 1)):
        if live and (phase, slot) in ((0, 0), (2, 1)):
            assert x < 1 << (bits - 1), (p, bits, u, rho, q, phase, x)
        x = letter(x, p, u, rho, q, test, phase, slot, bits)
    return x


def packet(x, p, u, rho, q, test, reflected=False, bits=None):
    bits = 2 * p if bits is None else bits
    mask = (1 << bits) - 1 if reflected else 0
    return mask ^ phase_word(x ^ mask, p, u, rho, q, test, (1, 2, 3, 0), live=True, bits=bits)


def bookend(w, p, reflected=False):
    return (w << (p + 4)) + (1 << (p + 3)) + (-3 if reflected else 2)


def expanded_sum(x, p):
    return (x >> (p + 1)) + ((x >> p) & 1)


def parity(x):
    return bin(x).count("1") & 1


def check_order():
    count = 0
    p = 4
    top = (1 << (2 * p)) - 1
    functions = (lambda w: 0, lambda w: parity(w), lambda w: (w // 3) & 1)
    for u, rho, q, test, phase, slot, reflected in product(
        (0, 1), (0, 1), (0, 1), functions, range(4), (0, 1), (0, 1)
    ):
        mask = top if reflected else 0
        outputs = [
            mask ^ letter(x ^ mask, p, u, rho, q, test, phase, slot)
            for x in range(top + 1)
        ]
        assert sorted(outputs) == outputs and 0 <= outputs[0] <= outputs[-1] <= top
        count += 1
    return count


def check_expanded_read():
    count = 0
    p = 4
    for x, u, rho, q in product(range(1 << (2 * p)), (0, 1), (0, 1), (0, 1)):
        test = parity
        w, flag_word = divmod(expanded_sum(x, p), 8)
        v = rho or (flag_word >> 2)
        assert phase_word(x, p, u, rho, q, test, (1,)) == 8 * w + 4 * v + 2 * (q ^ v ^ test(w))
        count += 1
    return count


def check_packets():
    count = 0
    for p in (4, 8, 16):
        height = 1 << (p - 4)
        work = range(height) if p < 16 else (0, 1, 15, 35, height // 2, height - 2, height - 1)
        top = (1 << (2 * p)) - 1
        for w, mode, q, fail, reflect_pad in product(work, (0, 1), (0, 1), (0, 1), (0, 1)):
            test = lambda w_: parity(w_ ^ w) ^ fail
            x = bookend(w, p, reflect_pad)
            assert expanded_sum(x, p) == 8 * w + 4
            assert top ^ x == bookend(height - 1 - w, p, not reflect_pad)
            if mode == 0:
                y = packet(x, p, 0, 0, q, test)
                assert expanded_sum(y, p) == 8 * w + 4 * (1 ^ q ^ fail)
                # With a rejected marker, every later real execution leaves work fixed.
                if q ^ fail:
                    z = packet(y, p, 1, 0, 1 ^ q, lambda w_: 1 ^ test(w_))
                    assert expanded_sum(z, p) == 8 * w
            elif not q and not fail and w + 1 < height:
                y = packet(x, p, 1, 0, q, test)
                assert expanded_sum(y, p) == 8 * (w + 1)
            z = packet(x, p, mode, 1, q, test)
            assert z >> (p + 4) == w and expanded_sum(z, p) // 8 == w
            end = packet(z, p, 1, 1, 0, lambda _: 0)
            assert end == bookend(w, p)
            count += 1
    return count


def moves(sources, targets, up):
    pairs = list(zip(sources, targets))
    for source, target in reversed(pairs) if up else pairs:
        if up:
            yield from range(source, target)
        else:
            yield from range(source, target, -1)


def guarded_factor(x, p, target, reflected, bits=None):
    bits = 2 * p if bits is None else bits
    height = 1 << (bits - p - 4)
    padding = target is None
    target = 0 if padding else (height - 1 - target if reflected else target)
    # A reference bit and a trace-check bit precede one challenge bit per work bit.
    challenge_bound = 4 * height
    for wrong_proposal, rho, u, challenge in product((1, 0), (0, 1), (0, 1), range(challenge_bound)):
        ref = challenge & 1
        q = (wrong_proposal or padding) & (ref ^ ((challenge >> 1) & 1))
        work_mask = (challenge >> 2) ^ ((height - 1) * ref)
        test = lambda w: parity((w ^ target) & work_mask)
        x = packet(x, p, u, rho, q, test, reflected, bits)
    return x


def check_word():
    # Includes repeated direction changes, padding factors, and noninjective source letters.
    old = ((0, 0, 1), (0, 1, 2), (1, 2, 2), (0, 2, 2))
    m, m2, p = 3, 4, 8
    low = range(m2, m2 + m)
    high = range(2 * m2, 2 * m2 + m)
    x = [bookend(w, p, reflected=True) for w in low]
    expected = list(range(m))
    count = 0
    for old_letter in old:
        for t in moves(low, (2 * m2 + j for j in old_letter), up=True):
            x = [guarded_factor(y, p, t, reflected=False) for y in x]
            count += len(x)
        x = [guarded_factor(y, p, None, reflected=False) for y in x]
        count += len(x)
        for t in moves(high, low, up=False):
            x = [guarded_factor(y, p, t, reflected=True) for y in x]
            count += len(x)
        x = [guarded_factor(y, p, None, reflected=True) for y in x]
        count += len(x)
        expected = [old_letter[j] for j in expected]
        assert x == [bookend(m2 + j, p, reflected=True) for j in expected]
    return count


if __name__ == "__main__":
    print("Ordered letter tables on the full physical chain:", check_order(), flush=True)
    print("Arbitrary-padding expanded inputs:", check_expanded_read(), flush=True)
    print("Validation, execution, dummy and cross-pad cases:", check_packets(), flush=True)
    print("Guarded factors with complete challenge scans in a compiled word:", check_word(), flush=True)
