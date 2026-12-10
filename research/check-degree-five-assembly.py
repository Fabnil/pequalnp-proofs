"""Check arithmetic, full-chain order, retraction and a representative degree-five ANF."""

from itertools import product
from pathlib import Path
from runpy import run_path
from sys import argv


source = Path(argv[1]) if len(argv) > 1 else Path(__file__).with_name("check-binary-carry.py")
cell = run_path(str(source))["cell"]

PAD_M = ((0, 1, 5, 5, 6, 7, 7, 7), (0, 1, 1, 1, 2, 3, 7, 7))
PAD_N = ((0, 2, 2, 2, 4, 6, 6, 6), (0, 1, 1, 2, 4, 5, 5, 6))


def pad(x, p, table):
    plane, tail = divmod(x, 1 << (p - 1))
    upper, local = divmod(plane, 8)
    return ((8 * upper + table[local]) << (p - 1)) | (tail if local in (0, 3, 4, 7) else 0)


def arithmetic_letter(x, p, width, beta, stage, slot, prefix=False):
    if stage == 0:
        return min(2 * x, (1 << width) - 1) if slot == prefix else x
    if stage == 1:
        return x // 2 if slot else cell(x, p + 1, "borrow" if beta else "carry")
    if stage == 2:
        return min(2 * x, (1 << width) - 1) if slot else cell(x, p, "copy1" if beta else "copy0")
    return x if slot else x // 2


def validation_letter(x, p, width, beta, stage, slot, q, work_failure, prefix=False):
    if stage >= 2:
        if slot:
            return (x & ~1) | ((x >> 1) & 1)
        table = PAD_M if stage == 2 else PAD_N
        return pad(x, p, table[beta])
    e = 1 ^ beta ^ q
    if prefix:
        if stage == 0:
            return 2 * min(x, (1 << (width - 1)) - 1) + e
        return 4 * (x // 8) + 2 * beta + e
    work, tail = divmod(x, 4)
    b, s = divmod(tail, 2)
    flag = (b | s) if beta else (b & s)
    return 4 * work + 2 * flag + (e ^ work_failure)


def validate(x, p, width, beta, trace_failure, work_failure, prefix=False):
    for stage, _, slot in product(range(4), range(p), (0, 1)):
        x = validation_letter(x, p, width, beta, stage, slot, trace_failure, work_failure, prefix)
    return x


def arithmetic(x, p, width, beta, prefix=False):
    for stage, _, slot in product(range(4), range(p), (0, 1)):
        x = arithmetic_letter(x, p, width, beta, stage, slot, prefix)
    return x


arithmetic_cases = 0
for p, d in ((4, 1), (8, 4), (16, 7)):
    width = 2 * p + 2 + d
    work_count = 1 << d
    for w, beta, marker in product(range(work_count), (0, 1), (0, 1)):
        changed = w + (0 if marker == beta else 1 - 2 * beta)
        if not 0 <= changed < work_count:
            continue
        for prefix in (False, True):
            expected = 4 * changed + 3 * beta
            out = arithmetic(4 * w + 3 * marker, p, width, beta, prefix)
            assert out == expected
            assert arithmetic(out, p, width, beta, prefix) == expected
            arithmetic_cases += 1

guard_cases = 0
for beta, failures in product((0, 1), product(range(4), repeat=5)):
    x = 4 + 3 * (1 - beta)
    for failure in (0,) + failures + (0,):
        x = validate(x, 8, 18, beta, failure >> 1, failure & 1)
    rejected = any(failure in (1, 2) for failure in failures)
    assert x == 4 + 3 * (beta if rejected else 1 - beta)
    guard_cases += 1

order_cases = 0
p, d = 4, 1
width = 2 * p + 2 + d
states = range(1 << width)
for beta, stage, slot, prefix in product((0, 1), range(4), (0, 1), (False, True)):
    out = [arithmetic_letter(x, p, width, beta, stage, slot, prefix) for x in states]
    assert out == sorted(out) and out[-1] < len(states)
    order_cases += 1
    for q, tap in product((0, 1), (0, 1)):
        out = [validation_letter(x, p, width, beta, stage, slot, q, (x >> 2 & 1) ^ tap, prefix)
               for x in states]
        assert out == sorted(out) and out[-1] < len(states)
        order_cases += 1

retraction_cases = 0
for start in states:
    x = start
    for beta in (0, 1):
        for q in (0, 1, 0):
            x = validate(x, p, width, beta, q, 0, prefix=True)
        for _ in range(2):
            x = arithmetic(x, p, width, beta, prefix=True)
    assert x == 4 * min(start // 4, (1 << d) - 1) + 3
    retraction_cases += 1


def representative_decoder(mask, width):
    x = mask & ((1 << width) - 1)
    clock = mask >> width
    slot = clock & 1
    stage = clock >> 1 & 3
    beta = clock >> 3 & 1
    mode = clock >> 4 & 1
    prefix = bool(clock >> 5 & 1)
    q = int((clock >> 6 & 7) == 7)
    work_failure = (clock >> 9 & 1) & ((clock >> 10 & 1) ^ (x >> 2 & 1))
    if mode:
        return arithmetic_letter(x, 3, width, beta, stage, slot, prefix)
    return validation_letter(x, 3, width, beta, stage, slot, q, work_failure, prefix)


width = 7
variables = width + 11
coefficients = [representative_decoder(mask, width) for mask in range(1 << variables)]
for i in range(variables):
    half = 1 << i
    for block in range(0, len(coefficients), 2 * half):
        for j in range(block, block + half):
            coefficients[j + half] ^= coefficients[j]
degree = max(bin(mask).count("1") for mask, coeff in enumerate(coefficients) if coeff)
assert degree == 5

print("arithmetic and idempotence cases:", arithmetic_cases)
print("validation sequences:", guard_cases)
print("full-chain letter order checks:", order_cases)
print("prefix retractions over all raw starts:", retraction_cases)
print("joint representative ANF degree:", degree, "in", variables, "variables")
