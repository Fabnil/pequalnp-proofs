"""Check the finite guard/tail decomposition against direct scalar words."""

from collections import defaultdict
from itertools import combinations, product
from random import Random


def parity(value):
    return bin(value).count("1") % 2


def carry_index(value):
    changed = value ^ (value + 1)
    return changed.bit_length() - 1


def build_cases(q, q2, low, k, patterns):
    step = 1 << k
    high_width = q - k
    grouped = defaultdict(list)
    for pattern in patterns:
        for offset in range(step):
            for h in range(1 << high_width):
                base = h * step + offset
                if base + len(pattern) > len(q2):
                    continue
                crossing = offset + len(pattern) > step
                index = carry_index(h) if crossing else -1
                for guard in range(2 if crossing else 1):
                    signs = []
                    for j in range(len(pattern)):
                        t = base + j
                        sign = q2[t] ^ parity(low & (t % step))
                        if t // step != h:
                            sign ^= guard
                        signs.append(sign)
                    if all((a ^ signs[0]) == (b ^ pattern[0])
                           for a, b in zip(signs, pattern)):
                        grouped[pattern, offset, index, guard].append((h, signs[0]))
    return grouped


def verify_one(q, q2, patterns):
    k = min(q, (max(map(len, patterns)) - 1).bit_length())
    step = 1 << k
    high_width = q - k
    checks = 0
    for low in range(step):
        cases = build_cases(q, q2, low, k, patterns)
        for (pattern, _, index, _), entries in cases.items():
            shift = index + 1
            free_width = high_width - shift
            alphabet = 1 << free_width
            assert len(entries) & (len(entries) - 1) == 0
            allowed_tails = sum(
                len({base ^ parity(tail & (h >> shift)) for h, base in entries}) == 1
                for tail in range(alphabet)
            )
            assert allowed_tails <= alphabet // len(entries) <= 1 << (len(pattern) - 1)

        for high, constant in product(range(1 << high_width), (0, 1)):
            raw = tuple(q2[t] ^ parity(low & (t % step)) ^
                        parity(high & (t // step)) ^ constant for t in range(len(q2)))
            contains = any(tuple(raw[i:i + len(pattern)]) == pattern
                           for pattern in patterns
                           for i in range(len(raw) - len(pattern) + 1))
            witnessed = False
            for (pattern, _, index, guard), entries in cases.items():
                if index >= 0 and parity(high & ((1 << (index + 1)) - 1)) != guard:
                    continue
                if any((base ^ parity(high & h) ^ constant) == pattern[0]
                       for h, base in entries):
                    witnessed = True
                    break
            assert contains == witnessed
            checks += 1
    return checks


if __name__ == "__main__":
    rng = Random(42832)
    checks = 0
    for q in range(2, 7):
        pairs = tuple((1 << i) | (1 << j) for i, j in combinations(range(q), 2))
        for _ in range(20):
            quadratic = tuple(mask for mask in pairs if rng.randrange(2))
            q2 = tuple(sum((value & mask) == mask for mask in quadratic) % 2
                       for value in range(1 << q))
            patterns = [tuple(rng.randrange(2) for _ in range(rng.randint(2, 6)))
                        for _ in range(rng.randint(1, 4))]
            patterns = tuple(sorted({pattern for pattern in patterns if len(pattern) <= len(q2)}))
            if patterns:
                checks += verify_one(q, q2, patterns)
    print(f"{checks} scalar perturbations passed motif-case and tail-size checks")
