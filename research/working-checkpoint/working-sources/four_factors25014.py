"""Cover the matrix with four maximal factors, then trim their overlaps."""

from itertools import product
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).with_name('desk-selection-live.ScYEwm')))
from synthesize25014 import TARGET, bits, circuit_value, generate_factors, synthesize, weight


def maximal_masks(factors):
    maximal = []
    for m in sorted(factors, key=lambda m: (-weight(m), m)):
        if all(m & ~n for n in maximal):
            maximal.append(m)
    return maximal


def maximal_covers(maximal):
    positions = {j: [i for i, m in enumerate(maximal) if m & 1 << j] for j in bits(TARGET)}
    choices = {j: sum(1 << i for i in rows) for j, rows in positions.items()}
    all_choices = (1 << len(maximal)) - 1

    def search(left, missing, history):
        if left == 1:
            options = all_choices
            for j in bits(missing):
                options &= choices[j]
                if not options:
                    return
            for i in bits(options):
                yield tuple(sorted((*history, maximal[i])))
            return
        for i in positions[min(bits(missing), key=lambda j: len(positions[j]))]:
            mask = maximal[i]
            residual = missing & ~mask
            if residual and weight(residual) <= max_area * (left - 1):
                yield from search(left - 1, residual, (*history, mask))

    max_area = max(map(weight, maximal))
    return set(search(4, TARGET, ()))


def submasks(mask):
    m = mask
    while m:
        yield m
        m = (m - 1) & mask


def run(out, seconds):
    factors = {m: (m, a, b) for m, a, b in generate_factors()}
    maximal = maximal_masks(factors)
    covers = maximal_covers(maximal)
    print('four-factor maximal covers', len(covers), flush=True)
    best, deadline, tested = 35, time.monotonic() + seconds, 0
    for cover in sorted(covers):
        groups = []
        for mask in cover:
            union = 0
            for other in cover:
                if other != mask:
                    union |= other
            private = mask & ~union
            groups.append([m for m in submasks(mask) if m & private == private and m in factors])
        for a, b, c, d in product(*groups):
            if a | b | c | d != TARGET:
                continue
            value = [factors[m] for m in (a, b, c, d)]
            tested += 1
            for random_choice in (False, True, True, True):
                gates, wire = synthesize(value, random_choice)
                if len(gates) < best:
                    assert circuit_value(gates, wire) == TARGET
                    best = len(gates)
                    out.write_text(json.dumps([gates, wire]) + '\n')
                    print('best', best, 'tested', tested, flush=True)
                    if best <= 26:
                        return
            if time.monotonic() >= deadline:
                print('time limit after', tested, 'covers', flush=True)
                return
    print('checked', tested, 'four-factor covers', flush=True)


if __name__ == '__main__':
    run(Path(sys.argv[1]), int(sys.argv[2]))
