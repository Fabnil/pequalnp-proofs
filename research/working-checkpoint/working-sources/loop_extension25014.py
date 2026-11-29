"""Synthesize paired biclique covers with diagonal corrections inside factors."""

from collections import defaultdict
from itertools import product
import json
from pathlib import Path
import sys
import time

from sym_cover25014 import PAIRING, graph, indices

sys.path.insert(0, str(Path(__file__).with_name('desk-selection-live.ScYEwm')))
from synthesize25014 import TARGET, circuit_value, generate_factors, pair, synthesize


def choices():
    _, loops, terms = graph()
    diagonals = sum(1 << (8 * i + PAIRING[i]) for i in loops)
    paired = [(1 << i) | (1 << (8 + j)) for i, j in enumerate(PAIRING)]
    raw = [1 << i for i in loops] + [1 << (8 + PAIRING[i]) for i in loops]
    extensions = [
        (sum(x for x, side in zip(raw, assignment) if side == 1),
         sum(x for x, side in zip(raw, assignment) if side == 2))
        for assignment in product(range(3), repeat=len(raw))
    ]
    result = set()
    for _, _, left, right in [*terms, (0, (), 0, 0)]:
        a = sum(paired[i] for i in indices(left))
        b = sum(paired[i] for i in indices(right))
        for da, db in extensions:
            aa, bb = a | da, b | db
            if not aa or not bb or aa & bb:
                continue
            mask, u, v = pair(aa, bb)
            if not mask or mask & ~TARGET:
                continue
            if (da or db) and not mask & diagonals:
                continue
            result.add((mask, u, v))
    return sorted(result, key=lambda f: (-bin(f[0]).count('1'), f[1:]))


def run(out, seconds, asymmetry=None):
    def split_pairs(support):
        cols = sum(((support >> (8 + j)) & 1) << i for i, j in enumerate(PAIRING))
        return bin((support & 255) ^ cols).count('1')

    if asymmetry is None:
        factors = choices()
        charges = [0] * len(factors)
        asymmetry = 0
    else:
        source = [(split_pairs(a) + split_pairs(b), (mask, a, b))
                  for mask, a, b in generate_factors()]
        ordered = sorted((p for p in source if p[0] <= asymmetry),
                         key=lambda p: (-bin(p[1][0]).count('1'), p[0]))
        charges, factors = map(list, zip(*ordered))
    locations = defaultdict(list)
    for i, (mask, _, _) in enumerate(factors):
        for bit in indices(mask):
            locations[bit].append(i)
    deadline = time.monotonic() + seconds
    best = 27
    print('factors', len(factors), flush=True)

    diagonal = sum(1 << (8 * i + PAIRING[i]) for i in graph()[1])
    use_charges = bool(asymmetry)

    def search(available, missing, selected, charge):
        nonlocal best, states, covers
        states += 1
        if not missing:
            covers += 1
            option = [factors[i] for i in selected]
            for random_choice in (False, True, True):
                gates, output = synthesize(option, random_choice)
                if len(gates) < best:
                    assert circuit_value(gates, output) == TARGET
                    best = len(gates)
                    out.write_text(json.dumps([gates, output]) + '\n')
                    print('best', best, 'after', covers, 'covers', flush=True)
                    return True
            return False
        if not available:
            return False
        if use_charges and charge < 2 * bin(missing & diagonal).count('1'):
            return False
        if states % 128 == 0 and time.monotonic() > deadline:
            raise TimeoutError
        if available == 1:
            options = locations[min(indices(missing), key=lambda bit: len(locations[bit]))]
            return any(search(0, 0, (*selected, i), charge - charges[i]) for i in options
                       if charges[i] <= charge and factors[i][0] & missing == missing)
        missing_count = bin(missing).count('1')
        if missing_count > available * bin(factors[0][0]).count('1'):
            return False
        diag_missing = missing & diagonal
        bit = min(indices(diag_missing or missing), key=lambda bit: len(locations[bit]))
        for i in locations[bit]:
            if charges[i] <= charge and search(available - 1, missing & ~factors[i][0],
                                               (*selected, i), charge - charges[i]):
                return True
        return False

    for limit in (3, 4, 5):
        states = covers = 0
        try:
            done = search(limit, TARGET, (), asymmetry)
        except TimeoutError:
            print('time limit', limit, 'states', states, 'covers', covers, flush=True)
            return
        print('exhausted' if not done else 'witness', limit, 'states', states, 'covers', covers,
              flush=True)
        if done:
            return


if __name__ == '__main__':
    run(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else None)
