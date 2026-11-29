"""Seek a short extension of a synthesized five-input cofactor circuit."""

import argparse
import json
from pathlib import Path

from factor_monotone_formulas import Formulas, normalize
from factor_six_input_cofactor import lift, samples, suffixes
from graft_six_input_gate import evaluate, restrict_table
from short_six_input_targets import INPUTS


def witness(arena, row):
    table = row['table']
    terms = row['terms']
    bound = row['binary'] + 2
    best = None
    for pin in range(6):
        bit = 1 << pin
        sides = (tuple(t for t in terms if not t & bit), normalize(t & ~bit for t in terms))
        values = [restrict_table(table, pin, i) for i in (0, 1)]
        for high in (0, 1):
            if not sides[high] or sides[high] == (0,):
                continue
            for root in arena.candidates(sides[high]):
                count = len(arena.dependencies[root])
                extra = bound - count - 2
                if extra < 0:
                    continue
                circuit, out = arena.export(root)

                def shorten(wire):
                    assert wire != pin
                    return wire - int(wire > pin)

                base = [(op, shorten(a), shorten(b)) for op, a, b in circuit]
                for word, fragment, outlet in suffixes(samples(base), extra):
                    result = values[1] & word if high else values[0] | word
                    if result != values[1-high]:
                        continue
                    gates, output = lift(base, shorten(out), fragment, outlet, pin, tuple(range(5)), high)
                    assert evaluate(gates, output, INPUTS) == table
                    best = dict(row, circuit=gates, output=output, cofactor=pin)
                    bound = len(gates) - 1
                    break
    return best


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plans', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--width', type=int, default=8)
    args = parser.parse_args()
    arena = Formulas(args.width)
    rows = json.loads(args.plans.read_bytes())
    hits = []
    for row in rows:
        match = witness(arena, row)
        if match is not None:
            hits.append(match)
            print(row['id'], len(match['circuit']), row['work'], flush=True)
    args.output.write_text(json.dumps(hits, indent=2) + '\n')
    print('Targets', len(rows), 'hits', len(hits))
