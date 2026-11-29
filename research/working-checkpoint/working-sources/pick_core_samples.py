"""Choose exact truth-table samples with a smaller projected search tree."""

import argparse
from itertools import product
import json
from pathlib import Path
import random
import subprocess

from make_six_input_binary_proof import WORK, evaluate, sample


def leaves(cost, plan):
    kind = plan[0]
    if kind == 'core':
        if len(plan[2]) == 5:
            yield cost, tuple(plan[1]), tuple(plan[2])
    elif kind == 'one':
        b, _, child = plan[3]
        yield from leaves(b, child)
    elif kind == 'two':
        for b, _, child in plan[2:]:
            yield from leaves(b, child)


def alternatives(terms, variables, rounds):
    yield sample(terms, variables)[0]
    points = [sum(1 << v for use, v in zip(bits, variables) if use)
              for bits in product((0, 1), repeat=len(variables))]
    pos = {p for p in points if evaluate(terms, p)}
    neg = set(points) - pos
    choices = list(product(sorted(neg), sorted(pos)))
    rank = {q: bin(q[0] ^ q[1]).count('1') for q in choices}
    rng = random.Random(427600)
    for _ in range(rounds):
        variation = rng.uniform(0.5, 3.2)
        order = sorted(choices, key=lambda pair: rank[pair] + variation * rng.random())
        chosen = []
        no, yes = set(neg), set(pos)
        for a, b in order:
            if a in no and b in yes:
                chosen.append((a, b))
                no.remove(a)
                yes.remove(b)
        for a, b in order:
            if a in no or b in yes:
                chosen.append((a, b))
                no.discard(a)
                yes.discard(b)
        chosen_set = set(chosen)
        chosen = (chosen + [q for q in order if q not in chosen_set])[:32]
        rows = [a for a, _ in chosen] + [b for _, b in chosen]
        assert len(rows) == 64 and set(rows) == set(points)
        yield [sum(1 << i for i, row in enumerate(rows) if row >> t & 1) for t in range(6)]


def choose(target, rounds):
    result = []
    for cost, terms, support in leaves(target['binary'], target['proof']):
        possible = list(alternatives(terms, support, rounds))
        jobs = []
        for i, cols in enumerate(possible):
            roots = sorted({r for r in cols if 0 < r < 2 ** 64 - 1})
            jobs.append(f'{i} {len(roots)} {cost - 1} ' + ' '.join(map(str, roots)))
        response = subprocess.run([str(WORK / 'tmp/score_core_samples')],
                                  input='\n'.join(jobs) + '\n', text=True, check=True,
                                  capture_output=True).stdout.splitlines()
        rows = [(int(n), int(i), state) for i, n, state in (line.split() for line in response)]
        valid = [r for r in rows if r[2] == 'reject']
        if not valid:
            print('No completed lower-bound sample replays for', terms, flush=True)
            continue
        estimate, index, _ = min(valid)
        base = next(r for r in rows if r[1] == 0)
        result.append(dict(terms=terms, columns=possible[index], nodes=estimate, original_nodes=base[0]))
        print(terms, 'model nodes before', base[0], 'after', estimate, flush=True)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('unit')
    parser.add_argument('hits', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--rounds', type=int, default=80)
    args = parser.parse_args()
    plans = json.loads(args.hits.read_bytes())
    unit = next(r for r in plans if r['id'] == args.unit)
    result = choose(unit, args.rounds)
    args.output.write_text(json.dumps(result) + '\n')
