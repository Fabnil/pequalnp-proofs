"""Convert RUP clauses into precursors in an ordinary resolution DAG."""

import argparse
import json
from pathlib import Path
import random


def read_cnf(path):
    return [frozenset(map(int, line.split()[:-1]))
            for line in path.read_text().splitlines()
            if line and line[0] not in 'pc']


def read_trace(path):
    return [frozenset(map(int, line.split()[:-1]))
            for line in path.read_text().splitlines()
            if line and line[0] not in 'dc']


def resolve(left, right, pivot):
    assert pivot in left and -pivot in right
    return (left - {pivot}) | (right - {-pivot})


class Derivation:
    def __init__(self, axioms):
        self.lines = []
        self.ids = {}
        for clause in axioms:
            self.add(clause, None)

    def add(self, clause, parents):
        if clause in self.ids:
            return self.ids[clause]
        identifier = len(self.lines)
        self.ids[clause] = identifier
        self.lines.append((clause, parents))
        return identifier

    def rup(self, target, pool, rng):
        values = {-lit for lit in target}
        if any(-lit in values for lit in values):
            return None
        trail = []
        ordered = list(pool)
        if rng is not None:
            rng.shuffle(ordered)
        conflict = None
        while conflict is None:
            changed = False
            for i in ordered:
                clause = self.lines[i][0]
                if clause & values:
                    continue
                live = [lit for lit in clause if -lit not in values]
                if not live:
                    conflict = i
                    break
                if len(live) == 1:
                    unit = live[0]
                    values.add(unit)
                    trail.append((unit, i))
                    changed = True
            if not changed and conflict is None:
                return None
        for unit, reason in reversed(trail):
            clause = self.lines[conflict][0]
            if -unit in clause:
                result = resolve(clause, self.lines[reason][0], -unit)
                conflict = self.add(result, (conflict, reason, -unit))
        assert self.lines[conflict][0] <= target
        return conflict

    def trim(self, root):
        needed = {root}
        for i in range(root, -1, -1):
            if i in needed and self.lines[i][1] is not None:
                needed.update(self.lines[i][1][:2])
        index = {}
        trace = []
        for i in sorted(needed):
            clause, parents = self.lines[i]
            index[i] = len(trace)
            if parents is not None:
                a, b, pivot = parents
                assert resolve(frozenset(trace[index[a]][0]), frozenset(trace[index[b]][0]), pivot) == clause
                parents = (index[a], index[b], pivot)
            trace.append((sorted(clause), parents))
        assert trace[-1][0] == []
        return trace


def transform(axioms, clauses, seed):
    rng = None if seed == 0 else random.Random(seed)
    trace = Derivation(axioms)
    pool = list(range(len(trace.lines)))
    for i, clause in enumerate(clauses):
        line = trace.ids.get(clause)
        if line is None:
            line = trace.rup(clause, pool, rng)
        if line is None:
            return None, i
        if line not in pool:
            pool.append(line)
        if not trace.lines[line][0]:
            return trace.trim(line), i
    return None, len(clauses)


def search(cnf, drat, output, rounds):
    axioms, clauses = read_cnf(cnf), read_trace(drat)
    best = None
    for seed in range(rounds):
        proof, stop = transform(axioms, clauses, seed)
        if proof is None:
            print('RUP elaboration stopped at', stop, 'seed', seed, flush=True)
            break
        if best is None or len(proof) < len(best):
            output.write_text(json.dumps(proof) + '\n')
            best = proof
            print('Lines', len(best), 'seed', seed, flush=True)
    return best


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cnf', type=Path)
    parser.add_argument('drat', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--rounds', type=int, default=64)
    args = parser.parse_args()
    search(args.cnf, args.drat, args.output, args.rounds)
