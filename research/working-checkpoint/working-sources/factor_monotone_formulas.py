"""Factor monotone truth tables in both polarities and keep shared gates."""

import argparse
from functools import lru_cache, reduce
import json
from pathlib import Path

from graft_six_input_gate import evaluate
from short_six_input_targets import INPUTS, minimal_terms

FULL = (1 << 64) - 1
FALSE, TRUE = 6, 7


class Formulas:
    def __init__(self, width):
        self.width = width
        self.gates = [None] * 8
        self.values = [*INPUTS, 0, FULL]
        self.dependencies = [frozenset()] * 8
        self.by_gate = {}

    def combine(self, op, a, b):
        if a > b:
            a, b = b, a
        x, y = self.values[a], self.values[b]
        value = x & y if op == 'and' else x | y
        if value == x:
            return a
        if value == y:
            return b
        gate = (op, a, b)
        if gate in self.by_gate:
            return self.by_gate[gate]
        k = len(self.gates)
        self.by_gate[gate] = k
        self.gates.append(gate)
        self.values.append(value)
        self.dependencies.append(self.dependencies[a] | self.dependencies[b] | {k})
        return k

    @lru_cache(None)
    def dual(self, wire):
        if wire < 6:
            return wire
        if wire == FALSE:
            return TRUE
        if wire == TRUE:
            return FALSE
        op, a, b = self.gates[wire]
        return self.combine('or' if op == 'and' else 'and', self.dual(a), self.dual(b))

    @lru_cache(None)
    def term(self, mask):
        wires = [i for i in range(6) if mask >> i & 1]
        return reduce(lambda a, b: self.combine('and', a, b), wires, TRUE)

    def alternatives(self, terms):
        yield reduce(lambda a, b: self.combine('or', a, b),
                     (self.term(t) for t in terms), FALSE)
        used = reduce(int.__or__, terms, 0)
        for i in range(6):
            bit = 1 << i
            if not used & bit:
                continue
            low = tuple(t for t in terms if not t & bit)
            derivatives = normalize(t ^ bit for t in terms if t & bit)
            high = normalize((*low, *derivatives))
            for cofactor in set((derivatives, high)):
                for b in self.candidates(cofactor):
                    branch = self.combine('and', i, b)
                    for a in self.candidates(low):
                        yield self.combine('or', a, branch)

    @lru_cache(None)
    def candidates(self, terms):
        if not terms:
            return (FALSE,)
        if terms == (0,):
            return (TRUE,)
        if len(terms) == 1:
            return (self.term(terms[0]),)
        positive = set(self.alternatives(terms))
        dual_terms = minimal_terms(dual_mask(terms))
        assert dual_terms
        negative = (self.dual(wire) for wire in self.alternatives(dual_terms))
        positive.update(negative)
        return tuple(sorted(positive, key=lambda i: (len(self.dependencies[i]), i))[:self.width])

    def export(self, root):
        assert root not in (FALSE, TRUE)
        mapping = {i: i for i in range(6)}
        circuit = []
        for i in sorted(self.dependencies[root]):
            op, a, b = self.gates[i]
            mapping[i] = len(circuit) + 6
            circuit.append((op, mapping[a], mapping[b]))
        return circuit, mapping[root]


def normalize(terms):
    minimal = []
    for mask in sorted(set(terms)):
        if not any(mask & m == m for m in minimal):
            minimal.append(mask)
    return tuple(minimal)


def dual_mask(terms):
    return sum(1 << a for a in range(64) if all(t & (63 ^ a) != t for t in terms))


def search(plans, out, width):
    arena = Formulas(width)
    targets = json.loads(plans.read_bytes())
    results = []
    for row in targets:
        root = arena.candidates(tuple(row['terms']))[0]
        if len(arena.dependencies[root]) > row['binary'] + 2:
            continue
        circuit, output = arena.export(root)
        assert evaluate(circuit, output, INPUTS) == row['table']
        results.append(dict(row, circuit=circuit, output=output))
        print(row['id'], len(circuit), flush=True)
    out.write_text(json.dumps(results, indent=2) + '\n')
    print('Targets', len(targets), 'hits', len(results))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plans', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--width', type=int, default=5)
    args = parser.parse_args()
    search(args.plans, args.output, args.width)
