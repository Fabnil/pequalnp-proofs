"""Factor monotone truth tables in both polarities and keep shared gates."""

import argparse
from functools import lru_cache, reduce
import json
from pathlib import Path

INPUT_WIDTH = 8
ROW_COUNT = 1 << INPUT_WIDTH
INPUTS = [sum(1 << r for r in range(ROW_COUNT) if r >> i & 1) for i in range(INPUT_WIDTH)]

def minimal_terms(table):
    return tuple(r for r in range(ROW_COUNT) if table >> r & 1 and not any(
        table >> (r ^ (1 << i)) & 1 for i in range(INPUT_WIDTH) if r >> i & 1))

FULL = (1 << ROW_COUNT) - 1
FALSE, TRUE = INPUT_WIDTH, INPUT_WIDTH + 1


class Formulas:
    def __init__(self, width):
        self.width = width
        self.gates = [None] * (INPUT_WIDTH + 2)
        self.values = [*INPUTS, 0, FULL]
        self.dependencies = [frozenset()] * (INPUT_WIDTH + 2)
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
        if wire < INPUT_WIDTH:
            return wire
        if wire == FALSE:
            return TRUE
        if wire == TRUE:
            return FALSE
        op, a, b = self.gates[wire]
        return self.combine('or' if op == 'and' else 'and', self.dual(a), self.dual(b))

    @lru_cache(None)
    def term(self, mask):
        wires = [i for i in range(INPUT_WIDTH) if mask >> i & 1]
        return reduce(lambda a, b: self.combine('and', a, b), wires, TRUE)

    def alternatives(self, terms):
        yield reduce(lambda a, b: self.combine('or', a, b),
                     (self.term(t) for t in terms), FALSE)
        used = reduce(int.__or__, terms, 0)
        for i in range(INPUT_WIDTH):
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
        mapping = {i: i for i in range(INPUT_WIDTH)}
        circuit = []
        for i in sorted(self.dependencies[root]):
            op, a, b = self.gates[i]
            mapping[i] = len(circuit) + INPUT_WIDTH
            circuit.append((op, mapping[a], mapping[b]))
        return circuit, mapping[root]


def normalize(terms):
    minimal = []
    for mask in sorted(set(terms)):
        if not any(mask & m == m for m in minimal):
            minimal.append(mask)
    return tuple(minimal)


def dual_mask(terms):
    return sum(1 << a for a in range(ROW_COUNT) if all(t & ((ROW_COUNT - 1) ^ a) != t for t in terms))



if __name__ == '__main__':
    import sys
    arena = Formulas(int(sys.argv[1]))
    E=[(0,3),(1,3),(0,4),(2,4),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(5,6),(0,7),(2,7),(3,7),(4,7),(5,7),(6,7)]
    terms=tuple(sorted((1 << a) | (1 << b) for a,b in E))
    alternatives = [arena.export(root) for root in arena.candidates(terms)]
    print('best',len(alternatives[0][0]),alternatives[0],flush=True)
    for index,(C,o) in enumerate(alternatives):
        output=INPUTS[:]
        for op,a,b in C:
            output.append(output[a] | output[b] if op == "or" else output[a] & output[b])
        assert minimal_terms(output[o]) == terms
    Path(__file__).with_name('witness_factor_seeds.json').write_text(json.dumps(alternatives)+'\n')
