"""Search for bounded PHP proofs by giving each RUP check a propagation order."""

import argparse
from pathlib import Path
from tempfile import TemporaryFile


class CNF:
    def __init__(self, output):
        self.output = output
        self.variables = 0
        self.clauses = 0
        self.true = self.new()
        self.add(self.true)

    def new(self):
        self.variables += 1
        return self.variables

    def add(self, *lits):
        self.output.write(' '.join(map(str, lits)) + ' 0\n')
        self.clauses += 1

    def conjunction(self, lits):
        lits = list(lits)
        if not lits:
            return self.true
        if len(lits) == 1:
            return lits[0]
        result = self.new()
        for literal in lits:
            self.add(-result, literal)
        self.add(result, *(-literal for literal in lits))
        return result

    def disjunction(self, lits):
        return -self.conjunction(-literal for literal in lits)

    def at_most_one(self, lits):
        seen = -self.true
        for literal in lits:
            self.add(-literal, -seen)
            seen = self.disjunction((literal, seen))

    def less(self, left, right):
        # Time bits are stored least significant first.
        current = -self.true
        for a, b in zip(left, right):
            result = self.new()
            self.add(a, -b, result)
            self.add(-a, b, -result)
            self.add(a, b, -current, result)
            self.add(a, b, current, -result)
            self.add(-a, -b, -current, result)
            self.add(-a, -b, current, -result)
            current = result
        return current


def partitions(total, limit):
    if total == 0:
        yield ()
    for step in range(min(total, limit), 0, -1):
        for rest in partitions(total - step, step):
            yield (step, *rest)


def staircase_patterns(holes):
    """Canonical subclauses obtained from a base PHP propagation conflict."""
    pigeons = holes + 1
    rows = [2, 2] + [0] * (pigeons - 2)
    yield tuple(sorted(rows))  # Two pigeons already use the same hole.
    for filled in range(holes + 1):
        for roles in partitions(filled, filled):
            n = len(roles)
            for forced in range(holes - filled + 1):
                rows = [0] * pigeons
                hole = 0
                for p, count in enumerate(roles):
                    for h in range(hole, hole + count):
                        rows[p] |= 2 << (2 * h)
                    hole += count
                for q in range(forced):
                    for h in range(filled + q + 1, holes):
                        rows[n + q] |= 1 << (2 * h)
                for h in range(filled + forced, holes):
                    rows[n + forced] |= 1 << (2 * h)
                yield tuple(sorted(rows))


def encode(cnf, holes, lines, staircase):
    pigeons = holes + 1
    variables = pigeons * holes
    bits = variables.bit_length()
    clauses = [[(cnf.new(), cnf.new()) for _ in range(variables)] for _ in range(lines)]
    for it, current in enumerate(clauses):
        for plus, minus in current:
            cnf.add(-plus, -minus)
        if it + 1 == lines:
            for plus, minus in current:
                cnf.add(-plus)
                cnf.add(-minus)
        else:
            cnf.add(*(s for pair in current for s in pair))

        time = [tuple(cnf.new() for _ in range(bits)) for _ in range(variables)]
        pos = [cnf.new() for _ in range(variables)]
        neg = [cnf.new() for _ in range(variables)]
        learned_support = [[] for _ in range(variables)]
        conflicts = []
        for v, (plus, minus) in enumerate(current):
            cnf.add(-pos[v], -neg[v])
            cnf.add(-plus, neg[v])
            cnf.add(-minus, pos[v])
            for bit in time[v]:
                cnf.add(-plus, -bit)
                cnf.add(-minus, -bit)

        for prior in clauses[:it]:
            event_time = tuple(cnf.new() for _ in range(bits))
            pivot = [cnf.new() for _ in range(variables)]
            cnf.at_most_one(pivot)
            active = cnf.disjunction(pivot)
            conflict_conditions = []
            for v, (plus, minus) in enumerate(prior):
                h = pivot[v]
                learned_support[v].append(h)
                cnf.add(-h, pos[v], neg[v])
                cnf.add(-h, -pos[v], plus)
                cnf.add(-h, -neg[v], minus)
                for a, b in zip(time[v], event_time):
                    cnf.add(-h, -a, b)
                    cnf.add(-h, a, -b)
                earlier = cnf.less(time[v], event_time)
                cnf.add(-active, h, -plus, neg[v])
                cnf.add(-active, h, -minus, pos[v])
                cnf.add(-active, h, -plus, earlier)
                cnf.add(-active, h, -minus, earlier)
                conflict_conditions.append(cnf.disjunction((-plus, neg[v])))
                conflict_conditions.append(cnf.disjunction((-minus, pos[v])))
            conflicts.append(cnf.conjunction(conflict_conditions))

        for p in range(pigeons):
            row = range(p * holes, (p + 1) * holes)
            conflicts.append(cnf.conjunction(neg[v] for v in row))
            for h in range(holes):
                v = p * holes + h
                plus, minus = current[v]
                ands = [cnf.conjunction((neg[q], cnf.less(time[q], time[v]))) for q in row if q != v]
                row_forces = cnf.conjunction(ands)
                col_forces = []
                for q in range(h, variables, holes):
                    if q == v:
                        continue
                    col_forces.append(cnf.conjunction((pos[q], cnf.less(time[q], time[v]))))
                    if q > v:
                        conflicts.append(cnf.conjunction((pos[q], pos[v])))
                cnf.add(-pos[v], minus, row_forces, *learned_support[v])
                cnf.add(-neg[v], plus, *col_forces, *learned_support[v])
        cnf.add(*conflicts)

    # Permuting pigeons preserves the exact search, so sort the first rows.
    first = clauses[0]
    first_rows = [tuple(s for pair in first[i:i+holes] for s in pair)
                  for i in range(0, variables, holes)]
    for earlier, later in zip(first_rows, first_rows[1:]):
        cnf.add(-cnf.less(later, earlier))
    if staircase:
        clauses0 = [
            cnf.conjunction(v if mask >> i & 1 else -v
                            for mask, row in zip(masks, first_rows)
                            for i, v in enumerate(row))
            for masks in sorted(set(staircase_patterns(holes)))
        ]
        cnf.add(*clauses0)
    return clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('holes', type=int)
    parser.add_argument('lines', type=int)
    parser.add_argument('path', type=Path)
    parser.add_argument('--staircase', action='store_true')
    args = parser.parse_args()
    with TemporaryFile(mode='w+', dir=args.path.parent) as staging:
        cnf = CNF(staging)
        variables = encode(cnf, args.holes, args.lines, args.staircase)
        staging.seek(0)
        with args.path.open('w') as out:
            out.write(f'p cnf {cnf.variables} {cnf.clauses}\n')
            for line in staging:
                out.write(line)
    import json
    args.path.with_suffix('.map.json').write_text(json.dumps(variables) + '\n')
    print(cnf.variables, 'variables and', cnf.clauses, 'clauses', flush=True)


if __name__ == '__main__':
    main()
