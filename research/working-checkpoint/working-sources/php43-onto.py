"""Find shared ordinary resolution prefixes proving all three holes are occupied."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess


VARIABLES = 9
INPUT_MASK = (1 << VARIABLES) - 1


def facts():
    row_axioms = [7 << (3 * i) for i in range(3)]
    hole_axioms = [(1 << (VARIABLES + 3 * i + h)) | (1 << (VARIABLES + 3 * j + h))
                   for h in range(3) for i, j in combinations(range(3), 2)]
    goals = [sum(1 << (3 * i + h) for i in range(3)) for h in range(3)]
    return row_axioms + hole_axioms, goals


def literals(clause):
    while clause:
        bit = clause & -clause
        clause ^= bit
        yield bit.bit_length() - 1


def derive(axioms, max_width, max_negative):
    clauses = list(axioms)
    known = set(clauses)
    occurrences = [[] for _ in range(2 * VARIABLES)]
    derivations = defaultdict(set)
    axiom_set = set(axioms)
    for clause in clauses:
        for sign in literals(clause):
            var = sign % VARIABLES
            opposite = sign + VARIABLES if sign < VARIABLES else var
            for parent in occurrences[opposite]:
                res = (clause ^ (1 << sign)) | (parent ^ (1 << opposite))
                positive = res & INPUT_MASK
                negative = res >> VARIABLES
                if positive & negative or bin(res).count('1') > max_width:
                    continue
                if res not in axiom_set and bin(negative).count('1') > max_negative:
                    continue
                if res not in axiom_set:
                    pair = (parent, clause) if sign < VARIABLES else (clause, parent)
                    derivations[res].add((*pair, var))
                if res not in known:
                    known.add(res)
                    clauses.append(res)
        for sign in literals(clause):
            occurrences[sign].append(clause)
    return derivations


def feasible_premises(axioms, goals, derivations):
    pending = list(goals)
    included = set(goals)
    axiom_set = set(axioms)
    for c in pending:
        for neg, pos, _ in derivations[c]:
            for parent in (neg, pos):
                if parent not in axiom_set and parent not in included:
                    pending.append(parent)
                    included.add(parent)
    depth = dict.fromkeys(axioms, 0)
    remaining = set(included)
    level = 1
    while remaining:
        ready = {c for c in remaining if any(p in depth and q in depth for p, q, _ in derivations[c])}
        assert ready, 'Expected a derivation for every enumerated clause'
        depth.update(dict.fromkeys(ready, level))
        remaining -= ready
        level += 1
    return sorted(included), depth


def solve(axioms, goals, derivations, proposed, depth, budget, timeout, use_sat):
    width = (budget + 1).bit_length()
    axiom_set = set(axioms)
    expr = ['(set-logic ALL)', f'(set-option :timeout {1000 * timeout})']
    for clause in proposed:
        expr.extend([f'(declare-const s{clause} Bool)', f'(declare-const r{clause} (_ BitVec {width}))'])
        expr.append(f'(assert (=> s{clause} (and (bvule (_ bv{depth[clause]} {width}) r{clause})'
                    f' (bvule r{clause} (_ bv{budget} {width})))))')
    for clause in proposed:
        choices = []
        for negative, positive, _ in sorted(derivations[clause]):
            parents = [f's{p} (bvult r{p} r{clause})' for p in (negative, positive) if p not in axiom_set]
            choices.append(f"(and {' '.join(parents)})" if parents else 'true')
        expr.append(f"(assert (=> s{clause} (or {' '.join(choices)})))")
    expr.extend(f'(assert s{goal})' for goal in goals)
    # The first inference resolves a pigeon axiom against a collision clause.
    # Permuting the three pigeons and holes fixes its pivot and two pigeons.
    first = 6 | (1 << (VARIABLES + 3))
    expr.extend([f'(assert s{first})', f'(assert (= r{first} (_ bv1 {width})))',
                 f'(assert (bvule r{goals[1]} r{goals[2]}))'])
    expr.append(f"(assert ((_ at-most {budget}) {' '.join(f's{c}' for c in proposed)}))")
    expr.append('(check-sat-using (then simplify bit-blast sat))' if use_sat else '(check-sat)')
    expr.append(f"(get-value ({' '.join(f's{c} r{c}' for c in proposed)}))")
    process = subprocess.run(['/usr/bin/nice', '-n', '10', '/opt/homebrew/bin/z3', '-in', '-memory:900'],
                             input='\n'.join(expr), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             encoding='utf-8', timeout=timeout + 10)
    if not process.stdout:
        raise RuntimeError(process.stderr[:1000])
    status = process.stdout.splitlines()[0]
    print(status, flush=True)
    if status != 'sat':
        return None
    selected = set(map(int, re.findall(r'\(s(\d+) true\)', process.stdout)))
    ranks = {int(cl): int(num[2:], 16 if num[1] == 'x' else 2)
             for cl, num in re.findall(r'\(r(\d+) (#[xb][0-9a-f]+)\)', process.stdout)}
    index = {c: i for i, c in enumerate(axioms)}
    trace = [(c, -1, -1, -1) for c in axioms]
    for c in sorted(selected, key=ranks.__getitem__):
        neg, pos, pivot = next((p, q, v) for p, q, v in sorted(derivations[c]) if p in index and q in index)
        index[c] = len(trace)
        trace.append((c, index[neg], index[pos], pivot))
    assert all(c in index for c in goals) and len(trace) <= budget + len(axioms)
    return trace


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--width', type=int, default=4)
    parser.add_argument('--negative', type=int, default=1)
    parser.add_argument('--budget', type=int, default=21)
    parser.add_argument('--seconds', type=int, default=110)
    parser.add_argument('--sat', action='store_true')
    args = parser.parse_args()
    axioms, goals = facts()
    derivations = derive(axioms, args.width, args.negative)
    proposed, depth = feasible_premises(axioms, goals, derivations)
    print(f'{len(proposed)} clauses, {sum(len(derivations[c]) for c in proposed)} resolutions', flush=True)
    print(f'Goal depths {[depth[g] for g in goals]}', flush=True)
    trace = solve(axioms, goals, derivations, proposed, depth, args.budget, args.seconds, args.sat)
    if trace is not None:
        args.output.write_text(json.dumps(dict(trace=trace, goals=goals), indent=2) + '\n')
        print(f'{len(trace) - len(axioms)} derived lines for the three coverage clauses', flush=True)


if __name__ == '__main__':
    main()
