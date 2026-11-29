"""Necessary SAT constraints for a 20-clause reverse unit propagation run."""

from itertools import combinations, permutations
import json
from pathlib import Path
import random
import subprocess
import sys
import time

SOURCE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(SOURCE / 'research'))
from rup_search import bits, negated, pigeonhole, propagate


HERE = Path(__file__).resolve().parent
SOLVER = SOURCE / '.pnp-local/lean-4.36.0-darwin_aarch64/bin/cadical'
HOLES = 5
PIGEONS = 6
WIDTH = 2 * PIGEONS * HOLES
BEFORE_EMPTY = 19
FULL = (1 << WIDTH) - 1
BASE = pigeonhole(HOLES)
POSITIVE = sum(1 << i for i in range(0, WIDTH, 2))
ROW = tuple(((1 << (2 * HOLES)) - 1) << (2 * p * HOLES) for p in range(PIGEONS))


def single_match(p, h):
    chosen = 1 << (2 * (p * HOLES + h))
    for q in range(PIGEONS):
        for k in range(HOLES):
            if (q == p or k == h) and (q, k) != (p, h):
                chosen |= 1 << (2 * (q * HOLES + k) + 1)
    return chosen


MATCH_COLUMNS = {2 * (p * HOLES + h): single_match(p, h)
                 for p in range(PIGEONS) for h in range(HOLES)}


def matching_frames(size):
    for assigned_pigeons in combinations(range(PIGEONS), size):
        for assigned_holes in permutations(range(HOLES), size):
            matching = dict(zip(assigned_pigeons, assigned_holes))
            assigned = 0
            for p in range(PIGEONS):
                for h in range(HOLES):
                    if p in matching or h in assigned_holes:
                        literal = 2 * (p * HOLES + h) + (matching.get(p) != h)
                        assigned |= 1 << literal
            yield assigned


def permute_frame(frame, rng):
    rows = rng.sample(range(PIGEONS), PIGEONS)
    cols = rng.sample(range(HOLES), HOLES)
    result = 0
    for lit in bits(frame):
        p, h = divmod(lit // 2, HOLES)
        result |= 1 << (2 * (rows[p] * HOLES + cols[h]) + lit % 2)
    return result


def stable_for_base(frame):
    if frame & negated(frame):
        return False
    return all(c & frame or (c & ~negated(frame)).bit_count() >= 2 for c in BASE)


def accepts(frame, clauses):
    false = negated(frame)
    unknown = FULL ^ (frame | false)
    for clause in clauses:
        if clause & frame:
            continue
        surviving = (clause & unknown).bit_count()
        if surviving < 2:
            return surviving == 1
    return False


class CNF:
    def __init__(self, output):
        self.output = output
        self.last = 0
        self.count = 0
        self.output.write('p cnf 0000000000 0000000000\n')
        self.top = self.fresh()
        self.add(self.top, simplify=False)

    def fresh(self):
        self.last += 1
        return self.last

    def add(self, *lits, simplify=True):
        if simplify:
            if self.top in lits:
                return
            lits = [x for x in lits if x != -self.top]
        self.output.write(' '.join(map(str, lits)) + ' 0\n')
        self.count += 1

    def close(self):
        self.output.seek(0)
        self.output.write(f'p cnf {self.last:010d} {self.count:010d}\n')


def encode(frames, path, compact=False, unit_symmetry=False):
    with path.open('w') as f:
        cnf = CNF(f)
        clauses = [[cnf.fresh() for _ in range(WIDTH)] for _ in range(BEFORE_EMPTY)]
        for clause in clauses:
            cnf.add(*clause)
        if unit_symmetry:
            has_reference_unit = []
            for clause in clauses:
                for selected in [0, 1]:
                    switch = cnf.fresh()
                    has_reference_unit.append(switch)
                    cnf.add(-switch, clause[selected])
                    for i, lit in enumerate(clause):
                        if i != selected:
                            cnf.add(-switch, -lit)
            cnf.add(*has_reference_unit)

        def disjunction(literals):
            if not literals:
                return -cnf.top
            if len(literals) == 1:
                return literals[0]
            out = cnf.fresh()
            for lit in literals:
                cnf.add(-lit, out)
            cnf.add(-out, *literals)
            return out

        cached = {}
        matched = {}

        def open_count(clause_id, unknown):
            key = clause_id, unknown
            if key in cached:
                return cached[key]
            clause = clauses[clause_id]
            opened = [clause[i] for i in bits(unknown)]
            if len(opened) <= 1:
                return (opened[0] if opened else -cnf.top), -cnf.top
            if compact:
                row = next(mask & unknown for mask in ROW if mask & unknown)
                if row == unknown:
                    row = unknown & -unknown
                left, left_two = open_count(clause_id, row)
                right, right_two = open_count(clause_id, unknown ^ row)
                any_open = disjunction([left, right])
                two = cnf.fresh()
                cnf.add(-left_two, two)
                cnf.add(-right_two, two)
                cnf.add(-left, -right, two)
                cached[key] = any_open, two
                return any_open, two
            prior = opened[0]
            two = cnf.fresh()
            for new in opened[1:]:
                merged = cnf.fresh()
                cnf.add(-prior, merged)
                cnf.add(-new, merged)
                cnf.add(prior, new, -merged)
                # Only the implication from two open literals to this flag
                # is needed, since the transition demands its negation.
                cnf.add(-prior, -new, two)
                prior = merged
            cached[key] = prior, two
            return prior, two

        for frame in frames:
            assert stable_for_base(frame)
            truth = list(bits(frame))
            unknown = FULL ^ (frame | negated(frame))
            selected = list(bits(frame & POSITIVE))
            union = 0
            for bit in selected:
                union |= MATCH_COLUMNS[bit]
            blocked = [-cnf.top, *(cnf.fresh() for _ in range(BEFORE_EMPTY - 1)), cnf.top]
            for t, clause in enumerate(clauses):
                before, after = blocked[t], blocked[t + 1]
                any_open, two_open = open_count(t, unknown)
                satisfied = [clause[i] for i in truth]
                if compact:
                    if union == frame:
                        row_flags = []
                        for bit in selected:
                            key = t, bit
                            if key not in matched:
                                matched[key] = disjunction([clause[i] for i in bits(MATCH_COLUMNS[bit])])
                            row_flags.append(matched[key])
                        satisfied = [disjunction(row_flags)]
                    else:
                        satisfied = [disjunction(satisfied)]
                # A frame cannot cease to be blocked. Before blocking, a
                # clause with no satisfied or open literal would be dead.
                cnf.add(-before, after)
                cnf.add(before, any_open, *satisfied)
                # The transition from unblocked to blocked is allowed only
                # when the clause is unit.
                cnf.add(before, -after, any_open)
                cnf.add(before, -after, -two_open)
                for lit in satisfied:
                    cnf.add(before, -after, -lit)
        cnf.close()
        return clauses, cnf.last, cnf.count


def up_counterexample(clauses):
    db = list(BASE)
    checked = []
    for i, clause in enumerate([*clauses, 0]):
        if clause & negated(clause):
            # Such a clause can be dropped without reportability loss. A
            # consistent frame already makes it stable.
            continue
        assigned, conflict = propagate(db, negated(clause), [])
        if conflict is None:
            assert stable_for_base(assigned), (i, assigned)
            assert not accepts(assigned, clauses), (i, assigned)
            return i, assigned, checked
        db.append(clause)
        checked.append(clause)
    return None, None, checked


def solve(frames, tag, seconds, compact=False, unit_symmetry=False):
    path = HERE / f'{tag}.cnf'
    labels, variables, constraints = encode(frames, path, compact=compact, unit_symmetry=unit_symmetry)
    start = time.monotonic()
    out = subprocess.run([str(SOLVER), '-t', str(seconds), str(path)], capture_output=True,
                         text=True, timeout=seconds + 5, check=False)
    (HERE / f'{tag}.log').write_text(out.stdout + out.stderr)
    print(tag, 'frames', len(frames), 'vars', variables, 'clauses', constraints,
          'solver rc', out.returncode, 's', round(time.monotonic() - start, 3), flush=True)
    if out.returncode == 20:
        (HERE / f'{tag}.frames.json').write_text(json.dumps(frames) + '\n')
        return 'unsat', []
    if out.returncode != 10:
        return 'unknown', []
    chosen = {int(word) for line in out.stdout.splitlines() if line.startswith('v ')
              for word in line.split()[1:] if int(word) > 0}
    result = [sum(1 << i for i, v in enumerate(row) if v in chosen) for row in labels]
    assert all(result) and all(accepts(frame, result) for frame in frames)
    if unit_symmetry:
        assert 1 in result or 2 in result
    return 'sat', result


def main(mode, rounds, seconds):
    families = [list(matching_frames(i)) for i in range(4)]
    all_frames = [f for family in families for f in family]
    assert len(all_frames) == len(set(all_frames)) == 1531
    assert all(stable_for_base(x) for x in all_frames)
    rng = random.Random(9471)
    compact = mode.startswith('compact')
    full = mode in ('all', 'compact')
    frames = all_frames if full else [
        *families[0], *families[1], *rng.sample(families[2], 18), *rng.sample(families[3], 40),
    ]
    for step in range(rounds):
        tag = f'{mode}-{step:02}'
        status, clauses = solve(frames, tag, seconds, compact=compact, unit_symmetry=compact)
        if status != 'sat':
            return
        missing = [frame for frame in all_frames if not accepts(frame, clauses)]
        invalid, counterexample, actual = up_counterexample(clauses)
        result = dict(steps=clauses + [0], verified_up_prefix=actual,
                      first_invalid=invalid, counterexample=counterexample,
                      missing_matching_frames=len(missing), frames_used=len(frames))
        (HERE / f'{tag}.model.json').write_text(json.dumps(result, indent=2) + '\n')
        print(tag, 'accepts', len(all_frames) - len(missing), '/', len(all_frames),
              'first invalid step', invalid, flush=True)
        if invalid is None:
            return
        if full:
            return
        frames = list(dict.fromkeys([*frames, *rng.sample(missing, min(len(missing), 32)),
                                     counterexample, *(permute_frame(counterexample, rng) for _ in range(8))]))


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
