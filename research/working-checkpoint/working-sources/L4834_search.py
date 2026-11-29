from itertools import combinations, product
import json
from pathlib import Path
import random
import re
import subprocess
import sys
import time


WORK = Path(__file__).parent
DIGEST = re.compile(r'\(\((\d+) : ℕ\), \((\d+) : ℕ\)\)')
INPUTS = 11
LIMIT = 18
rng = random.Random(4834)


def tests():
    data = json.loads((WORK / 'row-L4834.json').read_bytes())
    graph = [tuple(map(int, pair)) for pair in DIGEST.findall(data['gaps'][0]['statement'])]
    assert len(graph) == 16
    for omit in range(4):
        edges = [(u, v) for u, v in graph if omit not in (u, v)]
        positive = [1 << u | 1 << v for u, v in edges]
        free = ((1 << INPUTS) - 1) ^ (1 << omit)
        negative = {s for s in range(1 << INPUTS) if not s & ~free
                    and all(s & e != e for e in positive)}
        maximal = [s for s in sorted(negative) if not any(
            s | (1 << i) in negative for i in range(INPUTS) if (free & ~s) >> i & 1)]
        masks = positive + maximal
        columns = [sum(1 << test for test, row in enumerate(masks) if row >> w & 1)
                   for w in range(INPUTS)]
        yield omit, edges, columns, (1 << len(edges)) - 1, len(masks), negative


def star_layouts(edges):
    vertices = sorted({v for e in edges for v in e})
    for cover in combinations(vertices, 6):
        choices = [tuple(v for v in e if v in cover) for e in edges]
        if not all(choices):
            continue
        for centers in product(*choices):
            groups = {v: [] for v in cover}
            for (a, b), c in zip(edges, centers):
                groups[c].append(b if a == c else a)
            assert all(groups.values())
            yield tuple((v, tuple(n)) for v, n in groups.items())


def build_stars(stars):
    gates = []

    def emit(op, a, b):
        gates.append((op, a, b))
        return INPUTS + len(gates) - 1

    for v, ns in stars:
        leaves = list(ns)
        rng.shuffle(leaves)
        while len(leaves) > 1:
            pair = leaves.pop(), leaves.pop()
            leaves.insert(rng.randrange(len(leaves) + 1), emit('or', *pair))
        emit('and', v, leaves[0])
    return gates


def evaluate(gates, columns):
    values = columns[:]
    for op, a, b in gates:
        assert a < len(values) and b < len(values)
        values.append(values[a] | values[b] if op == 'or' else values[a] & values[b])
    return values


def suffix(prefix, columns, target, width, milliseconds):
    amount = LIMIT - len(prefix)
    initial = evaluate(prefix, columns)
    initial_count = len(initial)
    index_width = (INPUTS + LIMIT).bit_length()
    bv = lambda v: f'(_ bv{v} {width})'
    index = lambda v: f'(_ bv{v} {index_width})'
    output = ['(set-logic QF_BV)', f'(set-option :timeout {milliseconds})',
              '(set-option :sat.random_seed 4834)']
    values = [bv(v) for v in initial]
    query = []
    uses = [[] for _ in range(amount)]

    for j in range(amount):
        a, b, op, w = f'a{j}', f'b{j}', f'o{j}', f'w{j}'
        aw, bw = f'la{j}', f'lb{j}'
        query.extend([a, b, op])
        for key in [a, b]:
            output.append(f'(declare-fun {key} () (_ BitVec {index_width}))')
        for key in [aw, bw, w]:
            output.append(f'(declare-fun {key} () (_ BitVec {width}))')
        output.append(f'(declare-fun {op} () Bool)')
        output.append(f'(assert (and (bvult {a} {b}) (bvult {b} {index(len(values))})))')
        for i, value in enumerate(values):
            output.append(f'(assert (=> (= {a} {index(i)}) (= {aw} {value})))')
            output.append(f'(assert (=> (= {b} {index(i)}) (= {bw} {value})))')
            if i >= initial_count:
                uses[i - initial_count].append(f'(or (= {a} {index(i)}) (= {b} {index(i)}))')
        output.append(f'(assert (= {w} (ite {op} (bvor {aw} {bw}) (bvand {aw} {bw}))))')
        output.append(f'(assert (not (= (bvand {w} {bv(target)}) {bv(0)})))')
        for v in values:
            output.append(f'(assert (not (= {w} {v})))')
        if j:
            prev = values[-1]
            last = index(len(values) - 1)
            output.append(f'(assert (or (= {a} {last}) (= {b} {last}) (bvult {prev} {w})))')
        values.append(w)

    for readers in uses[:-1]:
        output.append(f'(assert (or {" ".join(readers)}))')
    output.extend([f'(assert (= {values[-1]} {bv(target)}))', '(check-sat)',
                   f'(get-value ({" ".join(query)}))'])
    result = subprocess.run(['/usr/bin/nice', '-n', '8', '/opt/homebrew/bin/z3', '-in', '-memory:550'],
                            input='\n'.join(output), text=True, capture_output=True,
                            timeout=milliseconds / 1000 + 7)
    status = result.stdout.splitlines()[0] if result.stdout else result.stderr.strip()
    if status != 'sat':
        return status, None
    assignments = dict(re.findall(r'\(([abo]\d+) (true|false|#b[01]+|#x[0-9a-fA-F]+)\)', result.stdout))

    def decoded(key):
        value = assignments[key]
        return int(value[2:], 2 if value[1] == 'b' else 16)

    return status, prefix + [('or' if assignments[f'o{j}'] == 'true' else 'and',
                              decoded(f'a{j}'), decoded(f'b{j}')) for j in range(amount)]


def main():
    budget_seconds = int(sys.argv[1]) if len(sys.argv) > 1 else 55
    deadline = time.monotonic() + budget_seconds
    records = list(tests())
    proposals = []
    for _, edges, _, _, _, _ in records:
        options = list(star_layouts(edges))
        rng.shuffle(options)
        proposals.append(options)
    logs = []
    for round_number in range(max(map(len, proposals))):
        for item, options in zip(records, proposals):
            if round_number >= len(options):
                continue
            remaining = deadline - time.monotonic()
            if remaining < 1:
                (WORK / 'L4834-prefix-log.json').write_text(json.dumps(logs, indent=2) + '\n')
                print('Finished', len(logs), 'partial layouts')
                return
            omit, edges, columns, target, width, negative = item
            layout = list(options[round_number])
            rng.shuffle(layout)
            count = 4 if round_number % 3 else 3
            fixed = build_stars(layout[:count])
            status, gates = suffix(fixed, columns, target, width, min(2500, int(1000*remaining)))
            logs.append([omit, count, len(fixed), status])
            print(omit, count, len(fixed), status, flush=True)
            if gates is None:
                continue
            assert len(gates) <= LIMIT and evaluate(gates, columns)[-1] == target
            for mask in range(1 << INPUTS):
                if not mask >> omit & 1:
                    out = evaluate(gates, [mask >> bit & 1 for bit in range(INPUTS)])[-1]
                    assert bool(out) == (mask not in negative)
            data = {'omitted': omit, 'gates': gates, 'output': INPUTS + len(gates) - 1}
            (WORK / 'L4834-witness.json').write_text(json.dumps(data, indent=2) + '\n')
            print('VERIFIED', json.dumps(data))
            return


if __name__ == '__main__':
    main()
