"""Search the live six-input cards among one-gate changes of accepted circuits."""

from collections import defaultdict
from itertools import combinations, permutations
import json
from pathlib import Path
import sys

from graft_six_input_gate import evaluate, restrict_table, transform
from graft_two_gates import existing_bounds, TITLE, WORK


def live_circuit(gates, output):
    live = set()
    pending = [output]
    while pending:
        wire = pending.pop()
        if wire < 6 or wire in live:
            continue
        live.add(wire)
        pending.extend(gates[wire - 6][1:])
    renumber = {i: i for i in range(6)}
    result = []
    for v in sorted(live):
        op, a, b = gates[v - 6]
        renumber[v] = len(result) + 6
        result.append((op, renumber[a], renumber[b]))
    return result, renumber[output]


def candidates(board, bounds):
    moves = [(order, [sum((x >> j & 1) << order[j] for j in range(6)) for x in range(64)])
             for order in permutations(range(6))]
    results = defaultdict(list)
    for row in board['gaps']:
        if not (row.get('offerable') and row.get('kind') == 'prove' and row['title'].startswith('Table 2:')):
            continue
        m = TITLE.search(row['title'])
        if m is None:
            continue
        high, low = map(int, m.groups())
        table = high << 32 | low
        cofactor = []
        for pin in range(6):
            left, right = (restrict_table(table, pin, bit) for bit in (0, 1))
            if left == right:
                continue
            for bit, cut in enumerate((left, right)):
                proof = bounds.get(cut)
                if proof:
                    cofactor.append((proof[0] + 1, pin, bit, proof))
        if not cofactor:
            continue
        best = max(cofactor)
        if best[0] < 7:
            continue
        for order, offsets in moves:
            value = transform(table, offsets)
            results[value].append((row['id'], table, best, order))
    return results


def search(board_path, out_path):
    board = json.loads(Path(board_path).read_bytes())
    targets = candidates(board, existing_bounds())
    print('Relevant tables up to relabeling', len(targets), flush=True)
    witnesses = json.loads((WORK / 'runs/accepted-six-input-witnesses.json').read_bytes())
    inputs = [sum(1 << x for x in range(64) if x >> j & 1) for j in range(6)]
    answers = {}
    for source in witnesses:
        gates = [tuple(g) for g in source['circuit']][:max(0, source['output'] - 5)]
        out = source['output']
        if not gates:
            continue
        values = inputs[:]
        for op, a, b in gates:
            values.append(values[a] | values[b] if op == 'or' else values[a] & values[b])
        for i in range(len(gates)):
            j = i + 6
            initial = values[:j]
            tried = {values[j]}
            for a, b in combinations(range(j), 2):
                for op, v in (('and', initial[a] & initial[b]), ('or', initial[a] | initial[b])):
                    if v in tried:
                        continue
                    tried.add(v)
                    value = evaluate(gates[i + 1:], out, [*initial, v])
                    matching = targets.get(value)
                    if not matching:
                        continue
                    short, output = live_circuit([*gates[:i], (op, a, b), *gates[i + 1:]], out)
                    for unit, table, (bound, pin, bit, justification), order in matching:
                        if len(short) > bound or unit in answers:
                            continue
                        remap = lambda w: order[w] if w < 6 else w
                        circuit = [(op, remap(a), remap(b)) for op, a, b in short]
                        mapped_output = remap(output)
                        assert evaluate(circuit, mapped_output, inputs) == table
                        answers[unit] = dict(id=unit, table=table, circuit=circuit, output=mapped_output,
                                             pin=pin, value=bit, proof=justification, source=source['donor'])
                        print('Exact candidate', unit, len(short), justification[1], source['donor'], flush=True)
    Path(out_path).write_text(json.dumps(list(answers.values()), indent=2) + '\n')
    print('Found', len(answers), flush=True)


if __name__ == '__main__':
    search(*sys.argv[1:])
