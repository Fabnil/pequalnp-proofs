"""Try deleting a gate and changing one operand in a known monotone circuit."""

import argparse
import json
from pathlib import Path

from graft_six_input_gate import evaluate
from mutate_six_input_witness import live_circuit
from short_six_input_targets import INPUTS


def shorten(row):
    gates, output = live_circuit(row['circuit'], row['output'])
    target = row['table']
    limit = row['binary'] + 1
    if len(gates) <= limit:
        return gates, output
    removed_gate_variants = []
    for removed in range(6, 6 + len(gates)):
        for replacement in range(removed):
            changed = []
            for op, left, right in gates:
                if left == removed:
                    left = replacement
                if right == removed:
                    right = replacement
                changed.append((op, left, right))
            out = replacement if output == removed else output
            short, out = live_circuit(changed, out)
            if evaluate(short, out, INPUTS) == target:
                return short, out
            removed_gate_variants.append((tuple(short), out))
    for short, out in set(removed_gate_variants):
        for i, (op, left, right) in enumerate(short):
            moves = [('or' if op == 'and' else 'and', left, right)]
            for wire in range(i + 6):
                if wire != left:
                    moves.append((op, wire, right))
                if wire != right:
                    moves.append((op, left, wire))
            for gate in moves:
                changed = (*short[:i], gate, *short[i + 1:])
                if evaluate(changed, out, INPUTS) == target:
                    return live_circuit(changed, out)
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('board', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    active = {r['id'] for r in json.loads(args.board.read_bytes())['gaps']
              if r['offerable'] and not r['held']}
    rows = [r for r in json.loads(args.input.read_bytes()) if r['id'] in active]
    results = []
    for row in rows:
        answer = shorten(row)
        if answer is None:
            continue
        gates, output = answer
        assert len(gates) <= row['binary'] + 1 and evaluate(gates, output, INPUTS) == row['table']
        results.append(dict(row, circuit=gates, output=output))
        print(row['id'], len(gates), flush=True)
    args.output.write_text(json.dumps(results, indent=2) + '\n')
    print('Shortened', len(results), 'of', len(rows), 'circuits')
