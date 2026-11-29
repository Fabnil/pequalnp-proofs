"""Try every one-gate replacement in accepted circuits and verify any short witness."""

import argparse
from itertools import permutations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryFile

from graft_six_input_gate import evaluate
from mutate_six_input_witness import live_circuit
from short_six_input_targets import INPUTS, WORK


def search(plans, output, donor_index, target_cap):
    targets = json.loads(plans.read_bytes())
    donors = [r for r in json.loads(donor_index.read_bytes())
              if len(r['circuit']) <= 16]
    caps = [target_cap if target_cap is not None else target['binary'] + 2 for target in targets]
    with TemporaryFile(mode='w+', dir=WORK / 'tmp') as jobs:
        jobs.write(f'{len(targets)} {len(donors)}\n')
        for target, cap in zip(targets, caps):
            jobs.write(f"{target['table']} {cap}\n")
        for donor in donors:
            circuit = donor['circuit']
            jobs.write(f"{len(circuit)} {donor['output']}\n")
            for op, a, b in circuit:
                jobs.write(f'{int(op == "or")} {a} {b}\n')
        jobs.seek(0)
        response = subprocess.run([str(WORK / 'tmp/mutate_six_input_circuits')],
                                  stdin=jobs, text=True, capture_output=True, check=True)
    orders = list(permutations(range(6)))
    hits = []
    for line in response.stdout.splitlines():
        i, j, changed, use_or, a, b, order, dual, size = map(int, line.split())
        target, donor = targets[i], donors[j]
        circuit = donor['circuit'][:]
        circuit[changed] = ('or' if use_or else 'and', a, b)
        inverse = [orders[order].index(i) for i in range(6)]

        def remap(wire):
            return inverse[wire] if wire < 6 else wire

        remapped = []
        for op, left, right in circuit:
            if dual:
                op = 'or' if op == 'and' else 'and'
            remapped.append((op, remap(left), remap(right)))
        remapped, root = live_circuit(remapped, remap(donor['output']))
        assert len(remapped) == size <= caps[i]
        assert evaluate(remapped, root, INPUTS) == target['table']
        hits.append(dict(target, circuit=remapped, output=root, donor=donor['donor']))
        print(target['id'], size, donor['donor'], flush=True)
    output.write_text(json.dumps(hits, indent=2) + '\n')
    print('Targets', len(targets), 'donors', len(donors), 'hits', len(hits))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plans', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--donor-index', type=Path, default=WORK / 'runs/accepted-six-input-witnesses.json')
    parser.add_argument('--target-cap', type=int)
    args = parser.parse_args()
    search(args.plans, args.output, args.donor_index, args.target_cap)
