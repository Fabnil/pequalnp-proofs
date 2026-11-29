"""Find tight six-variable upper bounds using two vanishing gates."""

from collections import defaultdict
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess
import sys

from graft_six_input_gate import evaluate, ORDERS, reduce_witness, restrict_table, transform


WORK = Path('.pnp-local')
TITLE = re.compile(r'table (\d+) \* 2\^32 \+ (\d+)')
BOUND = re.compile(r'HasCircuitSize 5 \(fun \w+ : Fin 5 → Bool => Nat\.testBit (0x[\da-fA-F]+|\d+) .*?\) \w+\)?:?(?: →)? \s*(\d+) ≤ \w+')


def existing_bounds():
    lines = subprocess.run([
        'rg', '-n', '--no-heading', '--glob', 'L_meta_*.lean', r'HasCircuitSize 5 .*Nat\.testBit',
        'pequalnp-proofs/lean/PEqualNP/Outside',
    ], capture_output=True, text=True, check=True).stdout.splitlines()
    result = {}
    for line in lines:
        match = BOUND.search(line)
        if not match:
            continue
        path, location, _ = line.split(':', 2)
        val, lower = int(match[1], 0), int(match[2])
        for order, offsets in ORDERS:
            table = transform(val, offsets)
            if lower > result.get(table, (0,))[0]:
                result[table] = (lower, Path(path).stem, int(location), val, order)
    return result


def relevant_targets(board, bounds):
    targets = defaultdict(lambda: defaultdict(list))
    for row in board['gaps']:
        if not (row.get('offerable') and row.get('kind') == 'prove' and row['title'].startswith('Table 2:')):
            continue
        match = TITLE.search(row['title'])
        if match is None:
            continue
        hi, lo = map(int, match.groups())
        full = hi << 32 | lo
        for pin in range(6):
            masks = [restrict_table(full, pin, x) for x in (0, 1)]
            if masks[0] == masks[1] or any(mask not in bounds for mask in masks):
                continue
            lower = min(bounds[mask][0] for mask in masks)
            if lower < 6:
                continue
            for hold in (0, 1):
                for order, offsets in ORDERS:
                    a, b = [transform(mask, offsets) for mask in masks]
                    keep, change = (a, b) if hold == 0 else (b, a)
                    targets[keep, hold, lower][change].append((row['id'], full, pin, order,
                                                               bounds[masks[0]], bounds[masks[1]]))
    return targets


def expand(gates, output, mode, inserted):
    chosen = {}
    for mask in inserted:
        if not mask:
            continue
        edge = (mask & -mask).bit_length() - 1
        wire = output if edge == 2 * len(gates) else gates[edge // 2][1 + edge % 2]
        assert wire not in chosen
        chosen[wire] = mask
    new = []
    primary = {j: j for j in range(5)}
    forks = {}

    def attach(wire):
        if wire in chosen:
            forks[wire] = 6 + len(new)
            new.append(('and' if mode else 'or', primary[wire], 5))

    def find(wire, edge):
        return forks[wire] if chosen.get(wire, 0) >> edge & 1 else primary[wire]

    for wire in range(5):
        attach(wire)
    for i, (op, a, b) in enumerate(gates):
        primary[i + 5] = 6 + len(new)
        new.append((op, find(a, 2 * i), find(b, 2 * i + 1)))
        attach(5 + i)
    return new, find(output, 2 * len(gates))


def search(board_file, output_file):
    board = json.loads(Path(board_file).read_bytes())
    targets = relevant_targets(board, existing_bounds())
    witnesses = json.loads((WORK / 'runs/accepted-six-input-witnesses.json').read_bytes())
    jobs = []
    case_data = []
    seen = set()
    for witness in witnesses:
        for pin in range(6):
            for bit in (0, 1):
                cofactor = reduce_witness(witness, pin, bit)
                if not cofactor or cofactor in seen:
                    continue
                seen.add(cofactor)
                mask, gates, output = cofactor
                for mode in (0, 1):
                    choices = targets.get((mask, mode, len(gates)))
                    if not choices:
                        continue
                    case_id = len(case_data)
                    case_data.append((gates, output, mode, choices, witness['donor']))
                    jobs.append(f'{case_id} {len(gates)} {output} {1-mode} {len(choices)}\n')
                    jobs.extend(f'{int(op == "or")} {a} {b}\n' for op, a, b in gates)
                    jobs.append(' '.join(map(str, choices)) + '\n')
    print('Target cofactors', len(targets), 'circuit cases', len(case_data), flush=True)
    log = subprocess.run([str(WORK / 'tmp/graft_two_gates')], input=''.join(jobs),
                         capture_output=True, text=True, check=True).stdout
    result = {}
    inputs = [sum(1 << x for x in range(64) if x >> j & 1) for j in range(6)]
    for line in log.splitlines():
        case, hit, one, two = map(int, line.split())
        gates, output, mode, choices, donor = case_data[case]
        source, output = expand(gates, output, mode, (one, two))
        for unit, full, pin, order, lower0, lower1 in choices[hit]:
            other = [j for j in range(6) if j != pin]
            remap = [other[i] for i in order] + [pin]
            index = lambda j: remap[j] if j < 6 else j
            circuit = [(op, index(a), index(b)) for op, a, b in source]
            exit_wire = index(output)
            assert evaluate(circuit, exit_wire, inputs) == full
            if unit not in result or len(circuit) < len(result[unit]['circuit']):
                result[unit] = dict(id=unit, table=full, pin=pin, circuit=circuit, output=exit_wire,
                                    lower0=lower0, lower1=lower1, donor=donor)
    Path(output_file).write_text(json.dumps(list(result.values()), indent=2) + '\n')
    print('Exact candidates', [(r['id'], len(r['circuit'])) for r in result.values()], flush=True)


if __name__ == '__main__':
    search(*sys.argv[1:])
