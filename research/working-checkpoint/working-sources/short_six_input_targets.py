"""Match numerical binary-gate lower bounds with monotone circuits on Desk tables."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

import find_graph_binary_bounds as binary
from graft_six_input_gate import evaluate


WORK = Path('.pnp-local')
TITLE = re.compile(r'^Table 2:.*?table (\d+) \* 2\^32 \+ (\d+)')
INPUTS = [sum(1 << x for x in range(64) if x >> j & 1) for j in range(6)]
COSTS = WORK / 'runs/five-input-free-not-cache.json'


def dual(table):
    return int(f'{table:032b}'[::-1], 2) ^ (2 ** 32 - 1)


def minimal_terms(table):
    positive = {x for x in range(64) if table >> x & 1}
    if not positive or 0 in positive:
        return None
    if any(x | (1 << i) not in positive for i in range(6) for x in positive):
        return None
    return tuple(x for x in sorted(positive) if all(
        x ^ (1 << i) not in positive for i in range(6) if x >> i & 1))


def target_tables(path):
    board = json.loads(path.read_bytes())
    for row in board['gaps']:
        if not row.get('offerable') or row.get('kind') != 'prove':
            continue
        match = TITLE.match(row.get('title', ''))
        if match is None or not re.fullmatch(r'L-meta-[0-9]+', row['id']):
            continue
        high, low = map(int, match.groups())
        if not (0 <= high < 2 ** 32 and 0 <= low < 2 ** 32):
            continue
        table = high << 32 | low
        terms = minimal_terms(table)
        if terms and len(binary.symbols(terms)) == 6:
            yield row['id'], table, terms


def costs(targets):
    needed = set().union(*(binary.needed(terms) for _, _, terms in targets))
    reduced = {t: min(t, dual(t)) for t in needed}
    known = {int(t): int(n) for t, n in json.loads(COSTS.read_bytes()).items()} if COSTS.is_file() else {}
    unknown = sorted(set(reduced.values()) - set(known))
    print('Distinct terminal functions', len(needed), 'to compute', len(unknown), flush=True)
    if unknown:
        results = subprocess.run([str(WORK / 'tmp/five_input_binary_cost')],
                                 input=''.join(f'{val}\n' for val in unknown),
                                 text=True, capture_output=True, check=True).stdout.splitlines()
        for row in results:
            t, n, *_ = row.split()
            known[int(t)] = int(n)
        assert all(t in known for t in unknown)
        COSTS.write_text(json.dumps(known, sort_keys=True) + '\n')
    return {t: known[reduced[t]] for t in needed}


def plan(board, output):
    roots = list(target_tables(board))
    binary.core_width = 5
    binary.costs = costs(roots)
    results = []
    for unit, table, terms in roots:
        bound, work, proof = binary.lower(terms)
        results.append(dict(id=unit, table=table, terms=terms,
                            binary=bound, work=work, proof=proof))
    results.sort(key=lambda row: (-row['binary'], row['work'], row['id']))
    output.write_text(json.dumps(results) + '\n')
    print('Available gate bounds', dict(Counter(row['binary'] for row in results)), flush=True)


def search(plan_path, out_path, milliseconds, limit, mode):
    records = json.loads(plan_path.read_bytes())
    records = [row for row in records if row['binary'] < 12][:limit]
    rows = {row['table']: row for row in records}
    hits = []
    stats = Counter()
    from tempfile import TemporaryFile
    with TemporaryFile(mode='w+', dir=WORK / 'tmp') as jobs:
        for row in records:
            jobs.write(f'{row["table"]} {row["binary"] + 1} {milliseconds}\n')
        jobs.seek(0)
        command = [str(WORK / 'tmp/six_input_monotone_search')]
        if mode:
            command.append(mode)
        with subprocess.Popen(command,
                              stdin=jobs, stdout=subprocess.PIPE, text=True) as child:
            for answer in child.stdout:
                table, status, *details = answer.split()
                stats[status] += 1
                if status == 'witness':
                    count, _nodes = map(int, details[:2])
                    gates = [(op, int(a), int(b)) for op, a, b in
                             zip(details[2::3], details[3::3], details[4::3])]
                    row = rows[int(table)]
                    out = 5 + count
                    assert len(gates) == count and count <= row['binary'] + 1
                    assert evaluate(gates, out, INPUTS) == int(table)
                    hits.append(dict(row, circuit=gates, output=out))
                    out_path.write_text(json.dumps(hits, indent=2) + '\n')
                    print('Exact candidate', row['id'], 'binary lower', row['binary'], 'witness', count, flush=True)
            code = child.wait()
            if code:
                raise SystemExit(code)
    if not hits:
        out_path.write_text('[]\n')
    print('Search outcomes', dict(stats), flush=True)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=('plan', 'search'))
    cli.add_argument('input', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--milliseconds', type=int, default=200)
    cli.add_argument('--limit', type=int, default=100)
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument('--ranked', action='store_const', dest='search_mode', const='ranked')
    modes.add_argument('--prefixes', action='store_const', dest='search_mode', const='prefixes')
    modes.add_argument('--symmetric', action='store_const', dest='search_mode', const='symmetric')
    args = cli.parse_args()
    if args.mode == 'plan':
        plan(args.input, args.output)
    else:
        search(args.input, args.output, args.milliseconds, args.limit, args.search_mode)
