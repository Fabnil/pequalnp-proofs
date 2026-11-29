"""Match new accepted graph lemmas and witnesses against offerable Desk graphs."""

from collections import Counter, defaultdict
from pathlib import Path
import json
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from graft_accepted_graph_circuits import (GATE, GATE_LIST, INPUTS, graph_from_circuit,
                                          cases_for, rename, restrict, try_grafts)
from graft_graph_witness import evaluate, graph_mask, variants
from scan_graph_restrictions import build, canonical, literal_edges, read_tables


REPO = 'pequalnp-proofs'
START = '9fc19393a'
END = '6fc6826fc'
PROOFS = 'lean/PEqualNP/Outside'
BOARD = Path('.pnp-local/public/board.resume-1602.json')
LOWER = re.compile(r'^(?:private )?(?:theorem|lemma) (\w+)[^\n]*?HasCircuitSize ([78]) ([^\n]*?)(?:≤|<=)\s*\w+', re.M)
DEF = re.compile(r'^(?:private )?(?:def|abbrev) ([\w]+)[^\n]*?:=([^\n]*)$', re.M)


def git(*args):
    return subprocess.check_output(['git', '-C', REPO, *args], text=True, timeout=8)


def new_sources():
    additions = git('diff', '--name-only', '--diff-filter=A', START, END, '--', PROOFS).splitlines()
    files = [name for name in additions if Path(name).name.startswith('L_meta_')]
    lookup = git('grep', '-l', '-E', 'HasCircuitSize (7|8)|edge function|one NOT gate saves nothing', END, '--', *files)
    queries = lookup.splitlines()
    response = subprocess.run(['git', '-C', REPO, 'cat-file', '--batch'],
                              input=('\n'.join(queries)+'\n').encode(), capture_output=True,
                              check=True, timeout=8).stdout
    offset = 0
    for query in queries:
        newline = response.index(b'\n', offset)
        _, kind, size = response[offset:newline].split()
        assert kind == b'blob' and response[newline+1+int(size)] == 10
        offset = newline + int(size) + 2
        yield Path(query).stem, response[newline+1:offset-1].decode()


def lower_bank(sources):
    found = {7: {}, 8: {}}
    for name, source in sources:
        definitions = {identifier: literal_edges(rhs) for identifier, rhs in DEF.findall(source)}
        for theorem, width, expression in LOWER.findall(source):
            n = int(width)
            size = re.search(r'(\d+)\s*$', expression)
            if not size:
                continue
            edges = literal_edges(expression)
            if not edges:
                table = re.search(r'\(graphTable (\d+)\)', expression)
                edges = read_tables(n, int(table[1])) if table else definitions.get(expression.split()[0], ())
            if not edges or any(b >= n for _, b in edges):
                continue
            form, labels = canonical(n, edges)
            record = dict(bound=int(size[1]), file=name, theorem=theorem, edges=edges, to_canonical=labels)
            if record['bound'] > found[n].get(form, {'bound': -1})['bound']:
                found[n][form] = record
    return found


def circuit_bank(sources):
    found = {7: defaultdict(dict), 8: defaultdict(dict)}
    seen = set()
    for name, source in sources:
        for item in GATE_LIST.finditer(source):
            gates = tuple((op, int(a), int(b)) for op, a, b in re.findall(GATE, item[0]))
            if gates in seen:
                continue
            seen.add(gates)
            for n in INPUTS:
                edges = graph_from_circuit(gates, n)
                if not edges:
                    continue
                form, labels = canonical(n, edges)
                found[n][form].setdefault(rename(gates, n, labels), name)
                if n == 8:
                    for pin in range(8):
                        minor = restrict(gates, pin)
                        minor_edges = tuple((a-int(a>pin), b-int(b>pin)) for a,b in edges if pin not in (a,b))
                        if minor and minor_edges:
                            minor_form, minor_labels = canonical(7, minor_edges)
                            found[7][minor_form].setdefault(rename(minor, 7, minor_labels), f'{name}/pin{pin}')
    return found


def main():
    sources = list(new_sources())
    lowers = lower_bank(sources)
    circuits = circuit_bank(sources)
    rows = list(build(BOARD, lowers))
    print('donors',len(sources),'lowers', {n:len(v) for n,v in lowers.items()},
          'circuits', {n:len(v) for n,v in circuits.items()}, 'deletions',len(rows), flush=True)

    exact = []
    for row in json.loads(BOARD.read_text())['gaps']:
        if not row['offerable'] or row['kind'] != 'prove' or not row['title'].startswith('At fan-in two, one NOT gate saves nothing on edges '):
            continue
        edges = tuple(sorted(tuple(map(int, e)) for e in re.findall(r'(\d+)-(\d+)', row['title'])))
        form, labels = canonical(8, edges)
        donor = lowers[8].get(form)
        witness = min(circuits[8].get(form,{}), key=len, default=None)
        if donor:
            result = dict(id=row['id'], donor=donor, edges=edges, to_canonical=labels, witness=witness,
                          witness_source=circuits[8][form][witness] if witness else None)
            exact.append(result)
            print('direct',row['id'], donor['file'], donor['bound'], 'upper',len(witness) if witness else None,flush=True)
    print('deletion bounds',Counter(r['lower'] for r in rows), flush=True)
    for row in sorted(rows,key=lambda r:(r['lower'],len(r['constrained'])),reverse=True)[:15]:
        print(row['id'],row['lower'],[(p,r['file']) for p,r in row['lowers'].items()],flush=True)
    eligible = {r['id'] for r in json.loads(BOARD.read_text())['gaps'] if r['offerable'] and r['kind'] == 'prove'}
    table = {r['id']: dict(r, lowers={str(k): v for k, v in r['lowers'].items()}) for r in rows}
    old = Path('.pnp-local/runs/accepted-graph-restrictions.fano-trace.json')
    for row in json.loads(old.read_text()):
        if row['id'] in eligible and row['lower'] >= table.get(row['id'], {'lower': -1})['lower']:
            table[row['id']] = row

    grafts = []
    done = set()
    cases = cases_for([row for row in table.values() if row['strongest'] + 1 == row['lower']])
    for base, masks in cases.items():
        lower = next(iter(masks.values()))[0][0]['strongest']
        for circuit, donor in circuits[7].get(base, {}).items():
            if len(circuit) != lower:
                continue
            for gates in variants(circuit, INPUTS[7], 12, 1):
                for row, pin, witness in try_grafts(gates, masks):
                    if row['id'] in done or len(witness) != row['lower']:
                        continue
                    assert evaluate(witness, INPUTS[8])[-1] == graph_mask(row['edges'], INPUTS[8])
                    result = dict(row,witness=witness,witness_size=len(witness),witness_source=donor,grafted_input=pin)
                    done.add(row['id'])
                    grafts.append(result)
                    print('graft',row['id'],'exact',len(witness),'via',donor,flush=True)
    Path(sys.argv[1]).write_text(json.dumps(dict(direct=exact,deletions=rows,grafts=grafts), indent=2)+'\n')


if __name__ == '__main__':
    main()
