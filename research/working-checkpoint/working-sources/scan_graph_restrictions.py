from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re
import subprocess
import sys


FOLDER = 'pequalnp-proofs/lean/PEqualNP/Outside'


def literal_edges(source):
    pairs = re.findall(r'\b\w+\s+(\d)\s*&&\s*\w+\s+(\d)\b', source)
    return tuple(sorted({tuple(sorted(map(int, pair))) for pair in pairs}))


def relabel(edges, permutation):
    return tuple(sorted(tuple(sorted((permutation[a], permutation[b]))) for a, b in edges))


@lru_cache(maxsize=None)
def canonical(n, edges):
    degrees = [sum(i in e for e in edges) for i in range(n)]
    groups = [[i for i, d in enumerate(degrees) if d == v] for v in sorted(set(degrees))]
    best = None
    best_map = None
    for by_degree in product(*(permutations(group) for group in groups)):
        index = [0] * n
        for new, old in enumerate(x for group in by_degree for x in group):
            index[old] = new
        form = relabel(edges, index)
        if best is None or form < best:
            best, best_map = form, index
    return best, best_map


def true_on(edge, row):
    return row & (1 << edge[0]) and row & (1 << edge[1])


def read_tables(n, value):
    edges = tuple(e for e in combinations(range(n), 2) if value >> ((1 << e[0]) | (1 << e[1])) & 1)
    if not edges or any(bool(value >> row & 1) != any(true_on(e, row) for e in edges) for row in range(1 << n)):
        return ()
    return edges


def accepted_lowers(widths=(7, 8)):
    width_group = '(' + '|'.join(map(str, widths)) + ')'
    source_paths = subprocess.check_output(['rg', '-l', '-g', 'L_meta_*.lean',
                                            'HasCircuitSize ' + width_group, FOLDER], text=True).splitlines()
    lemmas = {n: {} for n in widths}
    for path in [Path(p) for p in sorted(source_paths)]:
        source = path.read_text()
        definitions = {name: literal_edges(line) for name, line in re.findall(
            r'^(?:private )?(?:def|abbrev) ([\w\u0080-\uffff]+)[^\n]*?:=([^\n]*)$', source, re.M)}
        for match in re.finditer(r'^(?:private )?(?:theorem|lemma) (\w+)[^\n]*?HasCircuitSize ' + width_group + r' ([^\n]*?)(?:≤|<=)\s*\w+',
                                 source, re.M):
            name, n, statement = match.group(1), int(match.group(2)), match.group(3)
            bound = re.search(r'(\d+)\s*$', statement)
            if bound is None:
                continue
            edges = literal_edges(statement)
            if not edges:
                table = re.search(r'\(graphTable (\d+)\)', statement)
                if table:
                    edges = read_tables(n, int(table[1]))
                else:
                    edges = definitions.get(statement.split()[0], ())
            if not edges or any(a >= b or b >= n for a, b in edges):
                continue
            form, labels = canonical(n, edges)
            result = dict(bound=int(bound[1]), file=path.stem, theorem=name, edges=edges, to_canonical=labels)
            prior = lemmas[n].get(form)
            if prior is None or (result['bound'], -(path.stat().st_size)) > (prior['bound'], -(Path(FOLDER) / (prior['file'] + '.lean')).stat().st_size):
                lemmas[n][form] = result
    return lemmas


def first_reader_block(edges, constrained):
    if not constrained:
        return False
    q = set(range(8)) - set(constrained)
    free = sum(1 << i for i in q)
    masks = [(1 << a) | (1 << b) for a, b in edges]
    false_rows = [row for row in range(256) if all(row & mask != mask for mask in masks)]
    neighborhoods = [sum(1 << (b if a == i else a) for a, b in edges if i in (a, b)) for i in range(8)]
    if len({neighborhoods[i] for i in constrained}) < len(constrained):
        return False
    return all(len({row & free for row in false_rows if row & neighborhoods[i]}) == 1 << len(q)
               for i in constrained)


def matching_minor(e, prior):
    if prior is None:
        return None
    edges, remaining = e
    labels = canonical(7, edges)[1]
    inverse = [labels.index(i) for i in range(7)]
    mapping = [remaining[inverse[i]] for i in prior['to_canonical']]
    return dict(prior, mapping=mapping)


def build(board, lowers):
    for row in json.loads(board.read_bytes())['gaps']:
        if not row['offerable'] or not row['title'].startswith('At fan-in two, one NOT gate saves nothing on edges '):
            continue
        edges = tuple(sorted({tuple(map(int, e)) for e in re.findall(r'(\d+)-(\d+)', row['title'])}))
        if {k for e in edges for k in e} != set(range(8)):
            continue
        deleted = {}
        for u in range(8):
            remaining = [i for i in range(8) if i != u]
            induced = tuple((remaining.index(a), remaining.index(b)) for a, b in edges if u not in (a, b))
            prior = lowers[7].get(canonical(7, induced)[0])
            if prior:
                deleted[u] = matching_minor((induced, remaining), prior)
        if not deleted:
            continue
        cutoff = max(item['bound'] for item in deleted.values())
        constrained = [u for u, item in deleted.items() if item['bound'] == cutoff]
        strict = first_reader_block(edges, constrained)
        same = lowers[8].get(canonical(8, edges)[0])
        yield dict(id=row['id'], edges=edges, lowers=deleted, strongest=cutoff, constrained=constrained,
                   first_reader_block=strict, lower=max(cutoff + 1 + strict, same['bound'] if same else 0), same=same)


def main():
    board = Path(sys.argv[1])
    file = Path(sys.argv[2])
    proof = accepted_lowers()
    print({n: dict(Counter(item['bound'] for item in xs.values())) for n, xs in proof.items()}, flush=True)
    records = list(build(board, proof))
    print(f'{len(records)} cards have a matched deletion bound', flush=True)
    for item in sorted(records, key=lambda x: (x['same'] is not None, x['first_reader_block'], x['lower'], len(x['constrained'])), reverse=True)[:30]:
        print(item['id'], item['lower'], item['constrained'], item['first_reader_block'],
              item['same'] and item['same']['file'], [(u, v['file'], v['theorem']) for u, v in item['lowers'].items()], flush=True)
    file.write_text(json.dumps(records, indent=2) + '\n')


if __name__ == '__main__':
    main()
