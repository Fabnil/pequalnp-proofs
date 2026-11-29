import collections
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re
import sys

from graft_graph_witness import evaluate, graph_mask, input_masks, load_donor, variants, vertex_maps


ROOT = Path(__file__).resolve().parents[2]
FOLDER = ROOT / 'pequalnp-proofs/lean/PEqualNP/Outside'


def board_graphs(path):
    for row in json.loads(path.read_text())['gaps']:
        if row['offerable'] and row['title'].startswith('At fan-in two, one NOT gate saves nothing on edges '):
            edges = {tuple(sorted(map(int, pair))) for pair in re.findall(r'(\d+)-(\d+)', row['title'])}
            if {v for edge in edges for v in edge} == set(range(8)):
                yield row['id'], edges


def search(graphs, donors, result_path):
    cases = collections.defaultdict(list)
    inputs = input_masks(8)
    inputs7 = input_masks(7)
    for gap, edges in graphs:
        target = graph_mask(edges, inputs)
        for u, v in combinations(range(8), 2):
            if (u, v) in edges:
                continue
            remaining = set(range(8)) - {u}
            quotient = {tuple(sorted(v if w == u else w for w in edge)) for edge in edges}
            counts = sorted(sum(w in edge for edge in quotient) for w in remaining)
            cases[tuple(counts)].append((gap, target, edges, u, v, quotient, remaining))

    found = []
    visited = set()
    for path in donors:
        try:
            base, circuit = load_donor(path)
        except (AssertionError, TypeError):
            continue
        degree = tuple(sorted(sum(v in edge for edge in base) for v in range(7)))
        maps = []
        for gap, target, edges, u, v, quotient, remaining in cases[degree]:
            for mapping in vertex_maps(base, quotient, remaining):
                maps.append((gap, target, edges, u, v, mapping))
        if not maps:
            continue
        print(f'{path.stem}: {len(maps)} identified quotients', flush=True)
        for gates in variants(circuit, inputs7, 900, 4):
            for gap, target, edges, u, v, mapping in maps:
                if gap in visited:
                    continue
                pivot = mapping.index(v)
                sites = [(index, channel) for index, (_, a, b) in enumerate(gates)
                         for channel, wire in enumerate((a, b)) if wire == pivot]
                if len(sites) < 2:
                    continue
                def rename(i):
                    return mapping[i] if i < 7 else i + 1
                mapped = [(op, rename(a), rename(b)) for op, a, b in gates]
                for choice in product((u, v), repeat=len(sites)):
                    if len(set(choice)) < 2:
                        continue
                    rewrites = dict(zip(sites, choice))
                    candidate = [(op, rewrites.get((i, 0), a), rewrites.get((i, 1), b))
                                 for i, (op, a, b) in enumerate(mapped)]
                    if evaluate(candidate, inputs)[-1] == target:
                        pi = [mapping.index(v if i == u else i) for i in range(8)]
                        item = dict(id=gap, donor=path.stem, merge=[u, v], input_map=pi,
                                    witness=candidate, num_gates=len(candidate), edges=sorted(edges))
                        print(json.dumps(item), flush=True)
                        found.append(item)
                        visited.add(gap)
                        result_path.write_text(json.dumps(found, indent=2) + '\n')
                        break


if __name__ == '__main__':
    donors = sorted(FOLDER.glob('L_meta_1[01]*.lean'))
    donors += sorted(FOLDER.glob('L_meta_120*.lean'))
    search(list(board_graphs(Path(sys.argv[1]))), donors, Path(sys.argv[2]))
