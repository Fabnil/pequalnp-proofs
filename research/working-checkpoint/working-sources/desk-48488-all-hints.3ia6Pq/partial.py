import json
from pathlib import Path
import sys

from compress import UNHINTED, encode, validate


SCRATCH = Path(__file__).parent
ROOT = Path('.pnp-local/runs/L-meta-48488.restricted-quotient13-sorted.json')


def weight(tree, rows):
    if isinstance(tree, int):
        return tree, sum(w for _, w in rows)
    bit, left, right = tree
    adjacent = [[], []]
    for token, value in rows:
        adjacent[(token >> bit) & 1].append((token, value))
    return bit, weight(left, adjacent[0]), weight(right, adjacent[1])


def prune(tree, penalty):
    if len(tree) == 2:
        label, reward = tree
        return label, reward
    bit, left, right = tree
    l_tree, l_score = prune(left, penalty)
    r_tree, r_score = prune(right, penalty)
    reward = l_score + r_score - penalty
    if reward <= 0:
        return UNHINTED, 0
    return (bit, l_tree, r_tree), reward


def best_with_budget(trees, budget):
    lo, hi = 0.0, 4096.0
    best = [[UNHINTED]] * len(trees)
    for _ in range(25):
        penalty = (lo + hi) / 2
        trials = [encode(prune(tree, penalty)[0]) for tree in trees]
        size = sum(map(len, trials))
        if size <= budget:
            hi, best = penalty, trials
        else:
            lo = penalty
    return hi, best


if __name__ == '__main__':
    old = json.loads(ROOT.read_text())
    rows = json.loads((SCRATCH / 'eligible.json').read_text())['eligible']
    tree_file = sys.argv[1] if len(sys.argv) > 1 else 'trees.json'
    trees = json.loads((SCRATCH / tree_file).read_text())
    weighted = []
    for tree, eligible, node in zip(trees, rows, old['nodes']):
        profile = sorted(node['closing_bounds'])
        scores = [(token, next(index for index, label in enumerate(profile) if m >> label & 1)) for token, m in eligible]
        weighted.append(weight(tree, scores))
    for kib in (48, 60, 64, 70):
        penalty, programs = best_with_budget(weighted, kib * 1024)
        stats = validate(programs, rows, old)
        stats['branch_penalty'] = penalty
        assert stats['program_bytes'] <= kib * 1024
        (SCRATCH / f'programs-partial{kib}.json').write_text(json.dumps(programs, separators=(',', ':')) + '\n')
        (SCRATCH / f'metrics-partial{kib}.json').write_text(json.dumps(stats, indent=2) + '\n')
        print(kib, 'KiB', stats['program_bytes'], 'bytes', stats['coverage'], 'hints,',
              stats['cut_checks_saved'], 'avoided cut checks among closures')
