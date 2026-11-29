from collections import Counter
from functools import cache
import json
from pathlib import Path
import sys
import time


SCRATCH = Path(__file__).parent
UNHINTED = 63
CHOICES = 57


def bits(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word ^= low


def greedy(rows, effort):
    if not rows:
        return UNHINTED, 1
    total = (1 << len(rows)) - 1
    masks = [0] * 12
    by_label = [0] * CHOICES
    for i, (move, eligibility) in enumerate(rows):
        for b in bits(move):
            masks[b] |= 1 << i
        for label in bits(eligibility):
            by_label[label] |= 1 << i
    columns = [(label, m) for label, m in enumerate(by_label) if m]

    @cache
    def best(group):
        n = group.bit_count()
        which = cover = 0
        for label, accepts in columns:
            takes = (accepts & group).bit_count()
            if takes > cover:
                which, cover = label, takes
                if cover == n:
                    break
        return n, cover, which

    @cache
    def fit(group):
        n, cov, label = best(group)
        if n == cov:
            return label, 1
        options = []
        for b, m in enumerate(masks):
            right = group & m
            left = group ^ right
            if not left or not right:
                continue
            nl, cl, _ = best(left)
            nr, cr, _ = best(right)
            miss1, miss2 = nl - cl, nr - cr
            score = (miss1 + miss2, max(miss1, miss2), abs(nl - nr), -b)
            options.append((score, b, left, right))
        options.sort()
        width = len(options) if n <= 6 else effort
        lowest = (4096, None)
        for _, b, left, right in options[:width]:
            l_tree, l_count = fit(left)
            r_tree, r_count = fit(right)
            count = l_count + r_count
            if count < lowest[0]:
                lowest = count, (b, l_tree, r_tree)
                if count == 2:
                    break
        return lowest[1], lowest[0]

    tree = fit(total)
    best.cache_clear()
    fit.cache_clear()
    return tree


def aligned(rows, order):
    if not rows:
        return UNHINTED, 1
    common = (1 << CHOICES) - 1
    for _, labels in rows:
        common &= labels
    if common:
        return next(bits(common)), 1
    for b in order:
        left = [(t, m) for t, m in rows if t >> b & 1 == 0]
        if 0 < len(left) < len(rows):
            right = [(t, m) for t, m in rows if t >> b & 1]
            tail = order[order.index(b) + 1:]
            l_tree, l_count = aligned(left, tail)
            r_tree, r_count = aligned(right, tail)
            return (b, l_tree, r_tree), l_count + r_count
    raise ValueError('Conflicting labels for an identical input')


def encode(tree):
    if isinstance(tree, int):
        return [tree]
    b, left, right = tree
    l_code = encode(left)
    r_code = encode(right)
    assert len(l_code) <= 255
    return [64 + b, len(l_code), *l_code, *r_code]


def decode(program, token):
    pc = 0
    steps = 0
    while program[pc] >= 64:
        b = program[pc] - 64
        pc += 2 + (program[pc + 1] if token >> b & 1 else 0)
        steps += 1
        assert steps <= 12
    return program[pc], steps


def validate(programs, eligible, old):
    depth = Counter()
    coverage_by_rank = Counter()
    total_by_rank = Counter()
    for program, constraints, node in zip(programs, eligible, old['nodes']):
        old_profile = sorted(node['closing_bounds'])
        for move, labels in constraints:
            rank = next(i + 1 for i, label in enumerate(old_profile) if labels >> label & 1)
            total_by_rank[rank] += 1
            choice, steps = decode(program, move)
            if choice == UNHINTED:
                continue
            assert labels >> choice & 1, (move, choice, labels)
            coverage_by_rank[rank] += 1
            depth[steps] += 1
    return {
        'program_bytes': sum(map(len, programs)),
        'leaves': sum((len(a) + 2) // 3 for a in programs),
        'largest_program': max(map(len, programs)),
        'constraints': sum(total_by_rank.values()),
        'coverage': sum(coverage_by_rank.values()),
        'total_by_rank': dict(sorted(total_by_rank.items())),
        'coverage_by_rank': dict(sorted(coverage_by_rank.items())),
        'cut_checks_saved': sum((i - 1) * n for i, n in coverage_by_rank.items()),
        'max_depth': max(depth, default=0),
        'mean_depth': sum(i * n for i, n in depth.items()) / max(sum(depth.values()), 1),
    }


def decision_dag(trees):
    rows = []
    interned = {}

    def add(tree):
        if isinstance(tree, int):
            return tree
        b, left, right = tree
        node = b, add(left), add(right)
        if node[1] == node[2]:
            return node[1]
        if node not in interned:
            interned[node] = 64 + len(rows)
            rows.append(node)
        return interned[node]

    roots = [add(tree) for tree in trees]
    return dict(roots=roots, branches=rows)


def main(effort, tag):
    data = json.loads((SCRATCH / 'eligible.json').read_text())
    eligible = data['eligible']
    old = json.loads(Path('.pnp-local/runs/L-meta-48488.restricted-quotient13-sorted.json').read_text())
    trees = []
    start = time.monotonic()
    for i, rows in enumerate(eligible):
        a = greedy(rows, effort)
        b = aligned(rows, tuple(range(11, -1, -1)))
        c = aligned(rows, (7, 6, 5, 4, 11, 10, 9, 8, 3, 2, 1, 0))
        trees.append(min((a, b, c), key=lambda t: t[1])[0])
    programs = [encode(tree) for tree in trees]
    stats = validate(programs, eligible, old)
    assert stats['coverage'] == stats['constraints']
    dag = decision_dag(trees)
    stats['dag_branches'] = len(dag['branches'])
    stats['dag_id_width'] = (63 + len(dag['branches'])).bit_length()
    stats['dag_bytes'] = len(dag['branches']) * 4 + ((len(trees) * stats['dag_id_width'] + 7) // 8)
    stats['seconds'] = round(time.monotonic() - start, 3)
    (SCRATCH / f'trees{tag}.json').write_text(json.dumps(trees, separators=(',', ':')) + '\n')
    (SCRATCH / f'programs{tag}.json').write_text(json.dumps(programs, separators=(',', ':')) + '\n')
    (SCRATCH / f'dag{tag}.json').write_text(json.dumps(dag, separators=(',', ':')) + '\n')
    (SCRATCH / f'metrics{tag}.json').write_text(json.dumps(stats, indent=2) + '\n')
    print(stats, flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1, sys.argv[2] if len(sys.argv) > 2 else '')
