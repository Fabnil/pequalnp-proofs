"""Repair a near-cover by coloring the conflict graph on the uncovered cells."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import re
import time


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def size(mask):
    return bin(mask).count('1')


def color(mask, budget, adjacent, deadline):
    groups = []
    clique = mask
    while clique:
        vertex = max(bits(clique), key=lambda v: size(adjacent[v] & clique))
        groups.append(1 << vertex)
        if len(groups) > budget:
            return None
        clique &= adjacent[vertex]

    def visit(remaining):
        nonlocal nodes
        if not remaining:
            return True
        nodes += 1
        if nodes > 4000 or time.monotonic() > deadline:
            return False
        best = None
        for vertex in bits(remaining):
            blocked = tuple(i for i, group in enumerate(groups) if group & adjacent[vertex])
            if len(blocked) == budget:
                return False
            score = (len(blocked), size(adjacent[vertex] & remaining))
            if best is None or score > best[0]:
                best = (score, vertex, blocked)
        _, vertex, blocked = best
        bit = 1 << vertex
        for i in range(len(groups)):
            if i in blocked:
                continue
            groups[i] |= bit
            if visit(remaining ^ bit):
                return True
            groups[i] ^= bit
        if len(groups) < budget:
            groups.append(bit)
            if visit(remaining ^ bit):
                return True
            groups.pop()
        return False

    nodes = 0
    return groups if visit(mask ^ sum(groups)) else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--seconds', default=24, type=int)
    parser.add_argument('--max-removed', default=5, type=int)
    args = parser.parse_args()
    deadline = time.monotonic() + args.seconds
    public = Path('.pnp-local/public/L-meta-9341.row.json')
    statement = json.loads(public.read_text())['gaps'][0]['statement']
    ones = json.loads(re.search(r'\[[\d ,]+\]', statement)[0])
    cells = [(i, j) for i, row in enumerate(ones) for j in range(len(ones)) if not (row >> j & 1)]
    positions = {cell: j for j, cell in enumerate(cells)}
    target = (1 << len(cells)) - 1
    adjacent = [sum(1 << q for q, (r, s) in enumerate(cells) if (ones[i] >> s | ones[r] >> j) & 1)
                for i, j in cells]

    runs = Path('.pnp-local/runs')
    for tag in ('all', 'oval'):
        boxes = json.loads((runs / f'plane21-local-cover-{tag}.json').read_text())
        selected = [boxes[int(i)] for i in (runs / f'plane21-cover14-{tag}.ids').read_text().split()]
        if not selected:
            continue
        masks = [sum(1 << positions[i, j] for i in rows for j in cols) for rows, cols in selected]
        all_selected = (1 << len(selected)) - 1
        retained_cover = [0] * (all_selected + 1)
        for mask in range(1, len(retained_cover)):
            bit = mask & -mask
            retained_cover[mask] = retained_cover[mask ^ bit] | masks[bit.bit_length() - 1]
        print(tag, 'initial uncovered', size(target ^ retained_cover[all_selected]), flush=True)
        for removed in range(1, args.max_removed + 1):
            for ix in combinations(range(len(selected)), removed):
                if time.monotonic() > deadline:
                    raise SystemExit('Repair time limit')
                keep = all_selected ^ sum(1 << i for i in ix)
                residual = target ^ retained_cover[keep]
                groups = color(residual, removed, adjacent, deadline)
                if groups is None:
                    continue
                repaired = [selected[i] for i in bits(keep)]
                for group in groups:
                    covered = [cells[i] for i in bits(group)]
                    repaired.append((sorted({i for i, _ in covered}), sorted({j for _, j in covered})))
                assert { (i, j) for rows, cols in repaired for i in rows for j in cols } == set(cells)
                args.out.write_text(json.dumps(repaired) + '\n')
                print('Found', len(repaired), 'rectangles, replaced', removed, 'from', tag)
                return
            print(tag, 'no repair found replacing', removed, flush=True)
    raise SystemExit(1)


if __name__ == '__main__':
    main()
