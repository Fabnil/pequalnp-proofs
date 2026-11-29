import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import random
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'research'))
from candidate_cover import BASE, DIM, bits, evaluate, parse_codes, parse_rows, rectangles  # noqa: E402


def subsets(mask):
    part = mask
    while part:
        if part & (part - 1):
            yield part
        part = (part - 1) & mask


def clauses_for(rects, pairs):
    masks = []
    for i, j in pairs:
        rows_i, cols_i = rects[i]
        rows_j, cols_j = rects[j]
        masks.extend((rows_i | cols_j << DIM, rows_j | cols_i << DIM))
    return masks


def optimize(masks, seconds):
    outputs = set(masks)
    fragments = set(outputs)
    for a, b in combinations(outputs, 2):
        fragments.update(subsets(a & b))
    atoms = [1 << j for j in range(BASE)]
    fragments = sorted(fragments - set(atoms))
    ids = {mask: i for i, mask in enumerate(fragments)}
    predecessors = {mask: [(pred, i) for i, pred in enumerate(atoms + fragments)
                           if pred != mask and pred & mask == pred] for mask in fragments}

    # A selected fragment has one binary variable for each input of its union.
    # Its fan-in minus one is the number of binary OR gates used to build it.
    cost = [-1] * len(fragments)
    lower = [int(mask in outputs) for mask in fragments]
    upper = [1] * len(fragments)
    constraints = []
    consumption = defaultdict(list)
    operand_vars = {}
    for mask in fragments:
        mask_id = ids[mask]
        incoming = []
        for pred, _ in predecessors[mask]:
            edge = len(cost)
            incoming.append((pred, edge))
            operand_vars[(mask, pred)] = edge
            cost.append(1)
            lower.append(0)
            upper.append(1)
            consumption[pred].append(edge)
            if pred in ids and pred not in outputs:
                constraints.append(([(edge, 1), (ids[pred], -1)], -np.inf, 0))
        constraints.append(([(edge, 1) for _, edge in incoming] + [(mask_id, -len(incoming))], -np.inf, 0))
        for j in bits(mask):
            active = [(edge, 1) for pred, edge in incoming if pred >> j & 1]
            constraints.append((active + [(mask_id, -1)], 0, np.inf))

    for mask in fragments:
        if mask not in outputs:
            constraints.append(([(edge, 1) for edge in consumption[mask]] + [(ids[mask], -2)], 0, np.inf))

    rr, cc, vv = [], [], []
    for row, (entries, _, _) in enumerate(constraints):
        for col, value in entries:
            rr.append(row)
            cc.append(col)
            vv.append(value)
    matrix = coo_matrix((vv, (rr, cc)), shape=(len(constraints), len(cost))).tocsc()
    linear = LinearConstraint(matrix, [lb for _, lb, _ in constraints], [ub for _, _, ub in constraints])
    result = milp(np.array(cost), integrality=np.ones(len(cost)), bounds=Bounds(lower, upper),
                  constraints=linear, options={'time_limit': seconds})
    if result.x is None:
        print(f'{len(fragments)} fragments, {len(cost)} variables, {result.message}', flush=True)
        return None
    print(f'{len(fragments)} fragments, {len(cost)} variables, {result.fun:.0f} ORs, lower {result.mip_dual_bound:.0f}', flush=True)

    code = []
    wires = {mask: j for j, mask in enumerate(atoms)}
    for mask in fragments:
        if result.x[ids[mask]] < 0.5:
            continue
        chosen = [wires[pred] for pred, _ in predecessors[mask] if result.x[operand_vars[(mask, pred)]] > 0.5]
        a = chosen[0]
        for b in chosen[1:]:
            code.append((1, a, b))
            a = BASE + len(code) - 1
        wires[mask] = a
    assert len(code) == round(result.fun)
    products = []
    for a, b in zip(masks[::2], masks[1::2]):
        code.append((0, wires[a], wires[b]))
        products.append(BASE + len(code) - 1)
    out = products[0]
    for b in products[1:]:
        code.append((1, out, b))
        out = BASE + len(code) - 1
    return code, out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--seconds', type=int, default=20)
    parser.add_argument('--witness', type=Path, required=True)
    args = parser.parse_args()
    source = ROOT / 'pequalnp-proofs/lean/PEqualNP/Outside/L_meta_20578.lean'
    rows = parse_rows(ROOT / '.pnp-local/public/L-meta-20580.row.json')
    target = sum(mask << (DIM * row) for row, mask in enumerate(rows))
    original = parse_codes(source)
    rects, pairs = rectangles(original)
    result = optimize(clauses_for(rects, pairs), args.seconds)
    if result is None:
        return
    code, out = result
    assert evaluate(code, out) == target
    print(f'Verified witness at {len(code)} gates', flush=True)
    if len(code) < len(original):
        args.witness.write_text(json.dumps({'codes': code, 'output': out}) + '\n')


if __name__ == '__main__':
    main()
