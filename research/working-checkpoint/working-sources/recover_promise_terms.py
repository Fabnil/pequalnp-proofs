import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'research'))
from candidate_cover import BASE, DIM, FULL, bits, parse_codes, parse_rows, truth_tables  # noqa: E402


def disjuncts(code, out):
    if out < BASE or code[out - BASE][0] != 1:
        return [out]
    _, a, b = code[out - BASE]
    return list(dict.fromkeys(disjuncts(code, a) + disjuncts(code, b)))


def cones(code):
    parents = [0] * BASE
    for i, (op, a, b) in enumerate(code, BASE):
        used = (parents[a] | 1 << a) if op == 2 else (parents[a] | parents[b] | 1 << a | 1 << b)
        parents.append(used)
    return parents


def union(values):
    result = 0
    for v in values:
        result |= v
    return result


def recipes(sources, values, target, needed, max_price):
    low = FULL ^ target
    good = {i: values[i] & needed for i in sources if values[i] & needed and not values[i] & low}
    terms = {coverage: (1, wire) for wire, coverage in good.items()}
    for a in sources:
        negated = FULL ^ values[a]
        cover = negated & needed
        if cover and not negated & low and cover not in terms:
            terms[cover] = (2, (2, a, a))

    partners = {i: {} for i in sources}
    for a, b in combinations(sources, 2):
        coverage = values[a] & values[b] & needed
        if not coverage or (values[a] & values[b]) & low:
            continue
        terms.setdefault(coverage, (2, (0, a, b)))
        partners[a][coverage] = b
        partners[b][coverage] = a

    if max_price >= 3:
        for a, options in partners.items():
            for (r, b), (s, c) in combinations(options.items(), 2):
                if r & s in (r, s):
                    continue
                terms.setdefault(r | s, (3, (0, a, (1, b, c))))

    ordered = sorted(terms, key=lambda t: (terms[t][0], -bin(t).count('1')))
    maximal = []
    for coverage in ordered:
        if not any(coverage & prior == coverage for prior, _, _ in maximal):
            price, recipe = terms[coverage]
            maximal.append((coverage, price, recipe))
    return maximal


def cover(needed, terms, budget):
    covering = {bit: [(c, p, r) for c, p, r in terms if c >> bit & 1] for bit in bits(needed)}

    @lru_cache(None)
    def solve(todo, budget):
        if not todo:
            return 0, ()
        if budget <= 0:
            return None
        bit = min(bits(todo), key=lambda index: len(covering[index]))
        best = None
        for mask, price, expr in covering[bit]:
            if price > budget:
                continue
            result = solve(todo & ~mask, budget - price)
            if result is not None:
                cost, choices = result
                best = cost + price, (expr,) + choices
                budget = cost + price - 1
        return best

    return solve(needed, budget)


def build(original, roots, expressions):
    code = []
    assigned = {i: i for i in range(BASE)}
    common = {}

    def visit(ref):
        if isinstance(ref, int):
            if ref not in assigned:
                assigned[ref] = visit(original[ref - BASE])
            return assigned[ref]
        op, a, b = ref
        a, b = visit(a), visit(b)
        key = op, min(a, b), max(a, b)
        if key not in common:
            common[key] = BASE + len(code)
            code.append(key)
        return common[key]

    live = list(dict.fromkeys(visit(root) for root in list(roots) + list(expressions)))
    out = live[0]
    for other in live[1:]:
        key = 1, min(out, other), max(out, other)
        if key not in common:
            common[key] = BASE + len(code)
            code.append(key)
        out = common[key]
    return code, out


def improve(code, output, target, max_drop):
    values = truth_tables(code)
    parents = cones(code)
    roots = disjuncts(code, output)
    best = code, output
    for qty in range(1, max_drop + 1):
        for dropped in combinations(roots, qty):
            keep = [i for i in roots if i not in dropped]
            live = union(parents[wire] | 1 << wire for wire in keep)
            n_live = bin(live >> BASE).count('1')
            budget = len(best[0]) - n_live - len(keep)
            if budget < 0:
                continue
            needed = target & ~union(values[i] for i in keep)
            sources = list(range(BASE)) + list(bits(live & ~((1 << BASE) - 1)))
            choices = recipes(sources, values, target, needed, budget)
            found = cover(needed, choices, budget)
            if found is None:
                continue
            new_code, new_out = build(code, keep, found[1])
            assert len(new_code) < len(best[0])
            assert truth_tables(new_code)[new_out] == target
            best = new_code, new_out
            print(f'{len(new_code)} gates after replacing disjuncts {dropped}', flush=True)
    return best


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--witness', type=Path, required=True)
    parser.add_argument('--start', type=Path)
    parser.add_argument('--max-drop', type=int, default=2)
    args = parser.parse_args()
    rows = parse_rows(ROOT / '.pnp-local/public/L-meta-20580.row.json')
    target = sum(mask << (DIM * row) for row, mask in enumerate(rows))
    if args.start:
        start = json.loads(args.start.read_text())
        code, out = [tuple(g) for g in start['codes']], start['output']
    else:
        code = parse_codes(ROOT / 'pequalnp-proofs/lean/PEqualNP/Outside/L_meta_20578.lean')
        out = BASE + len(code) - 1
    assert truth_tables(code)[out] == target
    while True:
        new_code, new_out = improve(code, out, target, args.max_drop)
        if len(new_code) == len(code):
            break
        code, out = new_code, new_out
        args.witness.write_text(json.dumps({'codes': code, 'output': out}) + '\n')
    print(f'Best verified witness: {len(code)} gates', flush=True)


if __name__ == '__main__':
    main()
