"""Build finite certificates for the four fixed stars of the L18878 search."""

from itertools import combinations
from pathlib import Path

from search import ROOT, STAGE, projected_inputs


def feature(mask, row):
    return bool(mask & row)


def data_line(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def assignment_pairs(rows):
    return [[next(j for j in range(6, 17) if row >> j & 1)
             for row in rows[:24] if row >> i & 1] for i in range(6)]


def make_plan(u, v, stars, positives, negatives):
    fixed = [p for p in range(6) if p not in (u, v)]
    residual = [row for row in positives if row & ((1 << u) | (1 << v))]
    gates = []
    names = [1 << i for i in range(17)]
    node_for = {mask: i for i, mask in enumerate(names)}
    for p in fixed:
        for size in (2, 3, 4):
            for subset in combinations(sorted(stars[p]), size):
                last = 1 << subset[-1]
                mask = sum(1 << i for i in subset)
                if mask in node_for:
                    continue
                gates.append(('or', node_for[mask ^ last], subset[-1]))
                node_for[mask] = len(names)
                names.append(mask)
    kept, _, _ = projected_inputs(gates, residual, negatives)
    stock = [0] + [names[i] for i in kept]

    def dominates(source, replacement):
        return (all(not feature(source, p) or feature(replacement, p) for p in residual)
                and all(not feature(replacement, n) or feature(source, n) for n in negatives))

    replacements = [(s, s if s in stock else next(r for r in stock if dominates(s, r)))
                    for s in [0] + names]
    vertices = sorted({u, v, *stars[u], *stars[v]})
    assert len(vertices) == 9
    tests = []
    for vertex in vertices:
        i = stock.index(1 << vertex)
        tests.append(next((i, p, n) for p in residual for n in negatives
                          if feature(1 << vertex, p) and not feature(1 << vertex, n)
                          and all(not feature(mask, p) or feature(mask, n)
                                  for j, mask in enumerate(stock) if j != i)))

    common, = set(stars[u]) & set(stars[v])
    private = next(a for a in stars[u] if a != common)
    square = (u, v, common, private)
    a, b, c, d = [stock.index(1 << i) for i in square]
    true_rows = [(1 << u) | (1 << common), (1 << u) | (1 << private), (1 << v) | (1 << common)]
    false_inputs = [1 << i for i in square] + [(1 << v) | (1 << private)]
    false_rows = [next(n for n in negatives if n & assignment == assignment)
                  for assignment in false_inputs]
    return (u, v, stock, replacements, tests, (a, b, c, d), true_rows, false_rows)


def render_plan(plan):
    u, v, stock, replacements, tests, square, true_rows, false_rows = plan
    return (f'  ⟨{u}, {v}, {data_line(stock)},\n'
            f'   {data_line(replacements)},\n'
            f'   {data_line(tests)}, {square}, {data_line(true_rows)}, {data_line(false_rows)}⟩')


def main():
    rows = list(map(int, (ROOT / '.pnp-local/tmp/L18878_tests.txt').read_text().split()))
    assert len(rows) == 177
    stars = assignment_pairs(rows)
    plans = [make_plan(u, v, stars, rows[:24], rows[24:]) for u, v in combinations(range(6), 2)]
    source = (ROOT / 'research/L18878PromiseTerms.lean').read_text()
    parts = [source[source.index('def positivePairs'):source.index('def optionalTriples')],
             source[source.index('def packedNegatives'):source.index('def subset')]]
    fixture = '\n'.join(parts) + '\n' + 'def plans : List Plan := [\n'
    fixture += ',\n'.join(map(render_plan, plans)) + '\n]\n'
    template = (STAGE / 'ResidualSupport.inc').read_text()
    assert template.count('PAYLOAD') == 1
    (STAGE / 'ResidualSupport.lean').write_text(template.replace('PAYLOAD', fixture))


if __name__ == '__main__':
    main()
