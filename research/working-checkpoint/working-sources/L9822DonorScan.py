from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
import re
import subprocess


EDGES = [(1, 2), (3, 4), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8),
         (4, 9), (5, 7), (7, 9), (6, 9), (6, 8), (5, 8)]
GIT = ['git', '-C', 'pequalnp-proofs']
REF = 'upstream/pnp-live'
PATHS = ['lean/PEqualNP/Outside/L_meta_*.lean', 'lean/PEqualNP/Outside/V_meta_*.lean']


def minimize(terms):
    terms = set(terms)
    return tuple(sorted(t for t in terms if not any(u != t and set(u) < set(t) for u in terms)))


def signature(terms):
    raw = sorted({v for t in terms for v in t})
    return tuple(sorted((int((v,) in terms), sum(v in t for t in terms if len(t) == 2)) for v in raw))


@lru_cache(None)
def canonical(terms):
    grouped = defaultdict(list)
    for v in sorted({v for t in terms for v in t}):
        key = (int((v,) in terms), sum(v in t for t in terms if len(t) == 2))
        grouped[key].append(v)
    best = None
    best_map = None
    for groups in product(*(permutations(grouped[k]) for k in sorted(grouped))):
        p = {old: new for new, old in enumerate(v for group in groups for v in group)}
        form = tuple(sorted(tuple(sorted(p[i] for i in t)) for t in terms))
        if best is None or form < best:
            best, best_map = form, p
    return best, best_map


def restrictions():
    yield {}, minimize(tuple(sorted(edge)) for edge in EDGES)
    for size in [1, 2, 3]:
        for indices in combinations(range(10), size):
            for bits in product([0, 1], repeat=size):
                if size == 3 and any(bits):
                    continue
                pins = dict(zip(indices, bits))
                terms = [tuple(sorted(p for p in e if p not in pins)) for e in EDGES
                         if all(pins.get(p, 1) for p in e)]
                compact = minimize(terms)
                if len(signature(compact)) >= 6:
                    yield pins, compact


def from_table(n, table):
    terms = minimize(tuple(i for i in range(n) if row >> i & 1)
                     for row in range(1 << n) if table >> row & 1 and bin(row).count('1') <= 2)
    if not terms or () in terms:
        return ()
    test = [sum(1 << i for i in term) for term in terms]
    if any(bool(table >> r & 1) != any(r & z == z for z in test) for r in range(1 << n)):
        return ()
    return terms


def from_expr(n, expr):
    table = re.search(r'\bgraphTable\s+(\d+)', expr)
    if not table:
        table = re.search(r'\(\s*(\d+)\s*:\s*(?:ℕ|Nat)\s*\)\.testBit', expr)
    if table:
        return from_table(n, int(table[1]))
    if 'fun ' not in expr or '=>' not in expr:
        return ()
    binder, body = expr.split('=>', 1)
    var = re.search(r'fun\s*\(?\s*(\w+)', binder)
    if not var:
        return ()
    wire = rf'\b{re.escape(var[1])}\s+(\d+)\b'
    terms = []

    def two(m):
        terms.append(tuple(sorted(set(map(int, m.groups())))))
        return 'T'

    def one(m):
        terms.append((int(m[1]),))
        return 'T'

    body = re.sub(wire + r'\s*&&\s*' + wire, two, body)
    body = re.sub(wire, one, body)
    body = re.sub(r'\b(?:Bool\.)?false\b', 'T', body)
    if not terms or re.search(r'[^T|()\s]', body) or any(v >= n for t in terms for v in t):
        return ()
    return minimize(terms)


COMMAND = re.compile(r'^(?:(?:private|protected|noncomputable|local)\s+)*(def|abbrev|theorem|lemma)\s+([^\s(:]+)', re.M)
HAS_SIZE = re.compile(r'HasCircuitSize\s+\(?(6|7|8|9|10)\)?\s+')


def first_arg(source):
    if source.startswith('('):
        depth = 0
        for i, c in enumerate(source):
            if c == '(':
                depth += 1
            elif c == ')':
                depth -= 1
                if depth == 0:
                    return source[1:i], source[i+1:].lstrip()
        return '', ''
    hit = re.match(r'([^\s()]+)', source)
    if hit:
        return hit[1], source[hit.end():].lstrip()
    return '', ''


def bound_of(tail, before):
    hit = re.match(r'(\d+)\b', tail)
    if hit and re.search(r'¬[\s(]*(?:[\w.]+\.)?$', before):
        return int(hit[1]) + 1
    hit = re.match(r'(\w+)\s*\)?\s*(?:→|,)\s*(\d+)\s*≤\s*\1\b', tail)
    if hit:
        return int(hit[2])
    return None


def collect(source):
    cmds = list(COMMAND.finditer(source))
    params = {}
    for i, cmd in enumerate(cmds):
        if cmd[1] in ('def', 'abbrev'):
            whole = source[cmd.end():cmds[i+1].start() if i + 1 < len(cmds) else None]
            pieces = whole.split(':=', 1)
            if len(pieces) != 2:
                continue
            if 'fun ' in pieces[1]:
                params[cmd[2]] = pieces[1].split('\n\n', 1)[0]
            elif re.search(r'\(\w+\s*:\s*Fin ', pieces[0]):
                params[cmd[2]] = 'fun ' + pieces[0].lstrip().split(':', 1)[0] + ' => ' + pieces[1].split('\n\n', 1)[0]
    for i, cmd in enumerate(cmds):
        if cmd[1] in ('theorem', 'lemma'):
            whole = source[cmd.end():cmds[i+1].start() if i + 1 < len(cmds) else None]
            stmt = whole.split(':=', 1)[0]
            for match in HAS_SIZE.finditer(stmt):
                n = int(match[1])
                expr, tail = first_arg(stmt[match.end():])
                b = bound_of(tail, stmt[:match.start()])
                if b is None:
                    continue
                terms = from_expr(n, params.get(expr, expr))
                if terms:
                    yield cmd[2], n, b, terms


def main():
    target_shapes = defaultdict(list)
    for pins, terms in restrictions():
        target_shapes[signature(terms)].append((pins, terms))
    targets = defaultdict(list)
    for shapes in target_shapes.values():
        for pins, terms in shapes:
            form, index = canonical(terms)
            targets[form].append((pins, index))
    print('Requested forms by active width:', dict(Counter(len({x for t in f for x in t}) for f in targets)), flush=True)
    q = 'HasCircuitSize[[:space:]]+[(]?(6|7|8|9|10)([[:space:]]|[)])'
    grep = subprocess.run(GIT + ['grep', '-l', '-E', q, REF, '--', *PATHS],
                          stdout=subprocess.PIPE, text=True, check=False)
    if grep.returncode not in (0, 1):
        raise SystemExit(grep.returncode)
    files = grep.stdout.splitlines()
    print('Files:', len(files), flush=True)
    count = Counter()
    best = {}
    with subprocess.Popen(GIT + ['cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as req:
        for f in files:
            req.stdin.write((f + '\n').encode())
            req.stdin.flush()
            ident = req.stdout.readline().split()
            if len(ident) != 3 or ident[1] != b'blob':
                raise RuntimeError(f)
            size = int(ident[2])
            s = req.stdout.read(size).decode('utf-8')
            assert req.stdout.read(1) == b'\n'
            for theorem, n, bound, terms in collect(s):
                count[n] += 1
                if signature(terms) not in target_shapes:
                    continue
                form, perm = canonical(terms)
                for pins, index in targets.get(form, ()):
                    pin_tuple = tuple(pins.items())
                    k = (bound, -size)
                    prior = best.get(pin_tuple)
                    if prior is not None and prior[0] >= k:
                        continue
                    inv = {i: v for v, i in index.items()}
                    reorder = [inv[perm[v]] if v in perm else '-' for v in range(n)]
                    best[pin_tuple] = (k, f.removeprefix(REF + ':'), theorem, reorder)
                    if len(pins) <= 2 and bound >= 14:
                        print('Strong match:', pins, bound, size, f, theorem, reorder, flush=True)
        req.stdin.close()
    print('Recognized lower theorems:', dict(count), flush=True)
    for pins, ((bound, neg_size), filename, theorem, perm) in sorted(best.items(), key=lambda x: (len(x[0]), x[0])):
        if len(pins) <= 2 or bound >= 11:
            print(pins, bound, -neg_size, filename, theorem, perm)


if __name__ == '__main__':
    main()
