"""Try restoring vertex 2 by one OR in known optimal circuits for the minor."""
from collections import defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re


STAGE = Path(__file__).resolve().parent
FULL = (1 << 128) - 1
RAW = tuple(sum((row >> i & 1) << row for row in range(128)) for i in range(7))
LEFT, RIGHT, APEX = (0, 2, 4), (1, 3, 5), 6
GOAL = 0
for a, b in [*combinations(LEFT, 2), *combinations(RIGHT, 2), *((i, APEX) for i in range(6))]:
    GOAL |= RAW[a] & RAW[b]


def donor_from_cofactor():
    source = Path('pequalnp-proofs/lean/PEqualNP/Outside/L_meta_10622.lean').read_text()
    line = next(line for line in source.splitlines() if line.startswith('def CC :'))
    gates = [(op, int(a), int(b)) for op, a, b in re.findall(r'GateOp\.(or|and), \[(\d+), (\d+)\]', line)]
    assert len(gates) == 14
    return tuple(gates)


def pin2(gates):
    ren = {old: new for new, old in enumerate((0, 1, 3, 4, 5, 6, 7))}
    ren[2] = -1
    smaller = []
    for pos, (op, a, b) in enumerate(gates, 8):
        u, v = ren[a], ren[b]
        if u == -1 or v == -1:
            ren[pos] = max(u, v) if op == 'or' else -1
        else:
            ren[pos] = len(smaller) + 7
            smaller.append((op, u, v))
    assert ren[8 + len(gates) - 1] == 7 + len(smaller) - 1
    return tuple(smaller)


def eval_words(gates, augmented=()):
    values = list(RAW)
    for i, (op, a, b) in enumerate(gates):
        x = FULL if (i, 0) in augmented else values[a]
        y = FULL if (i, 1) in augmented else values[b]
        values.append(x | y if op == 'or' else x & y)
    return values[-1]


def find_extension(gates):
    readers = defaultdict(list)
    for i, (_, a, b) in enumerate(gates):
        readers[a].append((i, 0))
        readers[b].append((i, 1))
    patterns = {GOAL | RAW[a] | RAW[b] | RAW[APEX]: (a, b) for a in LEFT for b in RIGHT}
    for wire, locations in readers.items():
        for count in range(1, len(locations) + 1):
            for region in combinations(locations, count):
                formula = eval_words(gates, region)
                if formula in patterns:
                    return wire, region, patterns[formula]
    return None


def candidates(core):
    for pos, existing in enumerate(core):
        for a, b in combinations(range(7 + pos), 2):
            for op in ('or', 'and'):
                if (op, a, b) == existing:
                    continue
                variant = (*core[:pos], (op, a, b), *core[pos+1:])
                if eval_words(variant) == GOAL:
                    yield variant


def assemble(gates, wire, selected, neighbors):
    a, b = neighbors
    ren = {a: 5, b: 6, APEX: 7}
    ren.update(zip((v for v in LEFT if v != a), (0, 3)))
    ren.update(zip((v for v in RIGHT if v != b), (1, 4)))
    result = []
    slot = None
    for pos, (op, left, right) in enumerate(gates):
        if slot is None and (wire < 7 or wire < 7 + pos):
            slot = 8 + len(result)
            result.append(('or', 2, ren[wire]))
        u = slot if (pos, 0) in selected else ren[left]
        v = slot if (pos, 1) in selected else ren[right]
        ren[pos + 7] = 8 + len(result)
        result.append((op, u, v))
    return result


def main():
    from signed15 import target

    accepted15 = [('and', 0, 3), ('and', 1, 4), ('or', 5, 6), ('or', 2, 7),
                  ('and', 10, 11), ('or', 0, 3), ('or', 5, 7), ('and', 13, 14),
                  ('or', 1, 4), ('or', 6, 7), ('and', 16, 17), ('or', 8, 9),
                  ('or', 19, 12), ('or', 20, 15), ('or', 21, 18)]
    new16 = json.loads((STAGE / 'upper/witness16.json').read_text())['gates']
    bases = [donor_from_cofactor(), pin2(accepted15), pin2(new16)]
    tested = set()
    for base in bases:
        assert eval_words(base) == GOAL
        for candidate in (base, *candidates(base)):
            if candidate in tested:
                continue
            tested.add(candidate)
            found = find_extension(candidate)
            if found is None:
                continue
            gates = assemble(candidate, *found)
            assert len(gates) == 15
            for row in range(256):
                stack = [bool(row >> i & 1) for i in range(8)]
                for op, a, b in gates:
                    stack.append(stack[a] or stack[b] if op == 'or' else stack[a] and stack[b])
                assert stack[-1] == target(row)
            (STAGE / 'witness15.json').write_text(json.dumps({'gates': gates, 'output': 22}) + '\n')
            print('verified 15 gates on all rows', flush=True)
            return
    print('cofactor circuits tested', len(tested), 'no one-OR extension', flush=True)


if __name__ == '__main__':
    main()
