from functools import lru_cache
from itertools import product
import json

TARGET = 294523
RAW = [(63 << (6 * r)) for r in range(4)] + [
    sum(1 << (6 * r + c) for r in range(4)) for c in range(6)
]
INPUTS = (1 << 10) - 1
ESSENTIAL = INPUTS ^ (1 << 3)
FULL_TABLE = (1 << 24) - 1


@lru_cache(maxsize=None)
def formula(raw):
    if raw & (raw - 1) == 0:
        index = raw.bit_length() - 1
        return {RAW[index]: index}
    result = {}
    split = (raw - 1) & raw
    while split:
        rest = raw ^ split
        if split < rest:
            for (a, left), (b, right) in product(formula(split).items(), formula(rest).items()):
                result.setdefault(a | b, ('or', left, right))
                result.setdefault(a & b, ('and', left, right))
        split = (split - 1) & raw
    return result


def matching_root(lefts, rights):
    right_low = [(v, body) for v, body in rights.items() if v & TARGET == v]
    right_high = [(v, body) for v, body in rights.items() if v & TARGET == TARGET]
    for a, left in lefts.items():
        if a & TARGET == a:
            for b, right in right_low:
                if a | b == TARGET:
                    return ('or', left, right)
        if a & TARGET == TARGET:
            for b, right in right_high:
                if a & b == TARGET:
                    return ('and', left, right)
    return None


def with_shared(root_raw, shared_value):
    @lru_cache(maxsize=None)
    def subformula(raw, uses):
        if uses == 0:
            return formula(raw)
        if raw == 0:
            return {shared_value: 10}
        result = {}
        for a, u, b, v in partitions(raw, uses):
            for (av, left), (bv, right) in product(
                subformula(a, u).items(), subformula(b, v).items()
            ):
                result.setdefault(av | bv, ('or', left, right))
                result.setdefault(av & bv, ('and', left, right))
        return result

    def partitions(raw, uses):
        a = raw
        while True:
            b = raw ^ a
            for u in range(uses + 1):
                v = uses - u
                if (a or u) and (b or v) and (a, u) <= (b, v):
                    yield a, u, b, v
            if not a:
                break
            a = (a - 1) & raw

    result = None
    for a, u, b, v in partitions(root_raw, 2):
        result = matching_root(subformula(a, u), subformula(b, v))
        if result is not None:
            break
    subformula.cache_clear()
    return result


def certify(shared, outer):
    gates = []

    def emit(tree, shared_wire):
        if isinstance(tree, int):
            return shared_wire if tree == 10 else tree
        op, left, right = tree
        a, b = emit(left, shared_wire), emit(right, shared_wire)
        gates.append((op, a, b))
        return 9 + len(gates)

    shared_wire = emit(shared, None) if shared is not None else None
    out = emit(outer, shared_wire)
    values = list(RAW)
    for op, a, b in gates:
        values.append(values[a] | values[b] if op == 'or' else values[a] & values[b])
    assert values[out] == TARGET and len(gates) <= 9
    print(json.dumps({'gates': gates, 'output': out, 'value': TARGET}))
    with open('.pnp-local/tmp/L54243-shared-dp-witness.json', 'w') as destination:
        json.dump({'gates': gates, 'output': out}, destination)


def main():
    for inputs in [ESSENTIAL, INPUTS]:
        tree = formula(inputs).get(TARGET)
        if tree is not None:
            certify(None, tree)
            return
    print('No formula with each input read once', flush=True)
    pairs = 0
    for count in range(1, 9):
        for raw in range(1, ESSENTIAL + 1):
            if raw & ESSENTIAL != raw or bin(raw).count('1') != count:
                continue
            for value, tree in formula(raw).items():
                if value in (0, FULL_TABLE):
                    continue
                pairs += 1
                outer = with_shared(ESSENTIAL ^ raw, value)
                if outer is not None:
                    certify(tree, outer)
                    return
        print(f'checked shared subtree size {count}: {pairs} total signatures', flush=True)
    print('No circuit in the one-share normal form', flush=True)


if __name__ == '__main__':
    main()
