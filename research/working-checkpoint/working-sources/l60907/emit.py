"""DIMACS serialization of Link.enc2 for a one-a-side monotone graph."""
from argparse import ArgumentParser
from pathlib import Path


def encode(left, right, mask, gates):
    n = left + right
    width = 2**n + n + gates + 1
    rows = [
        (2**u + 2**(left + v), bool(mask >> (right * u + v) & 1))
        for u in range(left) for v in range(right)
    ]

    def var(kind, j, value):
        return (kind * (gates + 1) + j) * width + value + 1

    def lit(v, bit):
        return v if bit else -v

    for j in range(gates):
        yield [var(0, j, t) for t in range(3)]
    for side in (1, 2):
        for j in range(gates):
            yield [var(side, j, k) for k in range(n + j + 1)]
    for side in (1, 2):
        for j in range(gates):
            for row, _ in rows:
                operand = var(side + 3, j, row)
                for k in range(n + j + 1):
                    select = var(side, j, k)
                    if k < n:
                        yield [-select, lit(operand, row >> k & 1)]
                    elif k < n + j:
                        source = var(3, k - n, row)
                        yield [-select, -operand, source]
                        yield [-select, operand, -source]
                    else:
                        yield [-select, -operand]
    for j in range(gates):
        for row, _ in rows:
            out, a, b = (var(k, j, row) for k in (3, 4, 5))
            is_and, is_or, is_true = (var(0, j, k) for k in range(3))
            yield [-is_and, -out, a]
            yield [-is_and, -out, b]
            yield [-is_and, out, -a, -b]
            yield [-is_or, out, -a]
            yield [-is_or, out, -b]
            yield [-is_or, -out, a, b]
            yield [-is_true, out]
    yield [var(6, 0, k) for k in range(n + gates + 1)]
    for row, bit in rows:
        for source in range(n + gates + 1):
            select = var(6, 0, source)
            if source < n:
                if bool(row >> source & 1) != bit:
                    yield [-select]
            elif source < n + gates:
                yield [-select, lit(var(3, source - n, row), bit)]
            elif bit:
                yield [-select]
    if gates:
        yield [var(6, 0, n + gates - 1), var(7, gates - 1, 0)]

    for j in range(gates):
        pad = var(7, j, 0)
        group = (var(0, j, 2), var(1, j, n + j), var(2, j, n + j))
        for v in group:
            yield [-pad, v]
        for v in group:
            yield [pad, -v]
    for j in range(gates - 1):
        yield [-var(7, j + 1, 0), var(7, j, 0)]
    for j in range(gates):
        for i in range(j):
            yield [-var(7, i, 0), -var(1, j, n + i)]
            yield [-var(7, i, 0), -var(2, j, n + i)]
    for j in range(gates):
        for k in range(n + j + 1):
            for l in range(k + 1):
                yield [-var(1, j, k), -var(2, j, l), var(7, j, 0)]
    for j in range(gates - 1):
        yield [
            var(side, k, n + j) for side in (1, 2) for k in range(j + 1, gates)
        ] + [var(7, j, 0)]

    for j in range(gates - 1):
        base = [var(7, j, 0), var(1, j + 1, n + j), var(2, j + 1, n + j)]
        for a in range(n + j + 1):
            for b in range(a):
                yield [-var(1, j, a), -var(1, j + 1, b)] + base
            first = [-var(1, j, a), -var(1, j + 1, a)]
            for c in range(n + j + 1):
                for d in range(c):
                    yield first + [-var(2, j, c), -var(2, j + 1, d)] + base
                second = first + [-var(2, j, c), -var(2, j + 1, c)]
                yield second + [-var(0, j, 1)] + base
                yield second + [-var(0, j + 1, 0)] + base


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left", type=int)
    parser.add_argument("right", type=int)
    parser.add_argument("mask", type=int)
    parser.add_argument("gates", type=int)
    parser.add_argument("output", type=Path)
    a = parser.parse_args()
    clauses = list(encode(a.left, a.right, a.mask, a.gates))
    with a.output.open("w") as out:
        var_bound = max(abs(v) for c in clauses for v in c)
        print(f"p cnf {var_bound} {len(clauses)}", file=out)
        for c in clauses:
            print(*c, 0, file=out)


if __name__ == "__main__":
    main()
