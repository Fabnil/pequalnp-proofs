"""Bounded numerical search for dirty top-form circuits and L-meta-8387 violations."""

import argparse
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
C6 = [(0, 3), (0, 5), (1, 3), (1, 4), (2, 4), (2, 5)]
THETA = [(0, 5), (0, 6), (0, 7), (1, 5), (2, 6), (3, 7), (1, 4), (2, 4), (3, 4)]


def hit(row, edge_masks):
    return any(row & edge == edge for edge in edge_masks)


def bv(value, width):
    return f"(_ bv{value} {width})"


def expr(op, *args):
    return f"({op} {' '.join(args)})"


def Or(args):
    return expr("or", *args) if args else "false"


def And(args):
    return expr("and", *args) if args else "true"


def eq(a, b):
    return expr("=", a, b)


def named(name, ty, body):
    return f"(define-fun {name} () {ty} {body})"


def bit(word, position):
    return eq(f"((_ extract {position} {position}) {word})", "#b1")


def single(word, n):
    return Or([eq(word, bv(1 << i, n)) for i in range(n)])


def count(terms, bits):
    return expr("bvadd", bv(0, bits), *[expr("ite", t, bv(1, bits), bv(0, bits)) for t in terms])


def emit(N, K, EDGES, min_junk, *, c6_symmetry=False, violation_only=False):
    edge_masks = [(1 << a) | (1 << b) for a, b in EDGES]
    negative = [
        row for row in range(1 << N)
        if not hit(row, edge_masks)
        and all(hit(row | (1 << u), edge_masks) for u in range(N) if not (row >> u) & 1)
    ]
    rows = edge_masks + negative
    width = len(rows)
    index_bits = (N + K - 1).bit_length()
    count_bits = (2 * K + len(EDGES) + N // 2).bit_length()
    src = [bv(sum(1 << j for j, row in enumerate(rows) if (row >> i) & 1), width)
           for i in range(N)]
    supports = [bv(1 << i, N) for i in range(N)]
    cones = [bv(0, K) for _ in range(N)]
    or_cones = [bv(0, K) for _ in range(N)]
    negative_mask = ((1 << width) - 1) ^ ((1 << len(EDGES)) - 1)
    lines = [
        "(set-logic QF_BV)",
        "(set-option :timeout 17000)",
        "(set-option :parallel.enable false)",
    ]

    def assertion(predicate):
        lines.append(f"(assert {predicate})")

    def select(name, selector, candidates, bits):
        lines.append(f"(declare-const {name} (_ BitVec {bits}))")
        for j, candidate in enumerate(candidates):
            assertion(expr("=>", eq(selector, bv(j, index_bits)), eq(name, candidate)))

    for i in range(K):
        a, b, op = f"a{i}", f"b{i}", f"and{i}"
        lines.extend([f"(declare-const {a} (_ BitVec {index_bits}))",
                      f"(declare-const {b} (_ BitVec {index_bits}))", f"(declare-const {op} Bool)"])
        assertion(expr("bvult", a, b))
        assertion(expr("bvult", b, bv(N + i, index_bits)))
        for port, p in ((a, "l"), (b, "r")):
            select(f"{p}val{i}", port, src, width)
            select(f"{p}sup{i}", port, supports, N)
            select(f"{p}dep{i}", port, cones, K)
            select(f"{p}ors{i}", port, or_cones, K)
        lines.extend([
            named(f"out{i}", f"(_ BitVec {width})",
                  expr("ite", op, expr("bvand", f"lval{i}", f"rval{i}"),
                       expr("bvor", f"lval{i}", f"rval{i}"))),
            named(f"dep{i}", f"(_ BitVec {K})", expr("bvor", f"ldep{i}", f"rdep{i}")),
            named(f"allDep{i}", f"(_ BitVec {K})", expr("bvor", f"dep{i}", bv(1 << i, K))),
            named(f"sup{i}", f"(_ BitVec {N})",
                  expr("ite", op, bv(0, N), expr("bvor", f"lsup{i}", f"rsup{i}"))),
            named(f"ors{i}", f"(_ BitVec {K})",
                  expr("ite", op, bv(0, K), expr("bvor", bv(1 << i, K), f"lors{i}", f"rors{i}"))),
            named(f"clean{i}", "Bool", eq(expr("bvand", f"out{i}", bv(negative_mask, width)), bv(0, width))),
            named(f"top{i}", "Bool", And([op, f"clean{i}"])),
            named(f"junk{i}", "Bool", And([op, expr("not", f"clean{i}")])),
            named(f"orN{i}", "Bool", And([expr("not", op), expr("not", f"clean{i}")])),
            named(f"centreless{i}", "Bool",
                  And([f"top{i}", Or([eq(f"lsup{i}", bv(0, N)), eq(f"rsup{i}", bv(0, N))])])),
        ])
        for j in range(i):
            assertion(expr("not", And([f"top{j}", op, bit(f"dep{i}", j)])))
        src.append(f"out{i}")
        supports.append(f"sup{i}")
        cones.append(f"allDep{i}")
        or_cones.append(f"ors{i}")

    assertion(eq(f"out{K-1}", bv((1 << len(EDGES)) - 1, width)))
    if c6_symmetry:
        # One representative first operand pair for each distance in the cycle.
        assertion(eq("a0", bv(0, index_bits)))
        assertion(Or([eq("b0", bv(i, index_bits)) for i in (1, 3, 4)]))
    for wire in range(N + K - 1):
        assertion(Or([eq(f"{p}{i}", bv(wire, index_bits))
                      for i in range(max(0, wire - N + 1), K) for p in ("a", "b")]))
    junk = [f"junk{i}" for i in range(K)]
    assertion(Or(junk) if min_junk == 1 else expr("bvule", bv(min_junk, count_bits), count(junk, count_bits)))
    names = " ".join(f"{p}{i}" for i in range(K) for p in ("and", "a", "b"))
    if not violation_only:
        lines.extend(["(check-sat)", f"(get-value ({names}))"])

    for i, (a, b) in enumerate(EDGES):
        witness = []
        for j in range(K):
            witness.append(And([f"top{j}", Or([
                And([bit(f"lsup{j}", a), bit(f"rsup{j}", b)]),
                And([bit(f"lsup{j}", b), bit(f"rsup{j}", a)]),
            ])]))
        lines.append(named(f"uncovered{i}", "Bool", expr("not", Or(witness))))

    for i in range(K):
        used = []
        for j in range(i + 1, K):
            used.append(And([f"top{j}", Or([
                And([bit(f"lors{j}", i), single(f"rsup{j}", N)]),
                And([bit(f"rors{j}", i), single(f"lsup{j}", N)]),
            ])]))
        lines.append(named(f"lam{i}", "Bool", And([
            f"orN{i}", expr("not", eq(f"lsup{i}", bv(0, N))),
            expr("not", eq(f"rsup{i}", bv(0, N))), Or(used),
        ])))

    lhs = expr("bvadd", bv(N // 2, count_bits),
               count([f"uncovered{i}" for i in range(len(EDGES))], count_bits))
    rhs = count([f"{p}{i}" for i in range(K) for p in ("top", "centreless", "junk")] +
                [And([f"orN{i}", expr("not", f"lam{i}")]) for i in range(K)], count_bits)
    assertion(expr("bvult", rhs, lhs))
    lines.extend(["(check-sat)", f"(get-value ({names}))"])
    return rows, "\n".join(lines) + "\n"


def check(title, gates, N, EDGES, min_junk):
    K = len(gates)
    edge_masks = [(1 << a) | (1 << b) for a, b in EDGES]
    truth = [sum(1 << row for row in range(1 << N) if (row >> i) & 1) for i in range(N)]
    target = sum(1 << row for row in range(1 << N) if hit(row, edge_masks))
    supports = [{i} for i in range(N)]
    depends = [set() for _ in range(N)]
    or_deps = [set() for _ in range(N)]
    for j, (op, a, b) in enumerate(gates):
        assert a < b < N + j
        truth.append(truth[a] & truth[b] if op else truth[a] | truth[b])
        supports.append(set() if op else supports[a] | supports[b])
        depends.append({j} | depends[a] | depends[b])
        or_deps.append(set() if op else {j} | or_deps[a] | or_deps[b])
    assert truth[-1] == target
    clean = [not (truth[N+j] & ~target) for j in range(K)]
    tops = {j for j, (op, _, _) in enumerate(gates) if op and clean[j]}
    junk = {j for j, (op, _, _) in enumerate(gates) if op and not clean[j]}
    orN = {j for j, (op, _, _) in enumerate(gates) if not op and not clean[j]}
    assert len(junk) >= min_junk
    assert all(not (tops & (depends[N+j] - {j})) for j, (op, _, _) in enumerate(gates) if op)
    centreless = set()
    star = set()
    lam = set()
    for j in tops:
        _, a, b = gates[j]
        if not supports[a] or not supports[b]:
            centreless.add(j)
        star.update(tuple(sorted((u, v))) for u in supports[a] for v in supports[b])
        for first, opposite in ((a, b), (b, a)):
            if len(supports[opposite]) == 1:
                for i in or_deps[first] & orN:
                    _, x, y = gates[i]
                    if supports[x] and supports[y]:
                        lam.add(i)
    uncovered = set(EDGES) - star
    lhs = len(uncovered) + N // 2
    rhs = len(tops) + len(centreless) + len(junk) + len(orN - lam)
    print(title, gates)
    print("uncovered", sorted(uncovered), "centreless", sorted(centreless),
          "tops", sorted(tops), "junk", sorted(junk), "orN-lam", sorted(orN-lam),
          "lhs", lhs, "rhs", rhs)


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--theta", action="store_true", help="Use theta(3,3,3) at 12 gates with at least two dirty ANDs")
    options.add_argument("--emit-only", action="store_true", help="Write the SMT-LIB input without invoking a solver")
    options.add_argument("--violation-only", action="store_true", help="Search directly for a violation")
    args = options.parse_args()
    n, k, edges, min_junk = (8, 12, THETA, 2) if args.theta else (6, 8, C6, 1)
    path = ROOT / ("ThetaTopForm8387.smt2" if args.theta else "C6TopForm8387.smt2")
    rows, problem = emit(n, k, edges, min_junk, c6_symmetry=not args.theta,
                         violation_only=args.violation_only)
    path.write_text(problem)
    print(f"{len(rows)} care rows in {path}")
    if args.emit_only:
        raise SystemExit(0)
    proc = subprocess.run(["nice", "-n", "12", "z3", "-smt2", str(path)],
                          timeout=39, capture_output=True, text=True)
    print("care rows", rows, "\n", proc.stdout, proc.stderr)
    for title, match in enumerate(re.findall(r"sat\n(\(\(and0.*?\)\))", proc.stdout, re.S)):
        values = dict(re.findall(r"\((and\d+|a\d+|b\d+) (true|false|#[xb][0-9a-f]+)\)", match))
        decode = lambda s: int(s[2:], 16 if s[1] == "x" else 2)
        check(title, [(values[f"and{i}"] == "true", decode(values[f"a{i}"]), decode(values[f"b{i}"]))
                      for i in range(k)], n, edges, min_junk)
