"""Check a necessary seven-input, three-output projection for the four-status protocol."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from subprocess import run


SURVIVORS = {
    (0, 1, 3, 6), (1, 2, 3, 6), (1, 2, 3, 7), (4, 5, 7, 10),
    (8, 9, 11, 14), (9, 10, 11, 14), (9, 10, 11, 15),
}


def live_codes():
    for block in range(0, 16, 4):
        for failure, ready, pending in combinations(range(block, block + 4), 3):
            for accepted in range(pending + 1, 16):
                yield failure, ready, pending, accepted


def interface(codes, projected):
    """Return (input bits, output bits, comparisons, prescribed values)."""
    f, n, p, t = codes
    q_bits = 4
    if not projected and f // 8 == t // 8:
        f, n, p, t = (q % 8 for q in codes)
        q_bits = 3

    alphabet = 2 if projected else 4
    width = q_bits - int(projected)
    stride = (1 << q_bits) * alphabet
    alias = alphabet // 2
    pairs, values = [], []
    for phase in range(4):
        start, end = alphabet * f + alias, alphabet * t + alias
        pairs.extend((stride * phase + x, stride * phase + x + 1) for x in range(start, end))
        labels = {start: n if phase == 3 else f, end: t}
        if phase == 0:
            labels[alphabet * n + alias] = p
            labels.update((alphabet * p + a, p) for a in range(alphabet))
        if phase == 1:
            labels[alphabet * p] = f
            labels.update((alphabet * p + a, p) for a in range(alias, alphabet))
        if phase in (2, 3):
            labels[alphabet * n + alias] = n
            labels[alphabet * p + alias] = t if phase == 3 else p
        # Equal adjacent prescribed outputs force the entire interval between them.
        ordered = sorted(labels.items())
        for (x, low), (y, high) in zip(ordered, ordered[1:]):
            if low >> int(projected) == high >> int(projected):
                labels.update((j, low) for j in range(x + 1, y))
        values.extend((stride * phase + x, y >> int(projected)) for x, y in sorted(labels.items()))
    return (4 * stride).bit_length() - 1, width, pairs, values


def smt(codes, projected, timeout_ms):
    inputs, outputs, pairs, values = interface(codes, projected)
    size = 1 << inputs
    lines = ["(set-logic QF_BV)", f"(set-option :timeout {timeout_ms})"]
    monomials = [
        [s for s in range(size) if bin(s).count("1") <= 3 and not s & ((1 << i) - 1)]
        for i in range(outputs)
    ]
    for i, masks in enumerate(monomials):
        lines.extend(f"(declare-const p{i}_{s} Bool)" for s in masks)
    for x in range(size):
        terms = []
        for i in reversed(range(outputs)):
            summands = [f"p{i}_{s}" for s in monomials[i] if s & x == s]
            sign = summands[0] if len(summands) == 1 else "(xor " + " ".join(summands) + ")"
            terms.append(f"(ite {sign} #b1 #b0)")
        lines.append(f"(define-fun value{x} () (_ BitVec {outputs}) (concat {' '.join(terms)}))")
    lines.extend(f"(assert (bvule value{x} value{y}))" for x, y in pairs)
    lines.extend(f"(assert (= value{x} (_ bv{y} {outputs})))" for x, y in values)
    lines.append("(check-sat)")
    return "\n".join(lines) + "\n"


def solve(codes, projected, timeout_ms):
    result = run(["z3", "-in", "-smt2"], input=smt(codes, projected, timeout_ms), capture_output=True,
                 text=True, check=True)
    return codes, result.stdout.strip()


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--timeout-ms", type=int, default=10000)
    parser.add_argument("--codes", nargs=4, type=int)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    cases = list(live_codes()) if args.codes is None else [tuple(args.codes)]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(lambda c: solve(c, True, args.timeout_ms), cases))
    counts = {status: sum(status == r for _, r in results) for status in ("sat", "unsat", "unknown")}
    print(f"Analysed {len(results)} local interfaces: {counts}")
    for code, status in results:
        if status != "unsat":
            print(code, status)
    if args.codes is None:
        assert {code for code, status in results if status == "sat"} == SURVIVORS and not counts["unknown"]
        for code in sorted(SURVIVORS):
            if code[0] < 8:
                _, result = solve(code, False, args.timeout_ms)
                print("Full status projection", code, result)
                assert result == "unsat"
