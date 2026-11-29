from itertools import product
from pathlib import Path
import re
import subprocess
import sys

N = 31
ALL = (1 << N) - 1
INCIDENCE = 1141899472
CONICS = [(197201, 437142021), (427073, 939821325), (3309825, 537274663)]
HERE = Path(__file__).resolve().parent


def shift(mask, step):
    return ((mask << step) | (mask >> (N - step))) & ALL


def indices(mask):
    return [i for i in range(N) if mask & (1 << i)]


def transpose(a, b):
    def reverse(mask):
        return sum(1 << (-i % N) for i in indices(mask))

    return reverse(b), reverse(a)


def cover_formula():
    bases = CONICS + [transpose(*base) for base in CONICS]
    rects = [(shift(a, t), shift(b, t)) for a, b in bases for t in range(N)]
    names = [f"r{i}" for i in range(len(rects))]
    assert len(set(rects)) == len(rects)
    for rows, cols in rects:
        assert all(not cols & shift(INCIDENCE, i) for i in indices(rows))

    def either(terms):
        return "(or " + " ".join(terms) + ")" if terms else "false"

    def card(relation, limit, terms):
        return f"((_ at-{relation} {limit}) " + " ".join(terms) + ")"

    def points(axis, value):
        return [name for name, r in zip(names, rects) if r[axis] & (1 << value)]

    formula = ["(set-logic QF_FD)", "(set-option :timeout 14500)", "(declare-const wide Bool)"]
    formula += [f"(declare-const {name} Bool)" for name in names]
    formula += [f"(assert {card(relation, 19, names)})" for relation in ("least", "most")]
    for name in names[3 * N:]:
        formula.append(f"(assert (or wide (not {name})))")

    for i, j in product(range(N), repeat=2):
        if shift(INCIDENCE, i) & (1 << j):
            continue
        covering = [name for name, (a, b) in zip(names, rects) if a & (1 << i) and b & (1 << j)]
        assert covering
        formula.append(f"(assert {either(covering)})")

    for i in range(N):
        formula.append(f"(assert {card('least', 3, points(0, i))})")
        formula.append(f"(assert {card('least', 3, points(1, i))})")
        formula.append(f"(assert (or wide {card('least', 5, points(1, i))}))")

    for h in range(len(bases)):
        start = h * N
        formula.append(f"(assert (or {either(names[:start])} (not {either(names[start:start+N])}) {names[start]}))")

    for label, assumption in (("CONICS", "(not wide)"), ("MIXED", "wide")):
        formula += [
            f'(echo "{label}")',
            f"(check-sat-assuming ({assumption}))",
            "(get-info :reason-unknown)",
            "(get-value (" + " ".join(names) + "))",
        ]
    return rects, "\n".join(formula + ["(exit)", ""])


def verified_cover(rects):
    if len(rects) > 19:
        return False
    for i in range(N):
        covered = 0
        for rows, cols in rects:
            if rows & (1 << i):
                covered |= cols
        if covered != (ALL ^ shift(INCIDENCE, i)):
            return False
    return True


def main():
    rects, formula = cover_formula()
    (HERE / "L10009OrbitCover.smt2").write_text(formula)
    try:
        run = subprocess.run(
            ["z3", "-smt2", "-in", "-memory:192", "-T:31"], input=formula,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=33, check=False,
        )
        output = run.stdout
    except subprocess.TimeoutExpired as error:
        print("HARD WALL TIMEOUT")
        output = (error.stdout or b"").decode()
    (HERE / "L10009OrbitCover.log").write_text(output)
    for label, segment in zip(("CONICS", "MIXED"), re.split(r"(?m)^CONICS$|^MIXED$", output)[1:]):
        status = re.search(r"(?m)^(sat|unsat|unknown|timeout)$", segment)
        reason = re.search(r"\(:reason-unknown [^)]+\)", segment)
        print(label, status.group() if status else "missing decision", reason.group() if reason else "")
        if status and status.group() == "sat":
            chosen = [rects[int(i)] for i in re.findall(r"\(r(\d+) true\)", segment)]
            assert verified_cover(chosen), chosen
            witness = "\n".join(f"{a} {b}" for a, b in chosen)
            (HERE / f"L10009OrbitCover-{label}.txt").write_text(witness + "\n")
            print(witness)
    if "(error" in output:
        for line in output.splitlines():
            if line.startswith("(error") and "model is not available" not in line:
                print(line, file=sys.stderr)


if __name__ == "__main__":
    main()
