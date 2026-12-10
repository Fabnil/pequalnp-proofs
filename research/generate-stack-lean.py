"""Generate Lean bit-vector certificates for the finite four-status reduction."""

from argparse import ArgumentParser
from runpy import run_path


HERE = __file__.rsplit("/", 1)[0]
small = run_path(f"{HERE}/check-local-quantifier-stack.py")
REMAINING = small["SURVIVORS"]


def list_pairs(rows):
    return "[" + ", ".join(f"({a}, {b})" for a, b in rows) + "]"


def make_anf(inputs):
    size = 1 << inputs
    print(f"private def anf{inputs} (r0 : BitVec {size}) : BitVec {size} :=")
    for j in range(inputs):
        stride = 1 << j
        mask = sum(1 << p for p in range(size) if p & stride)
        print(f"  let r{j+1} := r{j} ^^^ ((r{j} <<< {stride}) &&& 0x{mask:x}#{size})")
    print(f"  r{inputs}\n")


def bad_mask(inputs, row):
    size = 1 << inputs
    return sum(1 << p for p in range(size) if bin(p).count("1") > 3 or p & ((1 << row) - 1))


def make_case(codes, projected):
    name = ("projected" if projected else "full") + "_" + "_".join(map(str, codes))
    ins, outs, pairs, assignments = small["interface"](codes, projected)
    size = 1 << ins
    names = [f"u{i}" for i in range(outs)]
    terms = [f"((anf{ins} {u} &&& 0x{bad_mask(ins, i):x}#{size}) == 0#{size})" for i, u in enumerate(names)]
    calls = " ".join(names)
    terms.append(f"ordered (read{outs} {calls}) {list_pairs(pairs)}")
    terms.append(f"agrees (read{outs} {calls}) {list_pairs(assignments)}")
    print(f"theorem {name} ({calls} : BitVec {size}) :")
    print("    (" + " &&\n      ".join(terms) + ") = false := by")
    readers = "read4, read3" if outs == 4 else "read3"
    print(f"  simp only [anf{ins}, {readers}, agrees, ordered, List.all_cons, List.all_nil, Bool.and_true]")
    print("  bv_decide (config := { timeout := 30 })\n")
    return name


def header():
    print("""import Mathlib

namespace PEqualNP.Research.QuantifierStackCertificate

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

private def read3 {w : ℕ} (u0 u1 u2 : BitVec w) (p : ℕ) : BitVec 3 :=
  (BitVec.ofBool (u2.getLsbD p)).append
    ((BitVec.ofBool (u1.getLsbD p)).append (BitVec.ofBool (u0.getLsbD p)))

private def read4 {w : ℕ} (u0 u1 u2 u3 : BitVec w) (p : ℕ) : BitVec 4 :=
  (BitVec.ofBool (u3.getLsbD p)).append (read3 u0 u1 u2 p)

private def agrees {w : ℕ} (read : ℕ → BitVec w) (assignments : List (ℕ × ℕ)) : Bool :=
  assignments.all fun (p, q) => read p == BitVec.ofNat w q

private def ordered {w : ℕ} (read : ℕ → BitVec w) (pairs : List (ℕ × ℕ)) : Bool :=
  pairs.all fun (p, q) => (read p).ule (read q)
""")
    make_anf(7)
    make_anf(8)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    header()
    if args.smoke:
        names = [make_case((0, 1, 2, 4), projected=True), make_case((0, 1, 3, 6), projected=False)]
    else:
        names = [make_case(c, projected=True) for c in small["live_codes"]() if c not in REMAINING]
        names.extend(make_case(c, projected=False) for c in sorted(REMAINING) if c[0] < 8)
    print("end PEqualNP.Research.QuantifierStackCertificate\n")
    for name in names:
        print("#print axioms PEqualNP.Research.QuantifierStackCertificate." + name)
