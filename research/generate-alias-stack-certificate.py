"""Generate the four finite pending-alias stack certificates."""

from itertools import combinations


def constraints(failed, pending, accepted):
    adjacent = []
    high_rows = []
    scratch_rows = []
    for z in range(2):
        for phase in range(2):
            base = 32 * z + 16 * phase
            for state in range(4 * failed, 4 * accepted + 4):
                point = base + state
                q, local = divmod(state, 4)
                a, b = divmod(local, 2)
                if state < 4 * accepted + 3:
                    adjacent.append((point, point + 1))
                if q == accepted:
                    high_rows.append((point, accepted))
                elif q == failed:
                    high_rows.append((point, pending if z else failed))
                    if z:
                        scratch_rows.append((point, 0))
                elif q == pending:
                    if not z:
                        if not phase:
                            high_rows.append((point, pending))
                            scratch_rows.append((point, a & b))
                        elif a:
                            high_rows.append((point, pending))
                            scratch_rows.append((point, 1))
                        elif not b:
                            high_rows.append((point, failed))
                    elif not a and not b:
                        high_rows.append((point, pending))
                        scratch_rows.append((point, 0))
                    elif a and not b and not phase:
                        high_rows.append((point, accepted))
    return adjacent, high_rows, scratch_rows


def mask(limit, forbid_low=False):
    return sum(1 << p for p in range(64) if bin(p).count("1") > limit or (forbid_low and p & 1))


def generate():
    print("""import Mathlib

namespace PEqualNP.Research.AliasStackCertificate

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private def read2 (lo hi : BitVec 64) (p : ℕ) : BitVec 2 :=
  (BitVec.ofBool (hi.getLsbD p)).append (BitVec.ofBool (lo.getLsbD p))

private def read3 (a lo hi : BitVec 64) (p : ℕ) : BitVec 3 :=
  (read2 lo hi p).append (BitVec.ofBool (a.getLsbD p))

private def ordered {w : ℕ} (read : ℕ → BitVec w) (pairs : List (ℕ × ℕ)) : Bool :=
  pairs.all fun (p, q) => (read p).ule (read q)

private def agrees {w : ℕ} (read : ℕ → BitVec w) (pairs : List (ℕ × ℕ)) : Bool :=
  pairs.all fun (p, q) => read p == BitVec.ofNat w q

private def anf (r0 : BitVec 64) : BitVec 64 :=""")
    for j in range(6):
        stride = 1 << j
        monomials = sum(1 << p for p in range(64) if p & stride)
        print(f"  let r{j + 1} := r{j} ^^^ ((r{j} <<< {stride}) &&& 0x{monomials:x}#64)")
    print("  r6\n")

    def condition(a, lo, hi, f, p, t):
        adjacent, high, scratch = constraints(f, p, t)
        conditions = [f"((anf {lo} &&& 0x{mask(3):x}#64) == 0#64)",
                      f"((anf {hi} &&& 0x{mask(3, True):x}#64) == 0#64)",
                      f"agrees (read2 {lo} {hi}) {high}"]
        if a is not None:
            conditions += [f"((anf {a} &&& 0x{mask(3):x}#64) == 0#64)",
                           f"ordered (read3 {a} {lo} {hi}) {adjacent}",
                           f"agrees (fun i => BitVec.ofBool ({a}.getLsbD i)) {scratch}"]
        else:
            conditions.append(f"ordered (read2 {lo} {hi}) {adjacent}")
        return " &&\n      ".join(conditions)

    names = []
    for f, p, t in combinations(range(4), 3):
        name = f"impossible_{f}_{p}_{t}"
        names.append(name)
        print(f"theorem {name} (a lo hi : BitVec 64) :")
        print("    (" + condition("a", "lo", "hi", f, p, t) + ") = false := by")
        print("  simp only [anf, read2, read3, ordered, agrees, List.all_cons, List.all_nil, Bool.and_true]")
        print("  bv_decide (config := { timeout := 30 })\n")

    # A high-only projection that meets the table. This pinpoints the extra
    # requirement on the scratch row rather than on the high rows alone.
    rows = ("0000111111333333", "0000001111223333", "1111113333333333", "1111112222333333")
    vals = [int(x) for row in rows for x in row]
    nums = [sum(((x >> bit) & 1) << p for p, x in enumerate(vals)) for bit in range(2)]
    lo, hi = [f"0x{x:x}#64" for x in nums]
    print("theorem high_projection_is_possible :")
    print("    (" + condition(None, lo, hi, 0, 1, 3) + ") = true := by")
    print("  decide +kernel\n")
    names.append("high_projection_is_possible")
    for name in names:
        print(f"#print axioms {name}")
    print("\nend PEqualNP.Research.AliasStackCertificate")


if __name__ == "__main__":
    generate()
