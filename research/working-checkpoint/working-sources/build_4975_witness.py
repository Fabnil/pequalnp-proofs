"""Extract the checked promised circuit from PR 50344 for the distinct dual statement."""
from pathlib import Path
import subprocess

TMP = Path(__file__).resolve().parent
diff = TMP / "desk-roadmap14.6920s7yx/PR50344.readonly.diff"
source = "".join(line[1:] for line in diff.read_text().splitlines(keepends=True)
                 if line.startswith("+") and not line.startswith("+++"))
blob = subprocess.check_output(["git", "hash-object", "--stdin"],
                               input=source.encode()).decode().strip()
assert blob == "cba0db5bada49a2f361ffd3b4d0a9e116b877f18"


def remove(source, first, last):
    begin = source.index(first)
    end = source.index(last, begin + len(first))
    return source[:begin] + source[end:]


source = remove(source, "\ndef NewWant : Prop", "\ntheorem input_pair")
source = remove(source, "\ntheorem refuteOfSmall", "\nend Refute2003")
source = source.replace("def Want : Prop := NewWant\n\n", "", 1)
source = remove(source, "\ntheorem refuteOfAffine ", "\nend Physical")
begin = source.index("\ntheorem refuteOfAffinePromised")
end = source.index("\nend Refute2003", begin)
old_proof = source[begin:end].split("  intro X Y hY\n", 1)[1]
header = """
theorem affineGoodForAll {K : Type} [Field K] [Fintype K]
    (lab : Label K ≃ Fin n) (aff : Code (n+n) Signal) (q : Nat) (positive : 1 ≤ q)
    (promise : ∀ X Y : Finset (Fin n), Y.card ≤ q →
      (Y.card ≤ 1 ∨ ¬affineHit (fun p => lab p ∈ X) (fun l => lab l ∈ Y)) →
      Good (physicalSem (input X Y)) (Machine.empty (n+n)) aff (fun t a =>
        Truth t (input X Y) a (affineHit (fun p => lab p ∈ X) (fun l => lab l ∈ Y)))) :
    ∀ X Y : Finset (Fin n), Y.card ≤ q →
      Good (physicalSem (input X Y)) (Machine.empty (n+n)) aff (fun t a =>
        Truth t (input X Y) a (affineHit (fun p => lab p ∈ X) (fun l => lab l ∈ Y))) := by
  intro X Y hY
"""
source = source[:begin] + header + old_proof + source[end:]
source = source[:source.index("\ntheorem solve : Want := by")]
source = source.replace("PEqualNP.Outside.L_meta_2003", "PEqualNP.Outside.L_meta_4975")
source = source.replace("-- Adapts the checked project witness L_meta_3259, pull request 45056.",
    "-- The affine promised circuit is adapted from ceyirelehe47, pull request 50344.\n"
    "-- That construction also adapts the checked witness from pull request 45056.")
source += (TMP / "PromisedIncidence4975.inc").read_text()
(TMP / "L4975Witness.lean").write_text(source)
print(f"{len(source.encode())} bytes")
