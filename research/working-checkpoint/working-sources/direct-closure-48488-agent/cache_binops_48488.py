"""Share the pair intersection across its four canonical binary results."""
from pathlib import Path
import sys

from direct_projection_48488 import replace_once


HELPERS = """private def halfMask : Nat := 0x8000000000000000

private theorem halfMask_land {w : Nat} (hw : w < halfMask) : w &&& fullMask = w :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n := 64) (Nat.lt_trans hw (by decide))

private theorem canonFullHalf {w : Nat} (hw : w < halfMask) : canon fullMask w = w := by
  have hn : w ≠ fullMask := Nat.ne_of_lt (Nat.lt_trans hw (by decide))
  have top : (fullMask ^^^ w).testBit 63 = true := by
    rw [Nat.testBit_xor, show fullMask.testBit 63 = true by decide,
      Nat.testBit_lt_two_pow (i := 63) hw]
    decide
  have lt : Nat.blt w (fullMask ^^^ w) = true :=
    Nat.blt_eq.mpr (Nat.lt_of_lt_of_le hw (Nat.ge_two_pow_of_testBit top))
  by_cases hz : w = 0
  · subst w; exact canon_zero _
  · simp only [canon, halfMask_land hw, beq_false_ne hz, beq_false_ne hn, lt,
      Bool.false_or, bsel_true, bsel_false]

private theorem andFullXor {a b : Nat} (ha : a < halfMask) :
    a &&& (fullMask ^^^ b) = a ^^^ (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hmask := congrArg (fun w : Nat => w.testBit i) (halfMask_land ha)
  cases h : a.testBit i <;> cases b.testBit i <;>
    simp_all [Nat.testBit_and, Nat.testBit_xor]

private def cachedBinOp (a b both op : Nat) : Nat :=
  Bool.rec
    (Bool.rec (Bool.rec (Nat.xor b both) (Nat.xor a both) (Nat.beq op 2))
      (Nat.lor a b) (Nat.beq op 1))
    both (Nat.beq op 0)

private theorem cachedBinOp_eq {a b : Nat} (ha : a < halfMask) (hb : b < halfMask) (op : Nat) :
    cachedBinOp a b (a &&& b) op = binOp fullMask op a b := by
  have both : a &&& b < halfMask := Nat.and_lt_two_pow (n := 63) a hb
  unfold cachedBinOp binOp bsel
  rw [andFullXor ha, Nat.and_comm (fullMask ^^^ a) b, andFullXor hb, Nat.and_comm b a]
  rw [canonFullHalf both, canonFullHalf (Nat.or_lt_two_pow (n := 63) ha hb),
    canonFullHalf (Nat.xor_lt_two_pow (n := 63) ha both),
    canonFullHalf (Nat.xor_lt_two_pow (n := 63) hb both)]
  rfl

private def cacheBinOps (mask a b : Nat) (k : (Nat → Nat) → Bool) : Bool :=
  Bool.rec (k (fun op => binOpF mask op a b))
    (forceW (Nat.land a b) (fun both => k (cachedBinOp a b both)))
    (Nat.beq mask fullMask && Nat.blt a halfMask && Nat.blt b halfMask)

private theorem cacheBinOps_eq (mask a b : Nat) (k : (Nat → Nat) → Bool) :
    cacheBinOps mask a b k = k (fun op => binOp mask op a b) := by
  unfold cacheBinOps
  cases hit : Nat.beq mask fullMask && Nat.blt a halfMask && Nat.blt b halfMask
  · exact congrArg k (funext fun op => binOpF_eq mask op a b)
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hit
    rcases hit with ⟨⟨rfl, ha⟩, hb⟩
    rw [forceW_eq]
    exact congrArg k (funext (cachedBinOp_eq ha hb))
"""


def patch(text: str) -> str:
    start = text.index("\ndef dagCheckChildrenF ")
    stop = text.index("\ndef dagCheckNodeF ", start)
    check = text[start:stop]
    check = replace_once(check, """          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            forceW (sigDagCode mask pos neg n a b) (fun code =>
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>""", """          forceW (getDN ws a) (fun x =>
          treeBlockF (Nat.add a 1) n (fun b =>
            forceW (getDN ws b) (fun y =>
            forceW (sigDagCode mask pos neg n a b) (fun code =>
            cacheBinOps mask x y (fun gate =>
            treeBlockF 0 4 (fun op =>
              forceW (gate op) (fun z =>""")
    check = replace_once(check, "true (Nat.beq z 0)))))))))", "true (Nat.beq z 0))))))))))))")
    check = replace_once(check, "[forceW_eq, lenN_eq, memN_eq, treeBlockF_eq]",
                         "[forceW_eq, cacheBinOps_eq, lenN_eq, memN_eq, treeBlockF_eq]")
    check = replace_once(check, "        simp only [binOpF_eq]\n", "")
    return text[:start] + "\n" + HELPERS + check + text[stop:]


def generic_source(text: str) -> str:
    text = text[:text.index("\ntheorem image_dropIf ")]
    text = replace_once(text, "import PEqualNP.Defs\n",
        "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
        "import PEqualNP.Defs.MetaComplexityLgpMono\n")
    return text + "\nend PEqualNP.Outside.L_meta_48488\n"


if __name__ == "__main__":
    source, destination = map(Path, sys.argv[1:3])
    original = source.read_text()
    text = patch(original)
    delta = len(text.encode()) - len(original.encode())
    if "--generic" in sys.argv[3:]:
        text = generic_source(text)
    destination.write_text(text)
    print(f"{len(text.encode())} bytes, full file delta {delta:+d}")
