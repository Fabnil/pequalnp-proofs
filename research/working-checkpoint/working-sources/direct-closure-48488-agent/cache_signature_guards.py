"""Share verified low-bit stripes in the 48488 collision checker."""
from pathlib import Path
import sys

from direct_projection_48488 import replace_once


def patch(text: str) -> str:
    begin = text.index("\ndef sigBitGuard ")
    end = text.index("\ndef sigPatternGuard ", begin)
    expected = [sum(1 << k for k in range(512) if not (k >> i & 1)) for i in range(9)]
    table = ", ".join(hex(n) for n in expected)
    helper = f"""def sigStripeTable : List Nat := [{table}]

theorem sigStripeTable_eq : ∀ i : Fin 9,
    getDN sigStripeTable i.val = sigZeroStripe i.val (9 - (i.val + 1)) := by decide +kernel

def sigStripeCached (width i : Nat) : Nat :=
  Bool.rec (sigZeroStripe i (width - (i + 1))) (getDN sigStripeTable i) (Nat.blt i 9)

theorem sigStripeCached_sound {{width i v : Nat}}
    (hit : (sigStripeCached width i).testBit v = true) : v.testBit i = false := by
  unfold sigStripeCached at hit
  cases hi : Nat.blt i 9 with
  | false =>
    rw [hi] at hit
    exact sigZeroStripe_sound hit
  | true =>
    rw [hi] at hit
    change (getDN sigStripeTable i).testBit v = true at hit
    have exactIndex : i < 9 := Nat.blt_eq.mp hi
    rw [sigStripeTable_eq ⟨i, exactIndex⟩] at hit
    exact sigZeroStripe_sound hit

def sigBitGuard (width i : Nat) (on : Bool) : Nat :=
  let zeros := sigStripeCached width i
  Bool.rec zeros (zeros <<< (1 <<< i)) on

theorem sigBitGuard_sound {{width i v : Nat}} {{on : Bool}}
    (hit : (sigBitGuard width i on).testBit v = true) : v.testBit i = on := by
  cases on
  · exact sigStripeCached_sound hit
  · change ((sigStripeCached width i) <<< (1 <<< i)).testBit v = true at hit
    rw [Nat.testBit_shiftLeft] at hit
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Bool.and_eq_true, decide_eq_true_eq] at hit
    calc
      v.testBit i = (2^i + (v - 2^i)).testBit i := by
        congr 1
        have ge := hit.1
        omega
      _ = !(v - 2^i).testBit i := Nat.testBit_two_pow_add_eq _ _
      _ = true := by simp [sigStripeCached_sound hit.2]
"""
    text = text[:begin] + "\n" + helper + text[end:]
    helpers = """private theorem sigGuard0 (width a b : Nat) :
    (sigStripeCached width a &&& sigStripeCached width b) = sigPatternGuard width a b 0 := rfl
private theorem sigGuard1 (width a b : Nat) :
    ((sigStripeCached width a <<< (1 <<< a)) &&& sigStripeCached width b) = sigPatternGuard width a b 1 := rfl
private theorem sigGuard2 (width a b : Nat) :
    (sigStripeCached width a &&& (sigStripeCached width b <<< (1 <<< b))) = sigPatternGuard width a b 2 := rfl

"""
    text = replace_once(text, "\ndef sigPairCode ", "\n" + helpers + "def sigPairCode ")
    text = replace_once(text,
        "    forceW (sigPatternGuard width a b 0) fun g0 =>\n"
        "    forceW (sigPatternGuard width a b 1) fun g1 =>\n"
        "    forceW (sigPatternGuard width a b 2) fun g2 =>\n",
        "    forceW (sigStripeCached width a) fun sa =>\n"
        "    forceW (sigStripeCached width b) fun sb =>\n"
        "    forceW (sa &&& sb) fun g0 =>\n"
        "    forceW ((sa <<< va) &&& sb) fun g1 =>\n"
        "    forceW (sa &&& (sb <<< vb)) fun g2 =>\n")
    return replace_once(text, "simp only [sigPairCode, ab, ite_true, forceW_eq, Nat.testBit_or, sigUnit_testBit,",
        "simp only [sigPairCode, ab, ite_true, forceW_eq, sigGuard0, sigGuard1, sigGuard2, Nat.testBit_or, sigUnit_testBit,")


if __name__ == "__main__":
    src, dest = map(Path, sys.argv[1:3])
    original = src.read_text()
    edited = patch(original)
    delta = len(edited.encode()) - len(original.encode())
    if "--generic" in sys.argv[3:]:
        edited = edited[:edited.index("\ndef sigDagPos ")]
        edited = replace_once(edited, "import PEqualNP.Defs\n",
            "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
            "import PEqualNP.Defs.MetaComplexityLgpMono\n")
        edited = edited.rstrip() + "\nend PEqualNP.Outside.L_meta_48488\n"
    dest.write_text(edited)
    print(f"{len(edited.encode())} bytes, full file delta {delta:+d}")
