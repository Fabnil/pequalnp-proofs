"""Reuse the generic reference-soundness checker for exact, unsymmetrized links."""
from pathlib import Path
import sys

from direct_projection_48488 import replace_once


def patch(text: str) -> str:
    for first, last in (
        ("def dagRef", "def dagCheckChildren"),
        ("def dagCheckNode", "def dagCheckRoots"),
        ("theorem dagAllNodes", "def isBinary"),
        ("theorem dagRefF_eq", "def treeBlockF"),
        ("theorem dagCheckNodeF_eq", "def dagCheckRootsF"),
        ("theorem lowerDagF", "theorem treeBlockF_at"),
    ):
        start = text.index("\n" + first + " ")
        end = text.index("\n" + last + " ", start)
        text = text[:start] + text[end:]
    helper = """theorem dagRefF_sound (mask goal count : Nat) (states : Nat → Option DagState)
    (links : Nat → Nat → Option Nat) : RefSound mask goal count states
      (dagRefF count states links) := by
  intro parent tok st h
  unfold dagRefF at h
  split at h
  · contradiction
  · rename_i dest hlink
    cases hd : Nat.blt dest count
    · rw [hd] at h
      contradiction
    · rw [hd] at h
      dsimp only at h
      split at h
      · contradiction
      · rename_i saved hstate
        cases hf : Nat.beq saved.1 st.1
        · rw [hf] at h
          contradiction
        · rw [hf] at h
          have eq : saved.2.1 = st.2.1 := by
            change eqListN saved.2.1 st.2.1 = true at h
            rw [eqListN_eq] at h
            exact beq_iff_eq.mp h
          refine ⟨dest, saved, Nat.blt_eq.mp hd, hstate, Nat.beq_eq.mp hf, ?_⟩
          intro k hl
          simpa only [eq] using hl

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) :=
  lowerDagRefF (boundsFor := fun _ _ => bounds) hgm hgnz hcs snd hknown hsub hgoals
    (fun _ _ _ h => h) (dagRefF_sound mask goal count _ links) hroots hnodes

"""
    return replace_once(text, "\ntheorem image_dropIf ", "\n"+helper+"theorem image_dropIf ")


if __name__ == "__main__":
    src, dest = map(Path, sys.argv[1:3])
    original = src.read_text()
    text = patch(original)
    delta = len(text.encode()) - len(original.encode())
    if "--generic" in sys.argv[3:]:
        text = text[:text.index("\ntheorem image_dropIf ")]
        text = replace_once(text, "import PEqualNP.Defs\n",
            "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
            "import PEqualNP.Defs.MetaComplexityLgpMono\n")
        text += "\nend PEqualNP.Outside.L_meta_48488\n"
    dest.write_text(text)
    print(f"{len(text.encode())} bytes, full file delta {delta:+d}")
