"""Add a certified shortcut when every missing projected wire needs one gate."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def replace_once(text: str, needle: str, new: str) -> str:
    if text.count(needle) != 1:
        raise ValueError(f"expected one match: {needle!r}")
    return text.replace(needle, new, 1)


def patch(text: str) -> str:
    helper = (HERE / "DirectProjection48488.inc").read_text()
    text = replace_once(text, "\ndef boundCloses (target", "\n"+helper+"def boundCloses (target")
    text = replace_once(text, "if Nat.blt (start.length + rem) lower then\n            forceWs (recipeClose",
        "if Nat.blt (start.length + rem) lower then\n            if directRecipe cut stock hist start then true else\n"
        "            forceWs (recipeClose")
    begin = text.index("  split at scan <;> try contradiction\n", text.index("\ntheorem boundCloses_sound"))
    end = text.index("\ntheorem knownCloses_sound ",begin)
    text = text[:begin] + """  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have finish (xs : List Nat) (hbuild : BuildsBin cut stock xs)
      (hsrc : ∀ w ∈ ws, Avail (xs ++ stock) (canon cut w))
      (hlen : xs.length + (fuel - flatCount cut ws) < lower) : False := by
    obtain ⟨ys, hylen, hybd, hyhit⟩ :=
      maskedBuildBin sub hgnf hlive (xs ++ stock) (fun w hw => hsrc w (List.mem_toFinset.mp hw))
    rw [← flatCount_card cut nd] at hylen
    have hfinal : Avail ((xs ++ ys) ++ stock) bgoal := by
      rw [← hgeq]
      exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
    have heno := hlow (xs ++ ys) (builds_append hbuild hybd) hfinal
    simp only [List.length_append] at heno
    omega
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rename_i hlen
  split at scan
  · rename_i hDirect
    exact finish _ (directRecipe_builds hDirect) (recipeStart_covers cut stock ws) (Nat.blt_eq.mp hlen)
  · split at scan <;> try contradiction
    simp only [Bool.and_eq_true, Nat.blt_eq] at scan
    exact finish _ (replayRec_builds cut _ hist.reverse stock)
      (fun w hw => availB_spec.mp (List.all_eq_true.mp scan.2 w hw)) scan.1
""" + text[end:]
    text = replace_once(text,
        "          (forceWs (recipeCloseF cut stock hist start) (fun needed =>",
        "          (Bool.rec (forceWs (recipeCloseF cut stock hist start) (fun needed =>")
    text = replace_once(text,
        "              (Nat.blt (Nat.add (lenN needed) rem) lower)))\n",
        "              (Nat.blt (Nat.add (lenN needed) rem) lower))) true\n"
        "            (directRecipe cut stock hist start))\n")
    text = replace_once(text,
        "    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower\n      · rfl\n      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl",
        "    · cases directRecipe cut stock hist (recipeStart cut stock ws)\n"
        "      · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length +"
        " (fuel - flatCount cut ws)) lower\n"
        "        · rfl\n"
        "        · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws))"
        " hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl\n"
        "      · rfl")
    return text


if __name__ == "__main__":
    src, dest = map(Path, sys.argv[1:3])
    text = patch(src.read_text())
    if "--generic" in sys.argv[3:]:
        text = text[:text.index("\ndef knownClosesF ")]
        text = text.replace("import PEqualNP.Defs\n",
            "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
            "import PEqualNP.Defs.MetaComplexityLgpMono\n", 1)
        text += "\nend PEqualNP.Outside.L_meta_48488\n"
    dest.write_text(text)
    print(f"{len(text.encode())} bytes")
