"""Materialize a DAG node's incoming state once before checking its moves."""

import argparse
from pathlib import Path


NAMESPACE = "PEqualNP.Outside.L_meta_48488"

FORCE_HIST = """def forceHist {α : Type} (hist : List (Nat × Nat × Nat))
    (k : List (Nat × Nat × Nat) → α) : α :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → α) → α) (fun k => k [])
    (fun entry _ next k =>
      match entry with
      | (z, x, y) =>
        forceW z (fun z' =>
          forceW x (fun x' =>
            forceW y (fun y' => next (fun rest => k ((z', x', y') :: rest))))))
    hist) k

theorem forceHist_eq {α : Type} (hist : List (Nat × Nat × Nat))
    (k : List (Nat × Nat × Nat) → α) : forceHist hist k = k hist := by
  induction hist generalizing k with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨z, x, y⟩ := entry
    change forceW z (fun z' => forceW x (fun x' => forceW y (fun y' =>
      forceHist rest (fun tail => k ((z', x', y') :: tail))))) = _
    simp only [forceW_eq, ih]

"""

OLD_BRANCH = "  | some st => dagCheckChildrenF mask goal bounds (ref (Nat.add i 1)) st\n"
NEW_BRANCH = """  | some (fuel, ws, hist) =>
    forceW fuel (fun remaining =>
      forceWs ws (fun words =>
        forceHist hist (fun history =>
          dagCheckChildrenF mask goal bounds (ref (Nat.add i 1)) (remaining, words, history))))
"""

OLD_PROOF = "  | some st => exact dagCheckChildrenF_eq hgoals _ st\n"
NEW_PROOF = """  | some st =>
    obtain ⟨fuel, ws, hist⟩ := st
    simp only [forceW_eq, forceWs_eq, forceHist_eq]
    exact dagCheckChildrenF_eq hgoals _ (fuel, ws, hist)
"""


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return text.replace(old, new, 1)


def patch(text):
    text = replace_once(text, "\ndef checkNodeViaF ", "\n" + FORCE_HIST + "def checkNodeViaF ")
    text = replace_once(text, OLD_BRANCH, NEW_BRANCH)
    return replace_once(text, OLD_PROOF, NEW_PROOF)


def generic_source(text):
    stop = text.index("\ntheorem image_dropIf ")
    text = replace_once(
        text[:stop], "import PEqualNP.Defs\n",
        "import Mathlib.Data.Fintype.Pi\nimport PEqualNP.Defs.MetaComplexityLgpMono\n",
    )
    return text.rstrip() + (
        f"\n\n#print axioms {NAMESPACE}.checkNodeViaF_eq\n\nend {NAMESPACE}\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--generic", action="store_true", help="Emit a proof-only narrow Lean check")
    args = parser.parse_args()
    original = args.source.read_text()
    updated = patch(original)
    text = generic_source(updated) if args.generic else updated
    args.output.write_text(text)
    print(f"Wrote {len(text.encode())} bytes. Full file delta: {len(updated.encode()) - len(original.encode()):+} bytes.")
