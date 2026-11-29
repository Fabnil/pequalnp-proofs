"""Insert checked signature-collision pruning in L48488FastLookup.lean."""

import argparse
from pathlib import Path


SCRATCH = Path(__file__).resolve().parent
NAMESPACE = "PEqualNP.Outside.L_meta_48488"
INCLUDES = (
    "WireSignatures48488.inc", "SignatureCross48488.inc", "SignatureGuards48488.inc",
    "SignaturePairCodes48488.inc", "SignatureDag48488.inc",
)


def replace_once(text, original, updated):
    if text.count(original) != 1:
        raise ValueError(f"Expected one occurrence of {original!r}")
    return text.replace(original, updated, 1)


def patch_children(text):
    text = replace_once(text, "        (treeBlockF 0 n (fun a =>\n", """        (forceW (sigDagPos mask goal ws) (fun pos =>
          forceW (sigDagNeg mask goal ws) (fun neg =>
          treeBlockF 0 n (fun a =>
""")
    text = replace_once(text, "            treeBlockF 0 4 (fun op =>\n", """            forceW (sigDagCode mask pos neg n a b) (fun code =>
            treeBlockF 0 4 (fun op =>
""")
    text = replace_once(text,
        "                        (forceWs (insertSortedF z", "                        (Bool.rec\n"
        "                          (forceWs (insertSortedF z")
    text = replace_once(text,
        "                          Bool.rec (ref tok ch) true (dagLocalF mask goal (bounds tok) ch)))\n",
        "                          sigDagLocalF mask goal (bounds tok) ch (ref tok ch)))\n"
        "                          true (sigPairPrune code op keep))\n")
    text = replace_once(text, "                  true (Nat.beq z 0))))))\n",
        "                  true (Nat.beq z 0)))))))))\n")
    text = replace_once(text, "  simp only [lenN_eq, memN_eq, treeBlockF_eq]\n",
        "  simp only [forceW_eq, lenN_eq, memN_eq, treeBlockF_eq]\n")
    text = replace_once(text, "        simp only [binOpF_eq, forceW_eq]\n",
        "        simp only [binOpF_eq]\n")
    text = replace_once(text, "              dagLocalF_eq (hgoals (makeToken a b op keep)), localOr]\n",
        "              sigDagLocalF_eq (hgoals (makeToken a b op keep)), localOr]\n")
    text = replace_once(text,
        "            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1\n",
        "            cases ha : Nat.beq (keep &&& 1) 1 <;> cases hb : Nat.beq ((keep >>> 1) &&& 1) 1\n")
    return replace_once(text, "            all_goals rfl\n", """            all_goals try rfl
            all_goals simp only [Bool.false_or, sigNatSub_eq]
            all_goals
              let x := ws.getD a 0
              let y := ws.getD b 0
              let z := binOp mask op x y
              let ch := (fuel - 1, insertSorted z (dropVal (!(Nat.beq (keep &&& 1) 1)) x
                (dropVal (!(Nat.beq ((keep >>> 1) &&& 1) 1)) y ws)), (z, x, y) :: hist)
              have eq := sigDagPrune_or_eq mask goal a b op keep (fuel - 1) ws ((z, x, y) :: hist)
                (bounds (makeToken a b op keep)) (ref (makeToken a b op keep) ch)
              simpa only [ch, x, y, z, ha, hb, Bool.not_true, Bool.not_false] using eq
""")


def patch(text):
    start = text.index("\ndef dagCheckChildrenF ")
    stop = text.index("\ndef dagCheckNodeF ", start)
    collision = (SCRATCH.parent / "collision-checker-48488" / "Collision48488.inc").read_text()
    included = [collision.split("\ndef wireDisagreements ", 1)[0]]
    signatures, *rest = [(SCRATCH / name).read_text() for name in INCLUDES]
    definitions = signatures.split("\ntheorem wireSig_lt ", 1)[0]
    occupancy = signatures.split("\n/-- Bit `s` records ", 1)[1]
    occupancy = ("\n/-- Bit `s` records " + occupancy).split("\ntheorem sigOccupied_testBit_of_bound ", 1)[0]
    included += [definitions + occupancy, *rest]
    return text[:start] + "\n" + "\n\n".join(included) + "\n" + patch_children(text[start:stop]) + text[stop:]


def generic_source(text):
    stop = text.index("\ntheorem image_dropIf ")
    text = replace_once(text[:stop], "import PEqualNP.Defs\n",
        "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
        "import PEqualNP.Defs.MetaComplexityLgpMono\n")
    return text.rstrip() + (
        f"\n\n#print axioms {NAMESPACE}.dagCheckChildrenF_eq\n\nend {NAMESPACE}\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--generic", action="store_true", help="Emit only generic lemmas for a narrow Lean check")
    args = parser.parse_args()
    original = args.source.read_text()
    updated = patch(original)
    args.output.write_text(generic_source(updated) if args.generic else updated)
    print(f"Full candidate: {len(updated.encode())} bytes ({len(updated.encode()) - len(original.encode()):+}).")
