"""Add certified old-wire collision masks to the fast circuit checker."""

import argparse
from pathlib import Path
import re


SCRATCH = Path(__file__).resolve().parent
NAMESPACE = "PEqualNP.Outside.L_meta_48488"


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return text.replace(old, new, 1)


def replace_section(text, start, stop, transform):
    first = text.index(start)
    last = text.index(stop, first)
    return text[:first] + transform(text[first:last]) + text[last:]


def fast_children_patch(section):
    state = "    (state : Nat × List Nat × List (Nat × Nat × Nat))"
    section = replace_once(section, state + " : Bool :=", state + " (pairCodes : List Nat := []) : Bool :=")
    section = replace_once(section, "  let n := lenN ws\n  Bool.rec",
                          "  let n := lenN ws\n"
                          "  forceCollisions (prepareCollisions goal (Nat.xor mask goal) ws pairCodes) (fun probes =>\n"
                          "  Bool.rec")
    section = replace_once(section, "                        (forceWs (insertSortedF z",
                          "                        (Bool.rec (forceWs (insertSortedF z")
    section = replace_once(section, "Bool.rec (ref tok ch) true (dagLocalF mask goal (bounds tok) ch)))",
                          "Bool.rec (ref tok ch) true (dagLocalF mask goal (bounds tok) ch)))\n"
                          "                          true (probeCollisions probes (omittedPositions a b keepA keepB) z))")
    section = replace_once(section, "    false (memN goal ws)\n", "    false (memN goal ws))\n")
    section = replace_once(section, state + " :\n"
                          "    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by",
                          state + " (pairCodes : List Nat := []) :\n"
                          "    dagCheckChildrenF mask goal bounds ref state pairCodes = dagCheckChildren mask goal bounds ref state := by")
    section = replace_once(section, "  simp only [lenN_eq, memN_eq, treeBlockF_eq]",
                          "  simp only [forceCollisions_eq, lenN_eq, memN_eq, treeBlockF_eq]")
    guarded = "            all_goals cases Nat.blt fuel _\n"
    start = section.index(guarded) + len(guarded)
    end = section.index("          · rfl\n", start)
    finish = """            all_goals try rfl
            all_goals first
              | exact probeCollisions_or_eq mask goal a b _ _ false false ws pairCodes _ _ _
              | exact probeCollisions_or_eq mask goal a b _ _ false true ws pairCodes _ _ _
              | exact probeCollisions_or_eq mask goal a b _ _ true false ws pairCodes _ _ _
              | exact probeCollisions_or_eq mask goal a b _ _ true true ws pairCodes _ _ _
"""
    section = section[:start] + finish + section[end:]
    addon = (SCRATCH / "Collision48488.inc").read_text()
    return addon + "\n\n" + section


def node_patch(section):
    old = "    (states : Nat → Option DagState) (ref : Nat → Nat → DagState → Bool) (i : Nat)"
    if section.count(old) != 2:
        raise ValueError("Expected both fast node signatures")
    section = section.replace(old, old + " (pairCodes : List Nat := [])")
    section = replace_once(section, "dagCheckChildrenF mask goal bounds (ref (Nat.add i 1)) st",
                          "dagCheckChildrenF mask goal bounds (ref (Nat.add i 1)) st pairCodes")
    section = replace_once(section, "checkNodeViaF mask goal bounds states ref i =",
                          "checkNodeViaF mask goal bounds states ref i pairCodes =")
    return replace_once(section, "exact dagCheckChildrenF_eq hgoals _ st",
                        "exact dagCheckChildrenF_eq hgoals _ st pairCodes")


def lower_patch(section):
    section = replace_once(section, "{forest : Nat → Nat × Nat} {ref : Nat → Nat → DagState → Bool}",
                          "{forest : Nat → Nat × Nat} {ref : Nat → Nat → DagState → Bool}\n"
                          "    {pairsFor : Nat → List Nat}")
    section = replace_once(section, "(dagTraceF mask stock fuel forest) ref i = true)",
                          "(dagTraceF mask stock fuel forest) ref i (pairsFor i) = true)")
    return replace_once(section, "  rwa [checkNodeViaF_eq (fun tok b hb => hgoals b (hmem i tok b hb))] at h",
                        "  rwa [checkNodeViaF_eq (fun tok b hb => hgoals b (hmem i tok b hb)) _ _ i (pairsFor i)] at h")


def patch_generic(text):
    if "import Mathlib.Data.Nat.Bitwise\n" not in text:
        text = "import Mathlib.Data.Nat.Bitwise\n" + text
    text = replace_section(text, "def dagCheckChildrenF ", "\ndef dagCheckNodeF ", fast_children_patch)
    text = replace_section(text, "def checkNodeViaF ", "\ntheorem lowerDagRefF ", node_patch)
    return replace_section(text, "theorem lowerDagRefF ", "\ntheorem image_dropIf ", lower_patch)


def attach_hint_data(text, hints):
    text = replace_once(text, "def cert_check :", hints.rstrip() + "\n\ndef cert_check :")
    text = replace_once(text, "cert_trace cert_ref i)", "cert_trace cert_ref i (pairsFor i))")
    return re.sub(r"lowerDagRefF \(boundsFor := (\w+)\)",
                  lambda m: m[0] + (" (pairsFor := pairsFor)" if m[1] == "cert_boundsFor" else " (pairsFor := fun _ => [])"),
                  text)


def generic_source(text):
    text = text.split("\ntheorem image_dropIf ", 1)[0]
    text = replace_once(text, "import PEqualNP.Defs\n",
                        "import Mathlib.Data.Fintype.Pi\nimport PEqualNP.Defs.MetaComplexityLgpMono\n")
    return text.rstrip() + f"\n\nend {NAMESPACE}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--generic", action="store_true", help="Emit only the generic proof for Lean validation")
    group.add_argument("--hints", type=Path, help="Attach a concrete row-wise pairsFor definition")
    args = parser.parse_args()
    text = patch_generic(args.source.read_text())
    text = generic_source(text) if args.generic else attach_hint_data(text, args.hints.read_text())
    args.output.write_text(text)
    print(f"Wrote {len(text.encode())} bytes")
