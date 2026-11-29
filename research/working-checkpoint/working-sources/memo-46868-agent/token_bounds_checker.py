"""Select projection bounds per child token in the Lean reference checker."""

import argparse
from pathlib import Path
import sys


SCRATCH = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRATCH.parent))
import ref_checker


BOUND_LIST = "List (Nat × List Nat × Nat × Nat)"
NAMESPACE = "PEqualNP.Outside.L_meta_48488"
replace_once = ref_checker.replace_once


def tokenwise_core(core):
    for name in ("dagCheckChildren", "dagCheckChildrenF"):
        prefix = f"def {name} (mask goal : Nat)"
        core = replace_once(core, f"{prefix} (bounds : {BOUND_LIST})",
                            f"{prefix} (bounds : Nat → {BOUND_LIST})")
    core = replace_once(core, "dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch",
                        "dagLocal mask goal (bounds (makeToken a b op keep)) ch || ref (makeToken a b op keep) ch")
    core = replace_once(core, "Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)",
                        "Bool.rec (dagLocalF mask goal (bounds tok) ch) true (ref tok ch)")
    core = replace_once(core, "dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st",
                        "dagCheckChildren mask goal (fun _ => bounds) (dagRef count states links (i + 1)) st")
    core = replace_once(core, "dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st",
                        "dagCheckChildrenF mask goal (fun _ => bounds) (dagRefF count states links (Nat.add i 1)) st")
    core = replace_once(core, "theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : " + BOUND_LIST + "}\n"
                              "    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)",
                              "theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : Nat → " + BOUND_LIST + "}\n"
                              "    (hgoals : ∀ tok, ∀ b ∈ bounds tok, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)")
    core = replace_once(core, "forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]",
                        "forceWs_eq, makeTokenF_eq,\n"
                        "              dagLocalF_eq (hgoals (makeToken a b op keep))]")
    core = replace_once(core, "cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl",
                        "cases ref (makeToken a b op keep) _ <;>\n"
                        "              cases dagLocal mask goal (bounds (makeToken a b op keep)) _ <;> rfl")
    core = replace_once(core, "rw [href]; exact dagCheckChildrenF_eq hgoals _ st",
                        "rw [href]; exact dagCheckChildrenF_eq (fun _ => hgoals) _ st")
    return core


def tokenwise_ref(core, prefer_bounds=True):
    source = ref_checker.from_checker(core, prefer_bounds=prefer_bounds)
    for name in ("checkNodeVia", "checkNodeViaF"):
        prefix = f"def {name} (mask goal : Nat)"
        source = replace_once(source, f"{prefix} (bounds : {BOUND_LIST})",
                              f"{prefix} (bounds : Nat → {BOUND_LIST})")
    old = f"{{boundsFor : Nat → {BOUND_LIST}}}"
    assert source.count(old) == 2
    source = source.replace(old, f"{{boundsFor : Nat → Nat → {BOUND_LIST}}}")
    for base in ("hknown", "hknownFor"):
        source = replace_once(source, f"({base} : ∀ i, KnownBin (boundsFor i))",
                              f"({base} : ∀ i tok, KnownBin (boundsFor i tok))")
    for base in ("hsub", "hsubFor"):
        source = replace_once(source, f"({base} : ∀ i, ∀ b ∈ boundsFor i, mask &&& b.1 = b.1)",
                              f"({base} : ∀ i tok, ∀ b ∈ boundsFor i tok, mask &&& b.1 = b.1)")
    source = replace_once(source, "hgm (hknown i) (hsub i) hnd' (k := k')",
                          "hgm (hknown i (makeToken a b op keep)) (hsub i (makeToken a b op keep)) hnd' (k := k')")

    source = replace_once(source, "theorem checkNodeViaF_eq {mask goal : Nat} {bounds : " + BOUND_LIST + "}\n"
                                  "    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)",
                                  "theorem checkNodeViaF_eq {mask goal : Nat} {bounds : Nat → " + BOUND_LIST + "}\n"
                                  "    (hgoals : ∀ tok, ∀ b ∈ bounds tok, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)")
    source = replace_once(source, f"{{bounds : {BOUND_LIST}}} {{profile : Nat → Nat}}",
                          f"{{bounds : {BOUND_LIST}}} {{boundsFor : Nat → Nat → {BOUND_LIST}}}")
    source = replace_once(source,
                          "    (good : RefSound mask goal count (dagTraceF mask stock fuel forest) ref)",
                          "    (hmem : ∀ i tok b, b ∈ boundsFor i tok → b ∈ bounds)\n"
                          "    (good : RefSound mask goal count (dagTraceF mask stock fuel forest) ref)")
    selection = "profileBounds" if prefer_bounds else "chooseBounds"
    source = replace_once(source,
                          f"checkNodeViaF mask goal ({selection} bounds (profile i))",
                          "checkNodeViaF mask goal (boundsFor i)")

    end = source.index(f"  have mem i b (hb : b ∈ {selection} bounds (profile i))")
    return source[:end] + """  refine lowerDagRef hgm hgnz hcs snd hknown hsub hroots
    (boundsFor := boundsFor) (fun i tok b hb => hknown b (hmem i tok b hb))
    (fun i tok b hb => hsub b (hmem i tok b hb)) good ?_
  intro i hlo hhi
  have h := hnodes i hlo hhi
  rwa [checkNodeViaF_eq (fun tok b hb => hgoals b (hmem i tok b hb))] at h
"""


def assembled(core, prefer_bounds=True):
    modified = tokenwise_core(core)
    tail = f"\nend {NAMESPACE}"
    assert modified.rstrip().endswith(tail)
    content = modified.rstrip()[:-len(tail)]
    return content + "\n" + tokenwise_ref(core, prefer_bounds) + tail + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--no-preference", action="store_true")
    args = parser.parse_args()
    core = args.core.read_text()
    prefer = not args.no_preference
    before = core + ref_checker.from_checker(core, prefer_bounds=prefer)
    result = assembled(core, prefer_bounds=prefer)
    args.output.write_text(result)
    n, old_n = len(result.encode()), len(before.encode())
    print(f"Generated {n} bytes (change {n - old_n:+d} bytes from the parent-only checker).")
