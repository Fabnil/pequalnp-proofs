"""Check the unobserved end of the replay using its recorded prefix results."""

import argparse
import re
from pathlib import Path

from ref_checker import replace_once


NAME = "PEqualNP.Outside.L_meta_48488"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("audit_log", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    proof = args.proof.read_text()
    log = args.audit_log.read_text()
    assert not re.search(r"(?m)^.+?\.lean:\d+:\d+: error:", log)
    markers = list(re.finditer(r"(?m)^" + re.escape(NAME) + r"\.row(\d+) : treeBlockF \d+ (\d+) cert_check = true$", log))
    assert markers and int(markers[0][1]) == 0
    seen = int(markers[-1][2])
    splits = list(re.finditer(r"(?m)^set_option maxHeartbeats 0 in\ntheorem row(\d+) :", proof))
    first = next(b for b in reversed(splits) if int(b[1]) <= seen)
    seen = int(first[1])
    original_merge_start = proof.index("theorem cert_nodes :", first.start())
    original_merge_end = proof.index("theorem cert_lower ", original_merge_start)
    binder = f"(hEarly : ∀ i, 0 ≤ i → i < {seen} → cert_check i = true)"
    prefix_ranges = {int(lo): int(hi) for lo, hi in re.findall(
        r"(?m)^theorem row\d+ : treeBlockF (\d+) (\d+) cert_check", proof) if int(lo) < seen}
    original_merge = proof[original_merge_start:original_merge_end]

    def checked_range(match):
        lo = int(match[1])
        if lo >= seen:
            return match[0]
        return f"previouslyChecked (lo := {lo}) (hi := {prefix_ranges[lo]}) hEarly (by decide)"

    range_helper = (f"theorem previouslyChecked {{lo hi : Nat}} {binder} (endOk : hi ≤ {seen}) :\n"
                    "    ∀ i, lo ≤ i → i < hi → cert_check i = true := by\n"
                    "  intro i _ lower\n  exact hEarly i (Nat.zero_le i) (lt_of_lt_of_le lower endOk)\n\n")
    merge = range_helper + re.sub(r"blockSpec row(\d+)", checked_range,
                                  original_merge.replace("theorem cert_nodes :", f"theorem cert_nodes {binder} :", 1))
    tail = proof[original_merge_end:]
    tail = replace_once(tail, "theorem cert_lower (hknown", f"theorem cert_lower {binder} (hknown")
    if "cert_roots cert_nodes" in tail:
        tail = replace_once(tail, "cert_roots cert_nodes", "cert_roots (cert_nodes hEarly)")
    elif "have h := cert_nodes i hlo hhi" in tail:
        tail = replace_once(tail, "have h := cert_nodes i hlo hhi", "have h := cert_nodes hEarly i hlo hhi")
    else:
        tail = replace_once(tail, "using cert_nodes i hlo hhi", "using cert_nodes hEarly i hlo hhi")
    tail = replace_once(tail, "theorem binaryLower :", f"theorem binaryLower {binder} :")
    tail = replace_once(tail, "cert_lower cert_known", "cert_lower hEarly cert_known")
    tail = replace_once(tail, "theorem binaryLowerRoot :", f"theorem binaryLowerRoot {binder} :")
    tail = replace_once(tail, "exact binaryLower vs", "exact binaryLower hEarly vs")
    qualified = binder.replace("cert_check", NAME + ".cert_check")
    tail = replace_once(tail, f"theorem {NAME} :", f"theorem {NAME}_tail {qualified} :")
    tail = replace_once(tail, f"{NAME}.binaryLowerRoot {NAME}.witness.gates",
                        f"({NAME}.binaryLowerRoot hEarly) {NAME}.witness.gates")
    result = proof[:splits[0].start()] + proof[first.start():original_merge_start] + merge + tail
    args.out.write_text(result + f"\n#print axioms {NAME}_tail\n")
    print(f"Replaying rows {seen} through 2598 and all restriction certificates")


if __name__ == "__main__":
    main()
