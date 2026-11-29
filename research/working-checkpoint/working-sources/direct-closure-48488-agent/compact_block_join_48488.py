"""Join the already separately checked 48488 blocks with a contiguous range proof."""
from pathlib import Path
import re
import sys

from direct_projection_48488 import replace_once


LEMMA = """def RangeChecks (check : Nat → Bool) (finish : Nat) :
    List Nat → Nat → Prop
  | [], start => treeBlockF start finish check = true
  | mid :: rest, start =>
    treeBlockF start mid check = true ∧ RangeChecks check finish rest mid

theorem rangeChecks_cover {check : Nat → Bool} {finish : Nat} (cuts : List Nat) {start : Nat}
    (h : RangeChecks check finish cuts start) :
    ∀ i, start ≤ i → i < finish → check i = true := by
  induction cuts generalizing start with
  | nil => exact blockSpec h
  | cons mid rest ih =>
    exact joinBlockSpecs (blockSpec h.1) (ih h.2)

"""


def patch(original: str) -> str:
    lo = original.index("\ntheorem cert_nodes :")
    hi = original.index("\ntheorem cert_lower ",lo)
    blocks = [(name, int(start), int(end))
              for name, start, end in re.findall(
                  r"^theorem (row[0-9]+) : treeBlockF ([0-9]+) ([0-9]+) cert_check = true",
                  original[:lo], flags=re.M)]
    assert blocks[0][1] == 0 and blocks[-1][2] == 2599
    assert all(a[2] == b[1] for a, b in zip(blocks, blocks[1:]))
    endpoints = [str(upper) for _, _, upper in blocks[:-1]]
    proof_names = [name for name, _, _ in blocks]
    wrap = lambda values: ",\n    ".join(
        ", ".join(values[i:i+9]) for i in range(0, len(values), 9)
    )
    joined = "theorem cert_nodes : ∀ i, 0 ≤ i → i < 2599 → cert_check i = true :=\n" \
        + "  rangeChecks_cover [" + wrap(endpoints) + "]\n" \
        + "    ⟨" + wrap(proof_names) + "⟩\n"
    return original[:lo] + "\n" + LEMMA + joined + original[hi:]


if __name__ == "__main__":
    src, dest = map(Path, sys.argv[1:3])
    original = src.read_text()
    text = patch(original)
    delta = len(text.encode()) - len(original.encode())
    if "--generic" in sys.argv[3:]:
        prefix = text[:text.index("\nsection Relabel")]
        prefix = replace_once(prefix, "import PEqualNP.Defs\n",
            "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
            "import PEqualNP.Defs.MetaComplexityLgpMono\n")
        sample = "def cert_check (_i : Nat) : Bool := true\n\n"
        for start in range(0, 2599, 16):
            bound = min(start + 16, 2599)
            sample += f"theorem row{start} : treeBlockF {start} {bound} cert_check = true := by decide +kernel\n"
        joined = text[text.index("\ndef RangeChecks "):text.index("\ntheorem cert_lower ")]
        text = prefix + "\n" + sample + joined + "\nend PEqualNP.Outside.L_meta_48488\n"
    dest.write_text(text)
    print(f"{len(text.encode())} bytes, full file delta {delta:+d}")
