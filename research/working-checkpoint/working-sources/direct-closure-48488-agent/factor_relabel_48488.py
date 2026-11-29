"""Share the proof that pulls each relabeled restriction into its certified table."""
from pathlib import Path
import re
import sys

from direct_projection_48488 import replace_once


HELPER = """private theorem relabelLower {mask goal cut target lower : Nat} {stock seeds : List Nat}
    (rows : Fin 64 → Fin 64) (known : LowerBin cut seeds target lower)
    (wires : stock.all (fun w => availBF seeds (rowCanon rows mask w)) = true)
    (hm : rowPull rows mask = cut) (hg : rowCanon rows mask goal = target) :
    LowerBin mask stock goal lower := by
  apply lowerBin_of_rowPull rows (stock' := seeds)
  · intro w hw
    apply availB_spec.mp
    rw [← availBF_eq]
    exact List.all_eq_true.mp wires w hw
  · rw [hm, hg]
    exact known

"""


LOWER_PATTERN = re.compile(
    r"^theorem (r\d+)_lower : LowerBin \1_mask \1_stock \1_goal (\d+) := by\n"
    r"  apply lowerBin_of_rowPull \1_rows \(stock' := (r\d+)_stock\)\n"
    r"  · have hall : \1_stock\.all \(fun w => availBF \3_stock\n"
    r"        \(rowCanon \1_rows \1_mask w\)\) = true := by decide \+kernel\n"
    r"    intro w hw\n"
    r"    apply availB_spec\.mp\n"
    r"    rw \[← availBF_eq\]\n"
    r"    exact List\.all_eq_true\.mp hall w hw\n"
    r"  · have hm : rowPull \1_rows \1_mask = \3_mask := by decide \+kernel\n"
    r"    have hg : rowCanon \1_rows \1_mask \1_goal = \3_goal := by decide \+kernel\n"
    r"    rw \[hm, hg\]\n"
    r"    exact \3_lower\n",
    flags=re.M,
)


def patch(text: str) -> str:
    def replace(match):
        child, bound, parent = match.groups()
        return (f"theorem {child}_lower : LowerBin {child}_mask {child}_stock {child}_goal {bound} :=\n"
                f"  relabelLower {child}_rows {parent}_lower (by decide +kernel)\n"
                "    (by decide +kernel) (by decide +kernel)\n")

    text, count = LOWER_PATTERN.subn(replace, text)
    assert count == 59
    return replace_once(text, "\ndef cert_mask ", "\n" + HELPER + "def cert_mask ")


def generic_relabels(original: str) -> str:
    data = "\n".join(re.findall(r"^def r\d+_(?:mask|stock|goal|rows) : .+$", original, re.M))
    example = []
    for match in LOWER_PATTERN.finditer(original):
        child, k, parent = match.groups()
        example.append(
            "set_option maxHeartbeats 0 in\n"
            f"theorem {child}_relabel (known : LowerBin {parent}_mask {parent}_stock {parent}_goal {k}) :\n"
            f"    LowerBin {child}_mask {child}_stock {child}_goal {k} :=\n"
            f"  relabelLower {child}_rows known (by decide +kernel)\n"
            "    (by decide +kernel) (by decide +kernel)\n"
        )
    assert len(example) == 59
    return data + "\n\n" + "\n".join(example)


if __name__ == "__main__":
    source, destination = map(Path, sys.argv[1:3])
    original = source.read_text()
    text = patch(original)
    delta = len(text.encode()) - len(original.encode())
    if "--generic" in sys.argv[3:]:
        text = text[:text.index("\ndef cert_mask ")] + "\n\n" + generic_relabels(original)
        text = replace_once(text, "import PEqualNP.Defs\n",
            "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
            "import PEqualNP.Defs.MetaComplexityLgpMono\n")
        text += "\nend PEqualNP.Outside.L_meta_48488\n"
    destination.write_text(text)
    print(f"{len(text.encode())} bytes, full file delta {delta:+d}")
