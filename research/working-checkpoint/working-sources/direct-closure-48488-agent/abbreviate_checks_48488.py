"""Use common propositions for the 48488 block certificates."""
from pathlib import Path
import re
import sys

from direct_projection_48488 import replace_once


MAIN = """abbrev MainBlockChecked (lo : Nat) : Prop :=
  treeBlockF lo (min (lo + 16) 2599) cert_check = true

"""
AUX = """abbrev BlockChecked (f : Nat → Bool) (lo hi : Nat) : Prop :=
  treeBlockF lo hi f = true

"""


def patch(original: str) -> str:
    text = replace_once(original,"\ntheorem treeBlockF_eq ", "\n" + AUX + "theorem treeBlockF_eq ")
    first = text.index("theorem row0 : treeBlockF ")
    insert = text.rfind("\nset_option maxHeartbeats",0,first)
    assert insert >= 0
    text = text[:insert] + "\n" + MAIN.rstrip() + "\n\n" + text[insert+1:]

    def main(match):
        name, lo, hi = match.groups()
        assert min(int(lo)+16,2599) == int(hi)
        return f"theorem {name} : MainBlockChecked {lo} := by decide +kernel"

    text, uses = re.subn(r"^theorem (row\d+) : treeBlockF (\d+) (\d+) cert_check = true := by decide \+kernel",main,text,flags=re.M)
    assert uses == 163
    text, uses = re.subn(r"^theorem (r\d+_b\d+) : treeBlockF (\d+) (\d+) (\w+) = true := by decide \+kernel",
        r"theorem \1 : BlockChecked \4 \2 \3 := by decide +kernel",text,flags=re.M)
    assert uses > 0
    return text


if __name__ == "__main__":
    src, dest = map(Path,sys.argv[1:3])
    original = src.read_text()
    text = patch(original)
    delta = len(text.encode()) - len(original.encode())
    if "--generic" in sys.argv[3:]:
        prefix = text[:text.index("\nsection Relabel")]
        prefix = replace_once(prefix, "import PEqualNP.Defs\n",
            "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
            "import PEqualNP.Defs.MetaComplexityLgpMono\n")
        sample = "def cert_check (_i : Nat) : Bool := true\n\n" + MAIN
        for start in range(0,2599,16):
            sample += f"theorem row{start} : MainBlockChecked {start} := by decide +kernel\n"
        sample += "theorem r0_b0 : BlockChecked cert_check 0 2 := by decide +kernel\n"
        joined = text[text.index("\ndef RangeChecks "):text.index("\ntheorem cert_lower ")]
        text = prefix + "\n" + sample + joined + "\nend PEqualNP.Outside.L_meta_48488\n"
    dest.write_text(text)
    print(f"{len(text.encode())} bytes, full file delta {delta:+d}")
