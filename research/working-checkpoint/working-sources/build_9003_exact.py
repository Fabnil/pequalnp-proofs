"""Reuse the checked incidence construction with a stronger OR padding budget."""
import json
from pathlib import Path

tmp = Path(__file__).resolve().parent
old = "PEqualNP.Outside.L_meta_4975"
root = "PEqualNP.Outside.L_meta_9003"
source = (tmp / "L4975Witness.lean").read_text()
source = source.removesuffix(f"\nend {old}\n")

pos = source.index("\ntheorem Extends.readRef ")
source = source[:pos] + (tmp / "line-resolution-agent/PadOr9003.inc").read_text() + source[pos:]
arith = (tmp / "desk-roadmap14.6920s7yx/L9003Budget.lean").read_text()
marker = "\nopen Refute2003.Budget in\ntheorem exists_small_charge"
proved = arith[arith.index(marker):arith.index("\nend Refute2003.OuterConcrete", arith.index(marker))]
start = source.index(marker)
stop = source.index("\nend\nend Refute2003.OuterConcrete", start)
source = source[:start] + proved + source[stop:]

start = source.index("\ntheorem promisedCircuit ")
head, witness = source[:start], source[start:]
witness = witness.replace("300 ≤ q", "1000 ≤ q").replace("100*(", "400*(")
witness = witness.replace(":= exists_small_charge", ":= exists_small_charge400")
start = witness.index("  have hq : 1000 ≤ q")
stop = witness.index("  let aff", start)
witness = witness[:start] + "  have hq : 1000 ≤ q := q_ge_1000 k hk\n" + witness[stop:]
source = (head+witness).replace(old, root)

gap = json.loads((tmp.parent / "runs/L-meta-9003.json").read_text())["gap"]
assert gap["id"] == "L-meta-9003" and gap["module"] == root
stmt = gap["statement"].strip()
main = (tmp / "OrCounts9003.inc").read_text()
source += f"\n\ndef Claim : Prop :=\n  {stmt}\n" + main
source += f"\nend {root}\n\ntheorem {root} :\n  {stmt} :=\n  {root}.solveOrCountClaim\n"
(tmp / "L_meta_9003.lean").write_text(source)
print(f"{len(source.encode())} bytes")
