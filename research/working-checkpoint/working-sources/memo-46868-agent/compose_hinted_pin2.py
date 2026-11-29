from pathlib import Path
import ast
import re
import sys


root = Path(__file__).resolve().parent
sample = Path(sys.argv[1])
output = Path(sys.argv[2])

base = (root / "Certificate46868.lean").read_text()
symmetries = (root / "Symmetries46868.inc").read_text()
symmetries = symmetries[:symmetries.index("def pin0Perm0")] + symmetries[symmetries.index("def pin2Perm0"):]
checker = (root / "HintedPin2CompactReplay.inc").read_text()
data = sample.read_text()
edges = ast.literal_eval(re.search(r"def exampleEdges : List Nat := (\[.*\])", data)[1])

theorems = ["namespace Certificate46868.HintedPin2"]
for i in map(int, sys.argv[3:] or range(len(edges))):
    theorems.append(f"""
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem example_{i} : checkRow (286594391 : W) ConcreteSymmetries.pin2Perms preceding exampleLayer exampleFuel {i} = true := by
  decide +kernel
""")
theorems.append("end Certificate46868.HintedPin2")
output.write_text("\n\n".join([base, symmetries, checker, data, *theorems]))
