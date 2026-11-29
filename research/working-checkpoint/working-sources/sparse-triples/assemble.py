from pathlib import Path

stage = Path(__file__).resolve().parent
modules = [
    "ClauseBase", "PlaceBase", "Fiber", "Types", "Board", "Recover", "Witness", "Exact",
    "ScheduleBase", "VarCost", "Transfer", "Chain", "ChainCircuit", "Summary",
]
header = """import PEqualNP.Defs

/-!
Occurrence-sized pinned three-dimensional matching and circuit transfer.
The construction adapts the accepted L-meta-61134 and L-meta-61135
(pull requests 66369 and 66397) and retains the Apache-2.0 license.
Changes replace variable-by-clause slots with occurrence slots, add empty
clause ports, and account separately for prefix and flag gates.
-/
"""
parts = []
for name in modules:
    code = (stage / (name + ".lean")).read_text()
    parts.append("\n".join(line for line in code.splitlines() if not line.startswith("import ")).strip())
source = header + "\n\n".join(parts) + "\n"
names = [
    "satisfies_dense_iff", "sparse_reduction", "three_cnf_bounds", "PrefixExample.unique_covering_list",
    "PrefixExample.sparse_list_card", "PrefixExample.chain_list_circuit",
]
audit = "\n".join("#print axioms PEqualNP.SparseTriples." + name for name in names)
(stage / "Combined.lean").write_text(source)
(stage / "CombinedAudit.lean").write_text(source + "\n" + audit + "\n")
print(f"Combined source has {len(source.encode())} bytes")
