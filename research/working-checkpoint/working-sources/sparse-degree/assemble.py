from pathlib import Path

stage = Path(__file__).resolve().parent
modules = [
    "SparseBase", "DegreeBase", "Suffix", "SparseIndex", "PackedDegree",
    "DegreeTransfer", "Compose", "DegreeResult", "TraceRebase", "TraceFormula",
    "TraceOutput", "TraceApplication",
]
header = """import PEqualNP.Defs

/-!
Degree-three pinned matching and circuits for selecting its covering triples.

The sparse source reuses L-meta-61134 and L-meta-61135. The degree-three
construction and its combinatorial lemmas are adapted from L-meta-61142
(PR 66258) under the project Apache-2.0 license. The adaptation exposes
existing coverage lemmas, adds a linear circuit for both signs of suffix
flags, and composes the lift with occurrence indexing and circuit traces.
-/
"""
parts = []
for name in modules:
    code = (stage / (name + ".lean")).read_text()
    if name == "DegreeBase":
        code = code.split("\ntheorem main :", 1)[0] + "\nend PEqualNP.Outside.L_meta_61142_aux\n"
    parts.append("\n".join(line for line in code.splitlines() if not line.startswith("import ")).strip())
source = header + "\n\n".join(parts) + "\n"
names = [
    "lift_flags", "unlift_flags", "degree_to_lists", "degree_three_reduction",
    "TraceFormula.occurrences_le", "TraceFormula.unique_satisfying_trace",
    "trace_degree_three", "trace_degree_output",
]
audit = "\n".join("#print axioms PEqualNP.SparseDegree." + name for name in names)
(stage / "Combined.lean").write_text(source)
(stage / "CombinedAudit.lean").write_text(source + "\n" + audit + "\n")
print(f"Combined source has {len(source.encode())} bytes")
