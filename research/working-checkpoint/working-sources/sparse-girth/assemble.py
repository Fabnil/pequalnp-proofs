from pathlib import Path

stage = Path(__file__).resolve().parent
previous = stage.parent / "sparse-degree"
sources = [
    stage / "GirthBase.lean",
    previous / "SparseBase.lean",
    stage / "GirthIndex.lean",
    previous / "Suffix.lean",
    stage / "FlagCircuit.lean",
    stage / "GirthFlags.lean",
    stage / "ModeCompiler.lean",
    stage / "GirthValidity.lean",
    stage / "GirthTransfer.lean",
    stage / "PinnedGirth.lean",
    stage / "PinnedTransfer.lean",
    previous / "TraceFormula.lean",
    previous / "TraceRebase.lean",
    stage / "TraceGirth.lean",
]
names = [
    "high_girth_flags", "diagonal_flags", "girth_solution_count",
    "sparse_high_girth_reduction", "trace_logarithmic_girth", "trace_girth_output",
]
if (stage / "TraceRaw.lean").exists():
    sources += [stage / "PadCircuit.lean", stage / "TraceRaw.lean"]
    names += ["specialize_pad_zeros", "trace_logarithmic_raw", "trace_raw_output"]
header = """import Mathlib
import PEqualNP.Defs

/-!
High-girth pinned matching with a gate bound independent of girth.

The switch construction and exact covering lift are from L-meta-61145
(PR 66528), under the project Apache-2.0 license. This file exposes its
route-to-cover lemma, proves a circuit bound for the route and composes the
lift with occurrence-sized pinned matching and Tseitin wire traces.
The sparse base adapts L-meta-61134 (PR 66369) and L-meta-61135 (PR 66397).
-/
"""
parts = []
for path in sources:
    lines = path.read_text().splitlines()
    parts.append("\n".join(line for line in lines if not line.startswith("import ")).strip())
source = header + "\n\n".join(parts) + "\n"
audit = "\n".join("#print axioms PEqualNP.SparseGirth." + name for name in names)
(stage / "Combined.lean").write_text(source)
(stage / "CombinedAudit.lean").write_text(source + "\n" + audit + "\n")
print(f"Combined source has {len(source.encode())} bytes")
