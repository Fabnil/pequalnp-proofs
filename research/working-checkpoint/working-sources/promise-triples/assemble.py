from pathlib import Path

stage = Path(__file__).resolve().parent
girth = stage.parent / "sparse-girth"
degree = stage.parent / "sparse-degree"
sources = [
    girth / "GirthBase.lean",
    stage / "SparseBase.lean",
    girth / "GirthIndex.lean",
    degree / "Suffix.lean",
    girth / "FlagCircuit.lean",
    girth / "GirthFlags.lean",
    girth / "ModeCompiler.lean",
    girth / "GirthValidity.lean",
    girth / "GirthTransfer.lean",
    girth / "PinnedGirth.lean",
    girth / "PinnedTransfer.lean",
    degree / "TraceFormula.lean",
    degree / "TraceRebase.lean",
    girth / "PadCircuit.lean",
    stage / "GuardedGirth.lean",
    stage / "GirthOn.lean",
    stage / "ReadGuard.lean",
    stage / "PromiseReduction.lean",
    stage / "TraceAccept.lean",
    stage / "TraceGuarded.lean",
]
lemmas = [
    "PEqualNP.SparseTriples.bits_to_sparse_on",
    "PEqualNP.SparseDegree.TraceAccept.satisfies_iff",
    *("PEqualNP.SparseGirth." + name for name in (
        "bits_to_girth_on", "girth_to_bits_on", "high_girth_flags_guarded",
        "guarded_bits_to_girth", "guarded_girth_read", "read_guard",
        "sparse_high_girth_promises", "trace_cover_count", "trace_guarded_logarithmic_girth",
    )),
]
header = """import Mathlib
import PEqualNP.Defs

/-!
Pinned cover circuits for partial selectors.

The occurrence-sized encoding adapts L-meta-61134 and L-meta-61135
(PRs 66369 and 66397). The high-girth combinatorial lift uses L-meta-61145
(PR 66528). These adaptations are under the project's Apache-2.0 license.
The added statements restrict correctness to a specified domain, handle
an optional guard that clears all flags off the domain, and apply the
construction to the accepting inputs of a Boolean circuit.
-/
"""
parts = []
for source_path in sources:
    parts.append("\n".join(
        line for line in source_path.read_text().splitlines() if not line.startswith("import ")
    ).strip())
code = header + "\n\n".join(parts) + "\n"
checks = "\n".join(f"#print axioms {name}" for name in lemmas)
(stage / "Combined.lean").write_text(code)
(stage / "CombinedAudit.lean").write_text(code + "\n" + checks + "\n")
print(f"Combined source has {len(code.encode())} bytes")
