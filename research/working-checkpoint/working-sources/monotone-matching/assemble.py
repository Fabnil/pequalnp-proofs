from pathlib import Path

stage = Path(__file__).resolve().parent
girth = stage.parent / "sparse-girth"
degree = stage.parent / "sparse-degree"
parts = [
    girth / "GirthBase.lean",
    degree / "SparseBase.lean",
    girth / "GirthIndex.lean",
    degree / "Suffix.lean",
    girth / "FlagCircuit.lean",
    girth / "GirthFlags.lean",
    girth / "ModeCompiler.lean",
    girth / "GirthValidity.lean",
    girth / "GirthTransfer.lean",
    girth / "PinnedGirth.lean",
    girth / "PinnedTransfer.lean",
    *(stage / name for name in (
        "MaskBoard.lean", "MonotoneProjection.lean", "FiniteRows.lean",
        "CardinalityCNF.lean", "CliqueFormula.lean", "CliqueMatching.lean",
    )),
]
audit = [
    "Cardinality.holds_iff",
    "CliqueFormula.slots_le",
    "restricted_equiv",
    "monotone_projection",
    "enabledRows_project",
    "clique_covers_equiv",
    "clique_projected_covers",
    "clique_gate_transfer",
    "clique_matching_logarithmic_girth",
]
header = """import Mathlib
import PEqualNP.Defs

/-!
A size-preserving monotone projection from CLIQUE to fixed-demand matching.

The sparse encoding adapts L-meta-61134 (PR 66369) and L-meta-61135
(PR 66397). The high-girth board uses L-meta-61145 (PR 66528).
These adaptations are under the project's Apache-2.0 license.
Deleting a marked diagonal triple rules out the corresponding assignment
bit. The clique encoding uses one distinct marked triple per unordered
vertex pair and keeps the menu fixed.
-/
"""
body = "\n\n".join("\n".join(
    line for line in part.read_text().splitlines() if not line.startswith("import ")
).strip() for part in parts)
source = header + body + "\n"
checks = "\n".join("#print axioms PEqualNP.MonotoneMatching." + t for t in audit)
(stage / "Combined.lean").write_text(source)
(stage / "CombinedAudit.lean").write_text(source + "\n" + checks + "\n")
print(f"Combined source has {len(source.encode())} bytes")
