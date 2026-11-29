from pathlib import Path

stage = Path(__file__).resolve().parent
girth = stage.parent / "sparse-girth"
degree = stage.parent / "sparse-degree"
mono = stage.parent / "monotone-matching"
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
    *(mono / name for name in (
        "MaskBoard.lean", "MonotoneProjection.lean", "FiniteRows.lean",
        "CardinalityCNF.lean", "CliqueFormula.lean", "CliqueMatching.lean",
    )),
    *(stage / name for name in (
        "Weighting.lean", "HighGirthWeights.lean", "PermanentRows.lean",
        "ArithmeticProjection.lean", "CliqueWeights.lean", "PermanentProjection.lean",
    )),
]
audit = (
    "highGirthCoverEquiv",
    "high_girth_weight_sum",
    "high_girth_polynomial_projection",
    "perm_row_equiv",
    "clique_cover_polynomial",
    "clique_arithmetic_transfer",
    "Arithmetic.SLP.polynomial_rewire",
    "permanent_board_covers_iff",
    "permanent_polynomial_projection",
    "permanent_circuit_transfer",
    "permanent_projection_board",
)
header = """import Mathlib
import PEqualNP.Defs

/-!
Weighted perfect covers of fixed tripartite boards of large girth.

The switch lift uses L-meta-61145 (PR 66528). The sparse clique example
adapts L-meta-61134 (PR 66369) and L-meta-61135 (PR 66397), under the
project Apache-2.0 license. Each chosen old row reads at one diagonal
triple. Assigning one to all other triples transfers the whole
polynomial. The applications are the clique polynomial and permanent.
-/
"""
code = header + "\n\n".join("\n".join(
    line for line in part.read_text().splitlines() if not line.startswith("import ")
).strip() for part in parts) + "\n"
checks = "\n".join("#print axioms PEqualNP.WeightedMatching." + name for name in audit)
(stage / "Combined.lean").write_text(code)
(stage / "CombinedAudit.lean").write_text(code + "\n" + checks + "\n")
print(f"Combined proof has {len(code.encode())} bytes")
