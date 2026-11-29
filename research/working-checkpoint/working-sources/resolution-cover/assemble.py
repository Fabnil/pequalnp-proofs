from pathlib import Path

stage = Path(__file__).resolve().parent
workspace = stage.parents[2]
degree = stage.parent / "sparse-degree"
search = workspace / "pequalnp-proofs/lean/PEqualNP/Search/Helpers"
modules = [
    degree / "SparseBase.lean",
    stage / "DegreeLocalBase.lean",
    degree / "SparseIndex.lean",
    *(search / name for name in ("Duplicator.lean", "Graph.lean", "SplitGrid.lean", "Tseitin.lean")),
    *(stage / name for name in (
        "LocalWidth.lean", "MatchingCnf.lean", "SparseLocal.lean", "IndexLocal.lean",
        "DegreeLocal.lean", "GridSource.lean", "DegreeWidth.lean",
    )),
]
claims = (
    "local_encoding_no_refutation", "satisfies_cover_iff", "raw_selection_agrees",
    "raw_fiber_exact", "index_fiber_local", "degree_vertex_exact_of_local", "degreeEncoding",
    "degree_satisfiable_source", "grid_3matching_width",
)

header = """import Mathlib
import PEqualNP.Defs

/-!
Resolution width for the CNF of degree-three triple exact cover.

The occurrence-sized matching model uses L-meta-61134 and L-meta-61135.
The degree reduction uses the accepted L-meta-61142. The Tseitin and
Duplicator helpers come from the project's L-alg-002 refutation. These
adaptations retain the project Apache-2.0 license.

The extension evaluates every row flag on arbitrary source assignments.
Each row depends on at most three source variables. An individual cover
axiom follows from the corresponding source clause or from a tautology.
The last theorem applies this substitution to split-grid Tseitin formulas.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in module.read_text().splitlines() if not line.startswith("import ")).strip()
    for module in modules
) + "\n"
checks = "\n".join("#print axioms PEqualNP.ResolutionCover." + name for name in claims)
(stage / "Combined.lean").write_text(proof)
(stage / "CombinedAudit.lean").write_text(proof + "\n" + checks + "\n")
