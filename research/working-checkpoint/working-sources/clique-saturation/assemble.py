from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "CliqueOptimum",
    "CliqueColorGap",
    "CliqueWeightProjection",
    "CliqueColorTransfer",
    "PowerGap",
)
NAMESPACE = "PEqualNP.ResolutionCover.CliqueValue"
CLAIMS = {
    name: (NAMESPACE, "theorem")
    for name in (
        "selectedEdges_card",
        "score_deficit_eq_missing",
        "color_gap",
        "color_cap",
        "clique_marked_weight_board",
        "projected_cover_score",
        "clique_approximates_of_board",
        "projected_clique_color_caps",
        "clique_color_separator_of_board",
        "clique_color_degree_three_family",
        "power_clique_error_gap",
        "power_clique_degree_three_family",
    )
}
HEADER = """import SparseDisjointAssignment
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Cast

/-!
# Clique-coloring gap for binary-weight perfect 3DM

The clique board construction adapts the sparse encoding of L-meta-61134
and L-meta-61135 and the degree-three switch of L-meta-61145. The variables
of its CNF select `k` vertices, and the designated triple for each pair
is used precisely when both vertices are selected. Give a marked triple
its input edge bit and every other triple weight one. The score of a
perfect cover is its fixed cardinality minus the missing edges in the
chosen set. A `c`-coloring gives a missing-edge lower bound by counting
monochromatic pairs and applying Cauchy–Schwarz to the color class sizes.

An additive approximation on one balanced board therefore realizes a
promised real monotone separator after input specialization and one
threshold. Affine compression bounds its size in terms of the graph
edge count and the number of binary monotone gates outside affine regions.
The lower bound on the separator is supplied as a hypothesis. The final
parameter family fixes `n = t^28`, `k = t^23`, `c = t^4`.
-/
"""


def assemble():
    bodies = []
    for module in MODULES:
        rows = (STAGE / f"{module}.lean").read_text().splitlines()
        bodies.append("\n".join(row for row in rows if not row.startswith("import ")).strip())
    proof = HEADER + "\n" + "\n\n".join(bodies) + "\n"
    audit = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(proof)
    (STAGE / "CombinedAudit.lean").write_text(proof + "\n" + audit + "\n")


if __name__ == "__main__":
    assemble()
