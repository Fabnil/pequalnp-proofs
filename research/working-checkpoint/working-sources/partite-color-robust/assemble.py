from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "PartiteWeightBoard",
    "PartiteColorLoss",
    "PartiteCollisionInstance",
    "PartiteColorTransfer",
    "PartiteColorApplication",
)
PARTITE = "PEqualNP.SparsePartite"
COLLISION = PARTITE + ".Collision"
CLAIMS = {
    "projected_marked_score": ("PEqualNP.ResolutionCover.BinaryWeights", "theorem"),
    **{name: (PARTITE, "theorem") for name in (
        "sparse_partite_marked_board", "partite_projected_score", "sum_lostTests",
        "feasible_lostTests_zero", "color_lostTests_lower", "projected_partite_color_caps",
        "partite_color_separator_of_board", "sparse_partite_color_family",
    )},
    **{name: (COLLISION, "theorem") for name in (
        "card_test", "negative_obstruction", "positive_feasible", "collision_of_answers",
        "list_lower_of_color_separator", "collision_color_family", "partite_power_error_gap",
        "collision_power_family",
    )},
}
HEADER = """import CliqueColorRobustMatching
import Mathlib.Data.Nat.Log

/-!
# A sparse partite color gap for binary-weight perfect 3DM

One variable edge is tested on each pair of vertices whose parts have a
possible common color. Cross-part pairs outside the test set are fixed
to present. The sparse one-hot CNF records the selected variable edges
on distinct marked triples. A binary projected cover score is its size
minus the number of absent marked edges among the selected vertices.
In a list coloring each monochromatic pair of selected vertices gives
a distinct absent mark, so the color gap survives this reduction.

Input specialization makes the exact affine compression budget depend
on the number of variable edges. The lower bound on real monotone
separation for the list system is supplied as a hypothesis. The final
theorem instantiates the transfer at logarithmic incidence girth with
explicit polynomial bounds on the board size and admissible error.
-/
"""


def assemble():
    bodies = []
    for name in MODULES:
        rows = (STAGE / f"{name}.lean").read_text().splitlines()
        bodies.append("\n".join(row for row in rows if not row.startswith("import ")).strip())
    proof = HEADER + "\n" + "\n\n".join(bodies) + "\n"
    audit = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(proof)
    (STAGE / "CombinedAudit.lean").write_text(proof + "\n" + audit + "\n")


if __name__ == "__main__":
    assemble()
