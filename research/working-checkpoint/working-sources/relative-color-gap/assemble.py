from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = ("ZeroMarkedScore", "RelativePartiteColor", "RelativeBoardFamily")
COLLISION = "PEqualNP.SparsePartite.Collision"
BINARY = "PEqualNP.ResolutionCover.BinaryWeights"
CLAIMS = {
    "projected_zero_marked_score": (BINARY, "theorem"),
    **{name: (COLLISION, "theorem") for name in (
        "unique_positive_test", "card_positive_tests", "zero_projected_partite_score",
        "relative_projected_color_caps", "relative_partite_color_separator",
        "collision_relative_color_family", "balanced_list_relative_gap",
        "balanced_relative_log_girth_family",
    )},
}
HEADER = """import PartiteColorRobustMatching
import Mathlib.Data.Nat.Sqrt

/-!
# Relative approximation on sparse perfect 3DM boards

Give the unmarked triples weight zero. A transversal uses exactly one
test for each part pair whose color lists intersect. Its projected
perfect-cover weight therefore equals the number of these pairs minus
its missing selected tests. The coloring deficit is compared against
this smaller positive optimum to obtain a relative error gap.

The circuit separator uses the same exact affine compression and one
output threshold. The final case verifies a relative tolerance of 1/200
when there are 2c parts, c colors and at most 64c intersecting part pairs.
It gives explicit size and logarithmic incidence girth bounds. The lower
bound for separating the list-coloring promises is supplied separately.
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
