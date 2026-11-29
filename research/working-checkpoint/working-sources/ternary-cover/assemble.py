from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = ("CorrelationSandwich", "TernaryWeights", "RelaxationVertices", "TernaryRelaxations")
NS = "PEqualNP.ResolutionCover.Polytope"
CLAIMS = {
    name: (NS, "theorem") for name in (
        "correlation_sandwich_inequality_bound",
        "correlation_sandwich_inequality_bound_real",
        "ternaryWeight_values", "weightedScore_ternaryWeight",
        "LinearFormulation.convex", "eq_point_of_sum_score", "satPolytope_subset_of_score",
        "ternary_relaxation_inequality_bound", "matching_total", "ternary_matching_attains",
        "matching_subset_of_mask_tests", "matchingMaskTests_matching",
        "matching_ternary_relaxation_lower_bound",
    )
}

HEADER = """import PerfectCoverTropicalOptimization

/-!
# Linear relaxation lower bounds from ternary matching queries

The correlation rectangle argument needs the prescribed vertices and valid
inequalities. It therefore applies to a set between the correlation polytope
and the intersection of those halfspaces.

On the sparse balanced perfect 3DM boards, assign weight two to read diagonal
coordinates, zero to read off-diagonal coordinates, and one elsewhere. On the
slice of the common matching cardinality, the upper bounds on these objectives
give the correlation inequalities after coordinate projection. Adding the
slice keeps the number of inequalities.

Matching indicators can be required directly. They are also forced by the
unit box, a cap on total mass, and attainment on each matching's binary mask.
-/
"""


if __name__ == "__main__":
    source = HEADER + "\n\n".join(
        "\n".join(line for line in (STAGE / f"{name}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for name in MODULES
    ) + "\n"
    axioms = "\n".join(f"#print axioms {ns}.{name}" for name, (ns, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(source)
    (STAGE / "CombinedAudit.lean").write_text(source + "\n" + axioms + "\n")
