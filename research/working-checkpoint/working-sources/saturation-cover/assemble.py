from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "FiniteCover",
    "CircuitCover",
    "AssignmentColumnCover",
    "DensityLower",
    "SaturationExample",
    "SparseDensityLower",
)
SATURATION = "PEqualNP.ResolutionCover.Saturation"
SPARSE = "PEqualNP.ResolutionCover.SparseAssignment"
CLAIMS = {
    "exists_equiv_cover": (SATURATION, "theorem"),
    "exists_perm_trans_cover": (SATURATION, "theorem"),
    "disjoin_copies": (SATURATION, "theorem"),
    "relabel_atMostMatched": (SATURATION, "theorem"),
    "covered_assignment_compiler": (SATURATION, "theorem"),
    "partial_saturation_approx_assignment_lower_bound": (SATURATION, "theorem"),
    "density_cover_budget": (SATURATION, "theorem"),
    "dense_saturation_approx_assignment_lower_bound": (SATURATION, "theorem"),
    "saturation_density_tradeoff": (SATURATION, "theorem"),
    "edgeBoost_approximates": (SATURATION, "theorem"),
    "edgeBoost_saturators_count": (SATURATION, "theorem"),
    "edgeBoost_misses_some_permutation": (SATURATION, "theorem"),
    "assignment_board_dense_saturation_maxima_lower": (SPARSE, "theorem"),
    "degree_three_dense_saturation_family": (SPARSE, "theorem"),
}
HEADER = """import AssignmentSaturationCompiler
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log

/-!
# Partial saturation of binary assignment approximations

A Boolean test for the all-one value is amplified by a disjunction of
column relabellings. A finite counting argument covers every permutation
mask using a small family of shifts of any sufficiently dense subset.
Column permutations preserve capped matching size. Monotonicity of the
real evaluator lifts success from a permutation mask to any supergraph.

The resulting exact gate bound gives a tradeoff between the density of
permutation masks attaining the all-one value and the number of binary
maxima in an approximate real assignment circuit. The marked weight
projection transfers it to fixed degree-three perfect 3DM boards. The
Boolean lower bound for the promised matching separator is a hypothesis.
-/
"""


def assemble():
    parts = []
    for module in MODULES:
        lines = (STAGE / f"{module}.lean").read_text().splitlines()
        body = "\n".join(line for line in lines if not line.startswith("import ")).strip()
        if module == "FiniteCover":
            body = body.split("\ntheorem half_cover_budget ", 1)[0].rstrip()
            body += f"\n\nend {SATURATION}"
        parts.append(body)
    proof = HEADER + "\n" + "\n\n".join(parts) + "\n"
    (STAGE / "Combined.lean").write_text(proof)
    audit = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "CombinedAudit.lean").write_text(proof + "\n" + audit + "\n")


if __name__ == "__main__":
    assemble()
