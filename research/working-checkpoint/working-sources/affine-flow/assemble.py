from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "ScaledCircuit", "AffineFormulation", "FlowEvaluation", "OptimalFlow",
    "TernaryCircuitBound", "ExactTernaryCosts",
)
NS = "PEqualNP.ResolutionCover.ScaledMaxPlus"
CLAIMS = {name: (NS, "theorem") for name in (
    "affine_flow_formulation", "flow_slopes_nonneg", "flow_sound", "flow_attains",
    "weightedScore_coordinateWeight", "weightedScore_mask", "zeroIntercept_formulation",
    "zeroIntercept_attains", "ternary_checks_relaxation", "exact_ternary_implies_checks",
    "matching_ternary_maximum_lower_bound", "matching_ternary_maximum_growing_girth",
)}

HEADER = """import PerfectCoverTernaryRelaxations

/-!
# Ternary costs for scaled max-plus with signed constants

The circuit model adapts the real gates from SignedTropicalPerfectMatching to
an arbitrary coordinate type. A gate-use flow gives affine forms of the input
weights. Its formulation has two inequalities per maximum gate, one for each
choice of operand. The flow with an optimal choice at each maximum attains the
circuit value, including with shared or repeated operands.

For each perfect matching, its binary mask and its double, together with the
zero input, force an attaining affine form to have intercept zero. The slopes
then define a relaxation satisfying the earlier ternary objective tests. This
gives a maximum-gate lower bound on the same sparse high-girth boards.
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
