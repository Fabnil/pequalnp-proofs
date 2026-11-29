from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "DistanceBase", "SlopeDistance", "WeightedCostGeometry", "ExpandedFormulation",
    "ApproxMatchingWitness", "ApproxCorrelationRelaxation",
)
POLY = "PEqualNP.ResolutionCover.Polytope"
FLOW = "PEqualNP.ResolutionCover.ScaledMaxPlus"
CLAIMS = {
    **{name: (POLY, "theorem") for name in (
        "l1Distance_le_of_submask_bounds", "l1Distance_readCoordinates_le", "slack_l1_lipschitz",
        "weightedScore_submask_le", "weightedScore_submask_eq",
    )},
    "LinearFormulation.l1Expansion": (POLY, "noncomputable def"),
    "LinearFormulation.restrictLE": (POLY, "noncomputable def"),
    **{name: (FLOW, "theorem") for name in (
        "approximate_flow_near_matching", "highAffineForms_formulation",
        "approximate_correlation_formulation", "approximate_matching_maximum_lower_bound",
        "approximate_matching_growing_girth",
    )},
}

HEADER = """import ScaledMaxPlusTernaryMatching

/-!
# Additive approximation on ternary perfect 3DM costs

For a flow attaining the circuit value on a perfect matching mask, the bounds
on every submask control the aggregate slope deficit. The slope is within
8 times the error of the indicator in l1 distance. Keep affine forms whose
value at all ones reaches the lowered target, project to correlation
coordinates, and take an l1 expansion. The resulting linear relaxation has
2a+2n²+2 inequalities, contains the correlation polytope, and violates none of
the correlation inequalities by more than 10 times the additive error.

The circuit lower bound takes the shifted correlation formulation bound as
a hypothesis. For a fixed error this is supplied by Theorem 6 of Braun,
Fiorini, Pokutta and Steurer, Approximation Limits of Linear Programs.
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
