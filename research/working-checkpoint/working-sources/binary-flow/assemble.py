from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "PairedCoverRead", "PairedCorrelation", "BinaryRailWeights", "BinaryMatchingWitness",
    "BinaryRelaxation",
)
COVER = "PEqualNP.ResolutionCover.PerfectCover"
POLY = "PEqualNP.ResolutionCover.Polytope"
FLOW = "PEqualNP.ResolutionCover.ScaledMaxPlus"
CLAIMS = {
    "modeTap": (COVER, "noncomputable def"),
    **{name: (COVER, "theorem") for name in ("modeTap_true", "modeTap_complement")},
    **{name: (POLY, "theorem") for name in (
        "correlation_paired_polytope_projection", "binaryBoardWeight_values",
        "binaryBoardWeight_score", "binaryRailWeight_score", "weightedScore_binary_lipschitz",
    )},
    **{name: (FLOW, "def") for name in (
        "ApproximatesBinaryOptimization", "BoundedInterceptWitnesses",
    )},
    **{name: (FLOW, "theorem") for name in (
        "boundedInterceptWitnesses_of_nonneg_constants", "binary_flow_near_matching",
        "binary_approximate_correlation_formulation", "binary_approximate_matching_maximum_lower_bound",
        "binary_approximate_matching_growing_girth",
    )},
}

HEADER = """import ApproximateScaledMaxPlusMatching

/-!
# Additive approximation on binary perfect 3DM costs

The existing sparse cover has two distinct rows for the two modes of each
variable. Every perfect cover selects exactly one row in each such pair. Reading
the true modes of the correlation variables recovers the correlation polytope.
The complementary modes allow each shifted correlation inequality to be tested
using a binary objective.

For a circuit with a flow attaining each perfect matching mask at intercept at
least −γ, a binary additive error ε gives a relaxation with 2a+4n²+2 inequalities
and correlation slack at least −(9ε+3γ). Nonnegative constant gates suffice for
γ = 0. The shifted correlation formulation lower bound is an explicit hypothesis
of the Lean transfer and is supplied by Braun, Fiorini, Pokutta and Steurer,
Approximation Limits of Linear Programs, Theorem 6.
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
