from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "PositiveCap",
    "CutForms",
    "CutDiagrams",
    "BoundedRescale",
    "DeficitDiagram",
    "ProductScales",
    "PathAssignment",
)
NAMESPACE = "PEqualNP.ResolutionCover.PathScale"
CLAIMS = {
    name: (NAMESPACE, "theorem") for name in (
        "cap_mul_of_one_le", "cap_sum", "cap_weightedBit", "CutForm.cap_rescale_eq",
        "Diagram.cap_rescale_eq", "Diagram.eval_rescale_eq_of_lt",
        "Diagram.rescaleCap_bounded", "deficitDiagram_prior_zero_of_not_lt",
        "gateValue_deficitDiagram", "eval_deficitDiagram", "ProductCover.minimumScale_pos",
        "ProductCover.compatible", "binary_assignment_bounded_path_normalization",
    )
}

HEADER = """import RelativeDeficitAssignment

/-!
# Coefficient normalization by positive path products

Cut the deficit circuit at its counted minima. Scale each live minimum
by the least positive product along an output path. A bound on the ratios
of path products then puts the nonzero inter-minimum weights in [1, ρ].

After changing units, cap the raw Boolean weights and the nonnegative
offsets at T. A nonzero inter-minimum weight at least one preserves
saturation at T, so the output capped at T is unchanged.
For binary assignment with error at most n/8, the true deficit is strictly
less than T = 2n. The normalized diagram thus preserves its output exactly
and all coefficients are at most max(2n, ρ).
-/

"""


if __name__ == "__main__":
    source = HEADER + "\n\n".join(
        "\n".join(line for line in (STAGE / f"{name}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for name in MODULES
    ) + "\n"
    checks = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(source)
    (STAGE / "CombinedAudit.lean").write_text(source + "\n" + checks + "\n")
