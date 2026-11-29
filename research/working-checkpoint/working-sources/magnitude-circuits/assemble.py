from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "MagnitudeSetup",
    "MixedCut",
    "DeficitMagnitude",
    "GeometricAlphabet",
    "MagnitudeCompiler",
    "MagnitudeGap",
    "MagnitudeAssignment",
)
LEVEL = "PEqualNP.ResolutionCover.LevelCircuits"
CLAIMS = {
    name: (LEVEL, "theorem") for name in (
        "one_le_cutMagnitude", "count_mul_add_one_le_cutMagnitude", "nonlinear_rank_lt",
        "nonlinear_rank_cap", "counted_gate_shape", "affine_cut_mixed", "round_mixed_bound",
        "minPlus_propagate_mixed", "constant_cutError_le", "deficit_nonlinear_magnitude",
        "geometricAlphabet_firstPositive", "geometricAlphabet_spacing", "geometricAlphabet_ceil_top",
        "mixed_deficit_compilation", "assignment_baseline_bounds", "mixed_deficit_assignment_gap",
        "magnitude_bounded_binary_assignment",
    )
}

HEADER = """import RelativeDeficitAssignment

/-!
# A coefficient magnitude bound suffices for rounding binary assignments

Work in the deficit circuit of a monotone scaled max-plus circuit. Let a
be the number of maxima, d the number of inputs, U a bound for the cut
coefficients and W = 1 + (d+a)U. Each minimum has a zero-shift branch,
so true nonlinear operands and results are bounded by W^a.

Rounding on a geometric grid with ratio R and first positive level τ has
a one-sided mixed error bound at the final affine cut. The relative factor
is R^(2a) and the additive allowance is 2Λτ W^(a+1) for Λ ≥ R^(2a).
The assignment theorem chooses the grid explicitly and separates perfect
matchability from maximum matching size at most floor(n/2) for additive
error at most n/8 on binary weights. Only an upper bound for the cut
coefficients enters the grid.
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
