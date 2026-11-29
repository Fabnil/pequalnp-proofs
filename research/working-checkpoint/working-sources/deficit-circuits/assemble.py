from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "DeficitNormalization",
    "RelativeGrid",
    "RelativeCutBound",
    "RelativeCompiler",
    "DeficitAssignment",
)
ROOT = "PEqualNP.ResolutionCover"
CLAIMS = {
    **{name: (f"{ROOT}.AffineMonotone", "theorem") for name in (
        "deficit_nonlinearGates", "deficit_cutBias_zero", "eval_deficit_step",
        "nonlinear_slacks", "deficit_nonlinear_shape", "eval_deficit", "eval_deficit_zero",
    )},
    **{name: (f"{ROOT}.LevelCircuits", "theorem") for name in (
        "relative_roundDown", "relative_roundDown_with_floor", "affine_cut_relative",
        "relative_compilation", "minPlus_positiveScale", "deficit_relative_certificate",
        "assignment_deficit_caps", "relative_deficit_assignment_gap",
    )},
}

HEADER = """import RoundedMonotoneAssignment

/-!
# Relative rounding of deficits in monotone max-plus circuits

Measure each signal by its deficit from the all-one evaluation. Affine gates
then have zero bias, and a maximum becomes a minimum with nonnegative shifts,
one of which is zero. The counted gate set is unchanged.

Nonnegative affine cuts and positive subhomogeneous gates preserve a common
relative error factor. On a geometric grid with a spare margin above zero,
rounding both operands and the answer at a counted gate loses two factors of
the grid ratio. Thus the error factor depends on the counted gates alone.
The binary assignment promise is preserved when the perfect-case deficit
bound times this factor is strictly below the capped-case deficit bound.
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
