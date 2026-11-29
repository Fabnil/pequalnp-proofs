from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "ClippedAlphabet",
    "RoundedTables",
    "AssignmentCaps",
    "RoundedCircuitSemantics",
    "RoundingError",
    "RoundedAssignment",
    "NonexpansiveCertificate",
)
LEVEL = "PEqualNP.ResolutionCover.LevelCircuits"
CLAIMS = {
    **{name: (LEVEL, "theorem") for name in (
        "level_le_roundDown_iff", "roundDown_mem", "roundDown_error",
        "table_roundDown_correct", "binary_rounding_error", "affineThreshold_reads",
        "roundedCompile_accept", "rounded_gate_value", "rounded_error",
        "rounded_bipartite_assignment_gap", "nonexpansive_cutError_bound",
        "nonexpansive_rounding_certificate",
    )},
    "matrix_assignment_caps": ("PEqualNP.ResolutionCover.Assignment", "theorem"),
}

HEADER = """import BoundedLevelAssignment

/-!
# Monotone threshold programs for rounded real gates

Use an ordered real grid to round both operands and the answer of every counted
nonlinear gate. Each output level is computed by the same positive table as in
the exact compiler. Its bottom operand rank is unconditional, so the result
clips to the grid even when a perturbed operand falls outside the interval.

When the grid covers the true nonlinear signals on binary inputs, local
Lipschitz estimates and the coefficients of the intervening affine cuts bound
the accumulated error. A single affine comparison still separates the
perfect-versus-capped assignment promise if this error fits in the score gap.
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
