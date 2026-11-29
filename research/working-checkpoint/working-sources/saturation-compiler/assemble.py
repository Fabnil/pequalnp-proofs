from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "SaturationRules",
    "AppendBoolean",
    "AssignmentSaturationCases",
    "SaturationCompiler",
    "SaturationAssignmentLower",
    "SparseExactSaturation",
)
CLAIMS = {
    name: ("PEqualNP.ResolutionCover." + namespace, "theorem")
    for namespace, names in (
        ("Assignment", (
            "cut_atBaseline_iff", "max_atBaseline_iff", "matrix_saturation_of_integral_gap",
        )),
        ("Saturation", (
            "appendConjunction", "compile_baseline_eq", "saturated_assignment_compiler",
            "saturated_approx_assignment_lower_bound", "exact_assignment_lower_bound",
            "integral_assignment_lower_bound", "calibrated_assignment_lower_bound",
        )),
        ("SparseAssignment", (
            "assignment_board_exact_maxima_lower", "degree_three_exact_saturation_family",
        )),
    )
    for name in names
}
HEADER = """import SparseDisjointAssignment

/-!
# Boolean compilation of equality with an all-one baseline

For a circuit with nonnegative affine weights and binary maxima, compile
equality with the all-one value into an AND/OR circuit. Across an affine
region, its baseline is attained exactly when all cut coordinates with
positive coefficients reach theirs. A maximum uses OR on the operands
that win at the all-one input. These comparisons are fixed for the given
real circuit. The result is a nonuniform existence theorem for an
ordinary circuit with ordered wires, and the size depends only on the
input count and the number of maxima.

The application to assignment gives a monotone separator for perfect
matrices and capped matrices in three cases. These are exact optimization,
integer outputs with additive error below one, and a normalized majorant.
A two-sided approximation also suffices if every perfect matrix already
attains the all-one value. The exact result transfers to the degree-three
perfect 3DM family using its marked weights. All application statements
take the Boolean matching lower bound as an explicit hypothesis.
-/

"""


if __name__ == "__main__":
    source = HEADER + "\n\n".join(
        "\n".join(line for line in (STAGE / f"{name}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for name in MODULES
    ) + "\n"
    audit = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(source)
    (STAGE / "CombinedAudit.lean").write_text(source + "\n" + audit + "\n")
