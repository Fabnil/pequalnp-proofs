from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "AffineMonotoneCuts", "AffineMonotoneCompression", "ExtremumConstructors", "AffineMonotoneTransfer",
    "AssignmentBinaryGap", "AssignmentAffineLowerBound",
)
AFFINE = "PEqualNP.ResolutionCover.AffineMonotone"
ASSIGNMENT = "PEqualNP.ResolutionCover.Assignment"
CLAIMS = {
    **{name: (AFFINE, "noncomputable def") for name in ("cutBias", "cutCoeff")},
    **{name: (AFFINE, "theorem") for name in (
        "cutCoeff_nonneg", "cutCoeff_zero_of_later", "cutAffine_eq_of_known", "compress_to_monotone_real",
        "eval_constant", "eval_scale", "eval_add", "eval_maximum", "eval_minimum",
    )},
    "sparse_partite_affine_monotone_lower_bound": ("PEqualNP.SparsePartite", "theorem"),
    **{name: (ASSIGNMENT, "theorem") for name in (
        "assignment_threshold", "assignment_affine_monotone_lower_bound",
    )},
}

HEADER = """import SparsePartiteBinaryMatching

/-!
# Lower bounds with free monotone affine gates

A circuit may use arbitrary-fan-in affine gates with nonnegative coefficients
and signed offsets. Count only its arbitrary binary nondecreasing gates.
With d inputs and a such gates, affine expansion yields an equivalent fan-in
two monotone real circuit with at most 2(a+1)(d+a+1) vertices. In particular,
the count can be the total number of binary minima and maxima.

The sparse partite reduction transfers this cost bound to the degree-three
perfect 3DM family. A separate symmetric input projection and a threshold
apply it to weighted bipartite assignment. The combinatorial circuit lower
bounds used by these transfers are explicit hypotheses.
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
