from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "CompressionModel",
    "CutSupportCompression",
    "AppendDisjoint",
    "CompressDisjointMax",
    "CompressedAssignmentBound",
)
NAMESPACE = "PEqualNP.ResolutionCover.Assignment"
CLAIMS = {
    name: (NAMESPACE, "theorem") for name in (
        "BinaryDisjointMax.policy",
        "cutInputSupport_subset",
        "cutInputSupport_disjoint",
        "appendDisjointMaximum",
        "appendDisjointAffine",
        "compress_disjoint_max",
        "compressed_disjoint_assignment_gate_bound",
        "disjoint_assignment_maxima_large_error",
        "disjoint_assignment_maxima_small_error",
    )
}
HEADER = """import RobustAssignmentCuts

/-!
# Binary compression with disjoint affine supports

Cut a circuit at its maximum gates. The affine form on the resulting
coordinates depends positively only on pairwise disjoint raw variable
supports. Compile a form by appending its bias and then one binary
weighted addition for each positive term. The old signals retain their
values and supports. This allows the compressor to process the maxima
in order and to end with one more affine form.

With `d` inputs and `a` maxima, the resulting circuit has at most
`2*(a+1)*(d+a+1)` total gates. It agrees with the original circuit
on every real input. The assignment size bound then depends on the
original maximum count even when the affine sums have arbitrary fan-in.

For binary assignment of order `n=512*t`, at additive error at most
`15*n/8192` the number `a` of maxima satisfies
`2^(8*t) ≤ 2*(n+1)*(n^2+1)*(a+1)`.
At additive error at most `n/4096`, the exponent is `41*t`.
-/

"""


if __name__ == "__main__":
    source = HEADER + "\n\n".join(
        "\n".join(line for line in (STAGE / f"{name}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for name in MODULES
    ) + "\n"
    checks = "\n".join(f"#print axioms {namespace}.{name}"
                       for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(source)
    (STAGE / "CombinedAudit.lean").write_text(source + "\n" + checks + "\n")
