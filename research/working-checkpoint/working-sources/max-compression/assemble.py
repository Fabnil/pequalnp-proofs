from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "AffineGateCuts", "MaxPrefixCount", "MonotoneRealAffineAppend", "MaxGateCompression",
    "SignedBinaryMaxGates",
)
SCALED = "PEqualNP.ResolutionCover.ScaledMaxPlus"
REAL = "PEqualNP.ResolutionCover.MonotoneReal"
CLAIMS = {
    **{name: (SCALED, "noncomputable def") for name in ("cutBias", "cutCoeff")},
    **{name: (SCALED, "theorem") for name in (
        "cutCoeff_nonneg", "cutCoeff_zero_of_later", "cutAffine_eq_of_known",
        "prefixMaxCount_zero", "prefixMaxCount_full", "prefixMaxCount_step",
        "compress_to_monotone_real", "binary_signed_maximum_gate_lower_bound",
    )},
    "compressionBudget": (SCALED, "def"),
    **{name: (REAL, "theorem") for name in (
        "eval_inputAndZero", "eval_appendGate_previous", "eval_appendGate", "appendAffine", "appendMaximum",
    )},
}

HEADER = """import MonotoneRealBinaryMatching

/-!
# Maximum-gate lower bounds on binary perfect matching weights

Treat each maximum as a fresh input while expanding the addition and scale
gates. Each resulting affine form has nonnegative coefficients and depends
only on the input coordinates and on maxima already computed at its use.
Take two affine forms and one maximum per original maximum, plus one affine
form at the output. For d input coordinates and a maxima this yields an exact
monotone real circuit with at most 2(a+1)(d+a+1) vertices.

The binary perfect 3DM reduction adds one threshold. A lower bound for real
monotone CLIQUE circuits thus yields a bound on the number of maxima in the
original approximating circuit, with no restriction on its real constants.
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
