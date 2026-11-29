from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = ("MinProjectedScore", "ReflectedInputCircuit", "MinimumColorTransfer", "MinimumColorFamily")
PARTITE = "PEqualNP.SparsePartite"
BASE = "PEqualNP.ResolutionCover"
CLAIMS = {
    **{name: (BASE + ".BinaryWeights", "theorem") for name in (
        "minimumWeightWires_levels", "minimumWeightWires_apply",
    )},
    **{name: (BASE + ".MonotoneReal", "theorem") for name in (
        "eval_reflect", "reflect_shifted_input_real", "reflect_shifted_input",
    )},
    **{name: (PARTITE, "theorem") for name in (
        "projected_minimum_score", "projected_minimum_color_caps", "minimum_color_separator",
    )},
    **{name: (PARTITE + ".Collision", "theorem") for name in (
        "positive_penalty_gap", "positive_penalty_le_shore", "balanced_minimum_color_family",
    )},
}
HEADER = """import PoweredRelativeMatching

/-!
# Minimum perfect-cover weights on two-level inputs

Every selected row contributes the base weight. Each absent selected
test adds a common penalty at its marked row. The resulting minimum
gap is transferred by reflecting a monotone real circuit and shifting
its input, with explicit overhead before a single output threshold.

The same fixed degree-three board handles any finite factor with
weights zero and one. With positive integral weights, a factor R is
handled by adding a penalty one larger than the floor of the baseline
slack divided by the color deficit. For R no greater than the number
of colors, the larger weight is at most the shore size plus one.
-/
"""


def assemble():
    bodies = []
    for name in MODULES:
        rows = (STAGE / f"{name}.lean").read_text().splitlines()
        bodies.append("\n".join(row for row in rows if not row.startswith("import ")).strip())
    proof = HEADER + "\n" + "\n\n".join(bodies) + "\n"
    audit = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(proof)
    (STAGE / "CombinedAudit.lean").write_text(proof + "\n" + audit + "\n")


if __name__ == "__main__":
    assemble()
