from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "TupleBits", "PowerPartiteFormula", "TupleInputCircuit", "ScorePower", "MarkedSourceBoard",
    "PoweredCoverScore", "PoweredColorTransfer", "PoweredColorFamily", "ExplicitPowerGap",
)
BASE = "PEqualNP.ResolutionCover"
PARTITE = "PEqualNP.SparsePartite"
CLAIMS = {
    **{name: (BASE + ".MonotoneReal", "theorem") for name in (
        "bitValue_tupleBits", "eval_withInputPrefix", "precompose_tuple_bits",
    )},
    **{name: (BASE + ".BinaryWeights", "theorem") for name in (
        "marked_source_board", "factor_implies_relative",
    )},
    **{name: (PARTITE + ".Power", "theorem") for name in (
        "source_satisfies_iff_fill", "occurrence_count", "slot_count", "tuple_score_power",
        "powered_partite_board", "powered_cover_score", "powered_cover_reads", "powered_cover_lifts",
    )},
    **{name: (PARTITE + ".Collision", "theorem") for name in (
        "exists_power_relative_gap", "powered_color_separator", "powered_color_family",
        "uniform_power_gap", "integer_factor_power_gap",
    )},
}
HEADER = """import RelativeColorRobustMatching
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Raising the projected perfect-cover score to a power

Extend the sparse source formula by one bit for every ordered tuple of
tests. Its value is the conjunction of the selected-test bits. Assign
the corresponding marked triple the conjunction of the input test
bits, with all other weights zero. Distributivity gives the power of
the original selected score, including tuples with repeated tests.

Input conjunctions share raw inputs and cost at most one constant plus
one chain per tuple. After affine compression, one threshold separates
the original list-coloring promises. The marked board retains degree
three and any prescribed incidence girth. A power depending only on
the tolerance works for every relative error less than one. The final
theorem gives a logarithmic power for an integer approximation factor.
-/
"""


def assemble():
    bodies = []
    for name in MODULES:
        lines = (STAGE / f"{name}.lean").read_text().splitlines()
        bodies.append("\n".join(line for line in lines if not line.startswith("import ")).strip())
    proof = HEADER + "\n" + "\n\n".join(bodies) + "\n"
    audit = "\n".join(f"#print axioms {ns}.{name}" for name, (ns, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(proof)
    (STAGE / "CombinedAudit.lean").write_text(proof + "\n" + audit + "\n")


if __name__ == "__main__":
    assemble()
