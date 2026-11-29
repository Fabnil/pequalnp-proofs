from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "PositiveIntegerObjectives", "AffineShiftInputs", "ScaledWeightArithmetic",
    "ScaledPositiveWires", "ScaledPositiveScore", "ScaledPositiveTransfer", "ScaledPositiveFamily",
)
CLAIMS = {
    **{name: ("PEqualNP.ResolutionCover.InternalNot", "theorem") for name in (
        "interval_budget_of_boolean", "interval_budget_of_single", "exists_pinned_legal_box",
    )},
    "affine_shift_input_real": ("PEqualNP.ResolutionCover.MonotoneReal", "theorem"),
    "two_positive_weights_integer": ("PEqualNP.ResolutionCover.BinaryWeights", "theorem"),
    **{name: ("PEqualNP.SparsePartite.Collision", "theorem") for name in (
        "scaledPrefixMass_margin", "positive_weight_bit_bound", "positivePrefixWeight_levels",
        "positiveActiveWeight_levels", "positiveActiveWeight_between", "scaled_positive_score",
        "scaled_positive_color_caps_at", "scaled_positive_separator", "scaled_positive_family",
    )},
}
HEADER = """import QuantizedNegationMatchingLowerBound

/-!
# Constant relative error with geometrically scaled positive weights

A fixed board is formed from r copies of the marked partite board.
All weights have baseline one. On each copy j the increase at a
marked row is H*2^j, where H is the total number of selected rows.
The upper weight is fixed for each row before choosing any input.
The monotone chain turns on marks copy by copy.

Let I count the intersecting list pairs. With copy j active, the
positive score is H plus I times the sum of scales through j.
A list-colored input loses at least c times the active scale.
The sum of earlier scales and the active scale is at most twice the
active scale, and H is at most the active scale. With I ≤ 28*c the
relative error 1/200 leaves a strict score gap in every interval.

Thus r copies suffice at constant relative error whenever the
complement budget permits pinning on r adjacent intervals. This
includes one real complement with at most r levels, b Boolean NOT
gates at arbitrary depth when 2^b ≤ r, or any layered precision
budget with product_i(p_i+1) ≤ r. The separator budget is
2*(g+1)*(u+g+1)+2*u+2. The affine input prefix adds the last 2*u+2
vertices together with the threshold.

For T triples, the integer weights are at most 1+T*2^r. Each fits
in r+floor(log₂(T+1))+1 bits. There are also just two predetermined
choices per row. The conclusion therefore holds on the smaller
domain described by one choice bit per row, as well as for
approximators and precision budgets valid on the whole integer range.

## Application

For the expanding four-palette lists, take m = Θ(c log c) and
h = floor(log₂(c)/2). The base board has at most
O(c^(7/2)*(log c)^2) triples, and the external lower bound
L = 2^Ω(c) follows from de Rezende and Vinyals, Theorems 11 and 28
and Lemma 20 (https://doi.org/10.4230/LIPIcs.CCC.2025.36).

Taking r = 2^floor(log₂(c)) gives logarithmic incidence girth and
2^Ω(T^(2/9)/(log T)^(4/9)) counted gates at error 1/200.
A single real complement may have r = Θ(c) values. Alternatively
the class allows floor(log₂(c)) Boolean complement gates.

Taking r = 2^floor(c/log₂(c)) gives c = Θ(log T*log log T) and
2^Ω(log T*log log T) counted gates at the same relative error.
The budget r for a sole real complement is at least a constant
times T/((log T)^(7/2)*(log log T)^(11/2)). Equivalently, the
Boolean count is log₂ T-O(log log T) with no nesting restriction.
Incidence girth is Ω(log log T), and even the full binary writing
of all weights takes O(T^2) bits since r ≤ T. Lean checks the
finite board, weights, transfer, and bit-length inequality.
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
