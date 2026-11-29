from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "QuantizedPins",
    "OneComplementPrecision",
    "RealNegationCollapse",
    "UniversalOneComplement",
    "QuantizedRelativeFamily",
)
CLAIMS = {
    **{name: ("PEqualNP.ResolutionCover.InternalNot", "theorem") for name in (
        "levelRank_mono", "levelRank_injOn", "levelRank_le_width", "exists_pinned_quantized_box",
        "negative_hamming_needs_levels", "wireNotDepth_le_notCount",
        "complementValues_card", "real_negation_collapse", "one_complement_universal_iff",
        "quantized_negations_of_single",
    )},
    **{name: ("PEqualNP.SparsePartite.Collision", "theorem") for name in (
        "relative_quantized_band_separator", "relative_quantized_family",
        "uniform_quantized_family", "geometric_quantized_family",
        "single_quantized_relative_family", "single_uniform_quantized_family",
    )},
}
HEADER = """import LayeredNotMatchingLowerBound

/-!
# Precision bounds for real complements in maximum-weight perfect 3DM

A complement computes 1-z. Let A_g be the finite set of possible
output levels of complement g on the legal binary inputs. Fixing all
shallower complements makes g antitone on a comparable pair, as before.
Its rank within A_g has values from 0 through |A_g|-1. A layer i has
a sum of ranks bounded by p_i = sum_g (|A_g|-1) over that layer.
Equal sums on comparable endpoints fix every rank at that layer
once earlier layers agree. Thus N = product_i (p_i+1) intervals
suffice to pin all complements in one interval. The original Boolean
count uses A_g = {0,1}.

Geometric groups of 2^N-1 copies preserve relative error 1/200.
Single-copy groups use N copies at relative error 1/(100*N).
The counted gate bound remains L ≤ 2*(g+1)*(u+g+1)+1 for u compact
test bits and g binary nondecreasing real gates.

## A sharp universal alphabet

With one real complement every real-valued function on n input bits
can be computed by n+5 nodes, with only one counted gate. The
complement needs no more than n+1 values, all in [0,1]. In the
construction it reads the normalized Hamming count. If the
injective affine code is z = sum a_i*x_i with 0 ≤ a_i ≤ M, compute
1-M*sum x_i once and then add sum (M-a_i)*x_i to recover 1-z.
The two numbers (z,1-z) encode the cube as an antichain. A single
nondecreasing binary gate reads the prescribed function on this
antichain. The binary encoding is related to the unary lookup
construction in Jukna, Proposition 9.23.

The negative Hamming weight proves sharpness for the universal
problem. At two distinct inputs of a maximal increasing chain,
the output strictly drops. If the sole complement agreed, all
other gates would evaluate in the nondecreasing direction.
Consequently its output needs n+1 distinct values. The result
counts each arbitrary monotone real primitive as one gate.

## Application

With the earlier expanding lists of four colors per part,
m = Θ(c log c) and h = floor(log₂(c)/2), a base board has
O(c^(7/2)*(log c)^2) triples. The external list separator bound
L = 2^Ω(c) follows from de Rezende and Vinyals, Theorems 11 and
28 and Lemma 20 (https://doi.org/10.4230/LIPIcs.CCC.2025.36).
For one complement with K = floor(log₂ c) permitted levels, the
geometric family at error 1/200 uses at most c copies.
The resulting degree-three boards of logarithmic incidence girth
require 2^Ω(T^(2/9)/(log T)^(4/9)) counted gates with
K = Θ(log T), where T is the number of triples.

For exact optimization one can take K = 2^floor(c/log₂ c)
single copies. Then log T = Θ(c/log c), so the counted gate
bound is 2^Ω(log T*log log T). The allowed number of levels is
at least a constant times T/((log T)^(7/2)*(log log T)^(11/2)).
Incidence girth is Ω(log log T). Lean verifies the finite
transfers and the sharp universal alphabet. The existence of the
expanding lists and the numerical value of L enter externally.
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
