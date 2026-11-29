from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = ("NotDepth", "LayerStateCount", "PinNotDepthBox", "NotDepthRelativeFamily")
CLAIMS = {
    **{name: ("PEqualNP.ResolutionCover.InternalNot", "theorem") for name in (
        "wireNotDepth_pos_of_not", "eval_not_antitone_of_depth_eq",
        "exists_equal_adjacent_layer_states", "notDepthBudget_of_total",
        "notDepthBudget_one_iff", "exists_pinned_depth_box",
    )},
    **{name: ("PEqualNP.SparsePartite.Collision", "theorem") for name in (
        "relative_not_depth_band_separator", "relative_not_depth_family",
        "uniform_not_depth_family", "geometric_not_depth_family",
        "geometric_bounded_not_depth_family", "parallel_not_relative_family",
    )},
}
HEADER = """import InternalNotMatchingLowerBound

/-!
# Lower bounds for relative 3DM approximation at bounded NOT depth

The NOT depth of a wire is the maximum number of NOT gates on a path
to that wire. Affine edges with zero coefficient are omitted. Fixing
the NOT outputs of smaller depth makes each NOT at the next depth
antitone on comparable inputs. Boolean values at the endpoints give
a downward inclusion of the sets of true NOT outputs in that layer.

For a layer of capacity p_i, the number of true values has p_i+1
possibilities. Equal tuples of these counts on comparable endpoints
force all NOT outputs to agree by induction on depth. The adjacent
interval argument therefore needs N = product_i (p_i+1) intervals.
This is the layer count used in the extension of Markov's theorem
by Sung and Tanaka (https://doi.org/10.1016/j.ipl.2004.01.003).
Here it applies to the NOT outputs of circuits with ordinary real
monotone gates and gives an interval where pinning preserves the
gate count.

The preceding marked-copy construction gives a relative error of
1/(100*N) on N equally sized single-copy intervals. Grouping copies
in sizes 1,2,4,... gives relative error 1/200 on 2^N-1 copies.
Every board is balanced, has incidence degree at most three, and
retains the base incidence girth. The separator lower bound L and
the counted binary nondecreasing gates g satisfy
L ≤ 2*(g+1)*(u+g+1)+1, where u is the compact number of test bits.

## Application

Use the four-palette expanding lists already described in
BudgetedComplementMatchingLowerBound. For c colors take
m = Θ(c log c) and h = floor(log₂(c)/2). The base board has
O(c^(7/2)*(log c)^2) triples. De Rezende and Vinyals give
L = 2^Ω(c) via Theorems 11 and 28 and Lemma 20
(https://doi.org/10.4230/LIPIcs.CCC.2025.36).

For fixed NOT depth d ≥ 1, allow b = floor((log₂ c)^(1/d))-1
NOT gates per layer. Then N = (b+1)^d ≤ log₂ c and the geometric
construction uses at most c copies. At error 1/200 this yields
2^Ω(T^(2/9)/(log T)^(4/9)) counted gates on T triples,
with b = Θ((log T)^(1/d)) and logarithmic incidence girth.
At depth one, b = floor(sqrt(c)) in the geometric construction
instead gives b = log₂ T-O(log log T), error 1/200, and
2^Ω((log T)^2) counted gates with doubly logarithmic incidence
girth. The finite transfer is verified below. Source list existence
and the numerical lower bound enter externally.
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
