from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "InternalNotCircuit",
    "PinOrderBox",
    "PartiteCopyBox",
    "InternalNotRelativeParameters",
    "InternalNotRelativeTransfer",
    "InternalNotRelativeFamily",
)
CLAIMS = {
    **{name: ("PEqualNP.ResolutionCover.InternalNot", "theorem") for name in (
        "eval_pin", "eval_not_antitone_of_earlier_eq",
        "not_eval_fixed_in_interval", "exists_pinned_box",
    )},
    **{name: ("PEqualNP.SparsePartite.Collision", "theorem") for name in (
        "copyActiveWeight_between", "copy_relative_color_caps",
        "uniform_copy_band_margin", "geometric_copy_band_margin",
        "relative_not_band_separator", "relative_not_family",
        "uniform_relative_not_family", "geometric_relative_not_family",
    )},
}
HEADER = """import BudgetedComplementMatchingLowerBound
import PEqualNP.Outside.L_lib_1196

/-!
# Relative lower bounds with internal Boolean NOT gates

A circuit may use its NOT gates at internal wires, where their values
on legal binary weights are Boolean. All other operations are either
nonnegative affine combinations with signed biases or binary nondecreasing
real gates. The latter gates are counted.

On a nondecreasing chain of input vectors, equal endpoint NOT signatures
fix every NOT output throughout the interval. The accepted L-lib-1196
signature count then gives one such interval when there are at least
2^b consecutive intervals for b NOT gates. Replacing its NOT nodes
by constants preserves the counted gate budget and the output there.

Take disjoint copies of a sparse partite perfect-3DM board. Keep unmarked
weights zero. The marked weights of the copies before the chosen interval
are one, those inside it are the binary test inputs, and those after it
are zero. For an interval of a copies ending after copy j, a positive
instance has maximum score j*I and a colored negative has score at most
j*I-a*c, where I is the number of intersecting list pairs and there
are 2*c parts and c colors. A threshold after affine compression gives
a real monotone separator with at most 2*(g+1)*(u+g+1)+1 vertices,
where g counts the binary nondecreasing gates and u = I*m^2.

Equal single-copy intervals yield relative error 1/(100*2^b) on 2^b
copies. Intervals of sizes 1,2,4,... instead use 2^(2^b)-1 copies with
relative error 1/200: each active interval has at least half the
copies present at its upper endpoint.

## Application

Use the four-palette expanding lists of
BudgetedComplementMatchingLowerBound, with c divisible by four,
I ≤ 28*c, and m = Θ(c log c). De Rezende–Vinyals, Theorems 11 and
28 and Lemma 20, give a real separator lower bound L = 2^Ω(c)
(https://doi.org/10.4230/LIPIcs.CCC.2025.36). Set
h = floor(log₂(c)/2), so the base board has at most
O(c^(7/2)*(log c)^2) triples and log-scale incidence girth.

For b = floor(log₂(log₂(c))), the geometric construction uses at
most c copies. It yields a lower bound 2^Ω(T^(2/9)/(log T)^(4/9))
with b = log₂(log₂(T)) - O(1) internal NOT gates and constant
relative error. For b = floor(log₂(c)/2), the uniform construction uses
O(sqrt(c)) copies and gives 2^Ω(T^(1/4)/(log T)^(1/2)) counted
gates at the allowed relative error 1/(100*2^b). Here T counts
triples. Lean verifies the finite transfer and the two error bounds.
The list existence and numerical source lower bound enter externally.
-/
"""


def assemble():
    bodies = []
    for name in MODULES:
        lines = (STAGE / f"{name}.lean").read_text().splitlines()
        bodies.append("\n".join(line for line in lines if not line.startswith("import ")).strip())
    proof = HEADER + "\n" + "\n\n".join(bodies) + "\n"
    audit = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(proof)
    (STAGE / "CombinedAudit.lean").write_text(proof + "\n" + audit + "\n")


if __name__ == "__main__":
    assemble()
