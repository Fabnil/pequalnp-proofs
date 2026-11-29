from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "BudgetedAvoidance",
    "PositiveRestrictionWires",
    "RetainedMinimumScore",
    "RetainedMinimumTransfer",
    "BudgetedMinimumFamily",
    "BoundedColorLists",
    "ColorListParameters",
)
CLAIMS = {
    name: ("PEqualNP.SparsePartite.Collision", "theorem") for name in (
        "exists_budgeted_embedding_avoiding_tests",
        "retainedBoardWeight_levels",
        "retainedBoardWires_constant_on",
        "retained_cover_score",
        "retained_score_embed",
        "retained_score_repair",
        "retained_score_lower",
        "retained_minimum_color_separator",
        "budgeted_minimum_family",
        "bounded_color_list_collisions",
        "budgeted_color_list_parameters",
    )
}
HEADER = """import InputComplementMatchingLowerBound

/-!
# Minimum perfect-cover bounds with many complemented weight coordinates

The wide board has twice the compact width. A part with more than
`m` forbidden tests starting in it is charged for the part pairs
that start there. All other parts have room to omit every forbidden
left endpoint. Ignored part pairs contribute only the base weight.
A retained test that uses an outside vertex pays the full penalty,
which permits repairing any wide selection to a compact selection
at no extra cost. The minimum is preserved for the benchmark with
the ignored pairs removed.

Each ignored pair can remove at most one selected missing test.
With `2*c` parts, `c` colors and `2*d*p ≤ c*(m+1)`, at least
`c-c/2` of the color deficit survives. The designated complemented
weights become constants. One fixed board and alphabet `1, 1+q`
then suffice for every factor less than `1+ceil(c/2)`, where
`q` is the size of each shore.

## Application

Take `c` divisible by four and put the colors in four disjoint palettes.
Independently assign the `2*c` parts in each palette to eight copies
of each of its colors by a uniform bijection. This gives exactly four
colors in each part and eight occurrences per color. For fixed sets
`S` of parts and `T` of colors, the probability that every list on
`S` is contained in `T` is at most `(|T|/c)^(4*|S|)` by the
without-replacement bound in each palette and AM–GM. For `b=5/2`,
the union bound over `|S|=s` and `|T|=floor(b*s)` is at most
`(K*sqrt(s/c))^s`, where `K=2*exp(1+b)*b^(4-b)`.
Summing over `1 ≤ s ≤ c/(16*K^2)` gives failure probability at most
`1/3`. Thus lists with the claimed degrees can also have linear-range
vertex expansion `|N(S)| ≥ (5/2)*|S|`.

Theorems 11 and 28 and Lemma 20 of de Rezende–Vinyals
(https://doi.org/10.4230/LIPIcs.CCC.2025.36) give `L=2^Ω(c)`
on such lists at `m=Θ(c log c)`. The counting lemmas below give
`d ≤ 28`, `p=floor(c*(m+1)/56)` and
`T ≤ 278124*2^h*c*m^2`. With `h=floor(log₂(c)/2)`, the counted
gate lower bound is `2^Ω(T^(2/7)/(log T)^(4/7))`. It holds at
factor `c/2` on the two positive levels, with complements permitted
on any set of order `T^(4/7)/(log T)^(1/7)` input weights.
The probabilistic construction and the source lower bound are
used externally.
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
