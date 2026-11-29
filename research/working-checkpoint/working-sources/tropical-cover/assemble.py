from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "TropicalValue", "ExposedFace", "UniformMatching", "BinaryFaceSupports",
    "StarMatching", "TropicalLowerBounds", "StarLowerBounds",
)
ROOT_NS = "PEqualNP.ResolutionCover"
FLOW_NS = f"{ROOT_NS}.NewtonFlow"
CLAIMS = {
    "convexHull_levelSet": (ROOT_NS, "theorem"),
    "card_selected_eq_of_perfect": (ROOT_NS, "theorem"),
    "matching_of_star_bounds": (ROOT_NS, "theorem"),
    "LinearFormulation.cut": (f"{ROOT_NS}.Polytope", "noncomputable def"),
    **{name: (FLOW_NS, "theorem") for name in (
        "tropicalValue_eq_iff_maxFor", "tropicalValue_eq_bot_iff_empty",
        "topDegree_of_binary_optima", "topDegree_formulation", "binary_matching_formulation",
        "binary_matching_tropical_max_bound", "binary_matching_tropical_max_bound_growing_girth",
        "topDegree_of_star_certificate", "star_matching_formulation", "star_matching_tropical_max_bound",
    )},
}

HEADER = """import PerfectCoverMonotoneArithmetic

/-!
# Max-plus optimization on sparse perfect 3DM boards

Binary-cost optima determine the top-degree support of a circuit for any uniform
family of zero-one solutions. The matching polytope is the corresponding face of
the Newton polytope, so its extended formulation uses two inequalities per maximum.

On balanced perfect 3DM boards, an upper bound of one on each vertex-star mask
forces every generated exponent to be a partial matching. Attaining the side
size on each perfect matching mask forces every perfect matching into the support.
These two one-sided tests already suffice for the exponential lower bound.

The circuit uses nonnegative integer slopes and zero offsets. General finite
max-plus circuits with input variables and zero or bottom constants fit this
model by using unit coordinate, zero exponent, and empty-support leaves.
For the corresponding binary-domain support theorem see Jukna's Comment B3,
https://web.vu.lt/mif/s.jukna/tropical/commentB3.html.
-/
"""


if __name__ == "__main__":
    proof = HEADER + "\n\n".join(
        "\n".join(line for line in (STAGE / f"{module}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for module in MODULES
    ) + "\n"
    checks = "\n".join(f"#print axioms {ns}.{name}" for name, (ns, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(proof)
    (STAGE / "CombinedAudit.lean").write_text(proof + "\n" + checks + "\n")
