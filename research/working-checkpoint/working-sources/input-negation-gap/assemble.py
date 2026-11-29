from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "PickTestBoard", "TestAvoidance", "DomainWiring", "RestrictedScore", "ConstantNegatedInputs",
    "RestrictedMinimumLowerBound",
)
PARTITE = "PEqualNP.SparsePartite"
COLLISION = PARTITE + ".Collision"
CLAIMS = {
    **{name: (PARTITE, "theorem") for name in ("pick_test_board", "pick_test_reads", "pick_test_lifts")},
    **{name: (COLLISION, "theorem") for name in (
        "pairs_embedTests", "exists_embedding_avoiding_tests", "domainBoardWeight_binary",
        "domainWires_constant_on", "domain_score_zero", "domain_score_ge_one",
        "restricted_minimum_color_separator", "minimum_family_with_input_complements",
    )},
    "fixedComplementWires_eval": ("PEqualNP.ResolutionCover.BinaryWeights", "theorem"),
}
HEADER = """import MinimumColorGapMatching

/-!
# Minimum perfect-cover bounds with complemented input coordinates

The wide board has `m+p` vertices available in each part and marks the
existing pick bits and test bits. For a given set of at most `p`
complemented input coordinates, discard the left endpoint of each
exceptional test. Each part still admits an injection of its `m` original
vertices. Consequently none of the active test weights is complemented.

The projection penalizes choosing a vertex outside the embedded
domain. A satisfying small transversal lifts to a zero-weight perfect
cover. Colored negative inputs force positive weight in every cover.
The complemented input copies are constants on this projection, so
the same affine compression, reflection and threshold apply. The
lower bound on the source separator is an explicit hypothesis.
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
