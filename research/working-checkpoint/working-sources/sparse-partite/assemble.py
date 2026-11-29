from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "PartiteOneHot", "SparsePartiteFormula", "PartiteCliqueRestriction", "MarkedWeightBoard",
    "MarkedBoardHardness", "SparsePartiteLowerBound",
)
PARTITE = "PEqualNP.SparsePartite"
WEIGHTS = "PEqualNP.ResolutionCover.BinaryWeights"
CLAIMS = {
    **{name: (f"{PARTITE}.OneHot", "theorem") for name in (
        "holds_iff", "literal_count", "clause_length_bounds",
    )},
    **{name: (PARTITE, "theorem") for name in (
        "holds_iff_fill", "source_holds_iff", "source_with_marks_iff",
        "occurrence_count", "clause_width_bounds", "variable_count", "slot_count",
        "feasible_iff_partite_clique", "sparse_partite_weight_board", "sparse_partite_binary_lower_bound",
    )},
    "decision_true": (PARTITE, "@[simp] theorem"),
    "markedVariable": (PARTITE, "noncomputable def"),
    **{name: (WEIGHTS, "theorem") for name in ("marked_weight_board", "marked_board_hardness")},
}

HEADER = """import SignedBinaryMaxGates

/-!
# Sparse partite clique restrictions on binary perfect 3DM boards

Choose one of m vertices in each of k parts with sequential prefix clauses.
For every variable edge add a bit that records whether both endpoints were
chosen. All other cross-part edges are fixed to present. The 3-CNF has
2km+k+u variables and k(9m+2)+7u literal occurrences for u variable edges.
The marked triples read exactly the required variable edges.

This gives a balanced degree-three perfect 3DM board with the chosen girth
cutoff and at most 294 * 2^h * (11km+3k+8u) rows. Disjoint copies transfer a
lower bound for the restricted clique function to approximation on binary
weights, including the maximum-gate count for arbitrary signed constants.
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
