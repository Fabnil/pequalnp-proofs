from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "InjectiveSpecialization",
    "PermanentAssignmentRows",
    "AssignmentCovers",
    "BoardCoverAssignments",
    "SparseAssignmentTransfer",
)
ASSIGNMENT = "PEqualNP.ResolutionCover.Assignment"
SPARSE = "PEqualNP.ResolutionCover.SparseAssignment"
CLAIMS = {
    name: (ASSIGNMENT, "theorem") for name in (
        "specializeAffine_eval",
        "specializeAffine_nonlinearGates",
        "specializeAffine_rawSupport",
        "specializeAffine_disjoint",
    )
}
CLAIMS.update({
    name: (SPARSE, "theorem") for name in (
        "assignment_mark_iff",
        "perfectCNF_iff_full_cover",
        "assignment_board_geometry",
        "projected_cover_score",
        "assignment_approximates_of_board",
        "assignment_board_maxima_lower",
        "degree_three_assignment_maxima_family",
        "logarithmic_girth_assignment_maxima_family",
    )
})
HEADER = """import DisjointAffineCompression

/-!
# A sparse 3DM family for the disjoint-support maximum-gate lower bound

Use the accepted large-girth switch of L-meta-61145 on rows indexed by
pairs `(i,j)`, with labels `(i,j,i)`. The row-permutation argument is
adapted from `WeightedHighGirthTriples.lean`. Here the objective is an
additive binary weight rather than a polynomial. Each assignment entry
is read at its designated triple. All unmarked weights are zero. The
selected marked triples of a perfect cover give exactly its permutation
and the score is preserved cover by cover.

Injective input specialization preserves the maximum count and
disjointness of positive affine supports. It therefore transfers the
lower bound for assignment to the fixed degree-three boards. For
`n = 512*t`, fixed incidence girth parameter `h` gives at most
`(48*2^h+1)*n^2` triples. Parameter `log2 n` gives at most `49*n^3`
triples. The allowed additive error in both families is `15*n/8192`.
-/

"""


if __name__ == "__main__":
    source = HEADER + "\n\n".join(
        "\n".join(line for line in (STAGE / f"{name}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for name in MODULES
    ) + "\n"
    checks = "\n".join(f"#print axioms {namespace}.{name}"
                       for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(source)
    (STAGE / "CombinedAudit.lean").write_text(source + "\n" + checks + "\n")
