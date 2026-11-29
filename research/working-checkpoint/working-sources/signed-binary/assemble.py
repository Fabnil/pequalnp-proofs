from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "CliqueBoardGap", "MatchingCopies", "MonotoneRealProjection", "BinaryScoreGap",
    "RealMatchingTransfer",
)
ROOT = "PEqualNP.ResolutionCover"
COVER = f"{ROOT}.PerfectCover"
MONOTONE = f"{ROOT}.MonotoneReal"
BINARY = f"{ROOT}.BinaryWeights"
CLAIMS = {
    "clique_weight_board": ("PEqualNP.MonotoneMatching", "theorem"),
    "copyRows": (COVER, "noncomputable def"),
    **{name: (COVER, "theorem") for name in (
        "card_matchingCopies", "card_matchingCopies_shore", "degree_matchingCopies",
        "noShort_matchingCopies", "satisfies_matchingCopies_iff",
    )},
    **{name: (MONOTONE, "theorem") for name in (
        "Circuit.eval_mono", "eval_project", "eval_withThreshold", "eval_ofScaledMaxPlus",
        "project_threshold_decides", "scaled_project_threshold_decides",
    )},
    "MonotoneRealDecides": (ROOT, "def"),
    "Approximates": (BINARY, "def"),
    **{name: (BINARY, "theorem") for name in (
        "copies_satisfiable", "copied_score_threshold", "cliqueDecision_true",
        "monotone_real_binary_matching_lower_bound",
    )},
}

HEADER = """import BinaryApproximateScaledMaxPlusMatching

/-!
# Binary weights and additive error for monotone real matching circuits

The earlier sparse clique CNF and the balanced cover construction give a
fixed board. With each edge-read triple assigned the corresponding input
edge bit and every other triple assigned one, the top weight is attained
exactly on graphs with a clique. Taking r disjoint copies amplifies the
integer gap to r and keeps the degree and girth bounds.

A circuit with absolute error below r/2 yields an exact clique decision after
the input projection and one threshold. The reduction works for fan-in-two
nondecreasing real gates with arbitrary real constants, including scaled
max-plus. The Lean transfer assumes a real monotone CLIQUE lower bound.
-/
"""


if __name__ == "__main__":
    proof = HEADER + "\n\n".join(
        "\n".join(line for line in (STAGE / f"{name}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for name in MODULES
    ) + "\n"
    checks = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(proof)
    (STAGE / "CombinedAudit.lean").write_text(proof + "\n" + checks + "\n")
