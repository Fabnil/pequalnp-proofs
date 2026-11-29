from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = ("PolicyCut", "SwapMatching", "CutWeights")
NAMESPACE = "PEqualNP.ResolutionCover.Assignment"
CLAIMS = {
    name: (NAMESPACE, "theorem") for name in (
        "policyPiece_eval",
        "context_recovers_policy",
        "context_swap_le",
        "score_swapMask",
        "swap_near_perfect_union",
        "piece_trim_loss",
        "attaining_piece_row_deficit",
        "ordered_scale_swap_score",
        "common_cut_boundary",
    )
}
HEADER = "import RobustAssignmentPolicies\n\n/-!\n" + (STAGE / "Overview.md").read_text() + "-/\n\n"


if __name__ == "__main__":
    sections = []
    for name in MODULES:
        lines = (STAGE / f"{name}.lean").read_text().splitlines()
        sections.append("\n".join(line for line in lines if not line.startswith("import ")).strip())
    source = HEADER + "\n\n".join(sections) + "\n"
    audit = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(source)
    (STAGE / "CombinedAudit.lean").write_text(source + "\n" + audit + "\n")
