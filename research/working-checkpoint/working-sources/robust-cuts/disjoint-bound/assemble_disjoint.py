from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "BalancedCut",
    "StaticSupport",
    "FixedImageCount",
    "SmallSetTail",
    "NearInvariantCount",
    "BalancedAssignmentCount",
    "DisjointAssignmentSize",
)
NAMESPACE = "PEqualNP.ResolutionCover.Assignment"
CLAIMS = {
    name: (NAMESPACE, "theorem") for name in (
        "context_weight_recovers",
        "positive_context_weight_disjoint",
        "balanced_policy_cut",
        "policyDisjointBinary_of_raw_supports",
        "fixed_image_permutation_count",
        "relative_small_exit_permutation_count",
        "smallSets_card_512",
        "half_subset_choose_bound",
        "near_invariant_permutation_count",
        "balanced_assignment_gate_bound",
        "disjoint_binary_assignment_gate_bound",
        "disjoint_binary_assignment_small_error",
        "disjoint_binary_assignment_larger_error",
    )
}
INTRO = """
/-!
## Formal counting and a gate bound

The lemmas below formalize balanced cut selection and the permutation
count. The binary affine model requires disjoint supports only within
each fixed choice of maximum branches. For dimension `n = 512*t` and
an integer exchange radius `r ≤ 4*t`, the gate lower bound is
`2^(104*t-22*r) ≤ (n+1)*s` when `4*ε+t/4 < r+1`.
Here `s` is the total number of gates. At error at most `n/4096`
the exponent is `82*t`. At error at most `15*n/8192`
the exponent is `16*t`.
-/
"""


if __name__ == "__main__":
    source = (STAGE / "RobustAssignmentCuts.lean").read_text().rstrip() + "\n" + INTRO + "\n"
    source += "\n\n".join(
        "\n".join(line for line in (STAGE / f"{name}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for name in MODULES
    ) + "\n"
    checks = "\n".join(f"#print axioms {namespace}.{name}"
                       for name, (namespace, _) in CLAIMS.items())
    (STAGE / "DisjointCombined.lean").write_text(source)
    (STAGE / "DisjointCombinedAudit.lean").write_text(source + "\n" + checks + "\n")
