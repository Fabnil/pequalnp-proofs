from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "MaxPolicies",
    "SharedPolicyDistance",
    "PolicyPacking",
    "PermutationBall",
    "AssignmentPowerBound",
    "AssignmentPacking",
)
NAMESPACE = "PEqualNP.ResolutionCover.Assignment"
CLAIMS = {
    name: (NAMESPACE, "theorem")
    for name in (
        "policyEval_le",
        "exists_exact_policy",
        "policyEval_modular",
        "shared_policy_disagreement",
        "policy_count",
        "policy_packing",
        "policy_cover_count",
        "permutation_ball_card_le",
        "power_assignment_budget",
        "binary_assignment_packing",
        "binary_assignment_factorial_bound",
        "binary_assignment_power_max_lower",
    )
}
HEADER = """import RelativeDeficitAssignment
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset

/-!
# Counting maxima in approximate binary assignment circuits

A fixed choice of branches at all maximum gates gives an affine function
below the circuit output. Every input has a choice attaining its output.
If two permutation masks attain the same choice, its modular identity at
their intersection and union bounds their row disagreement by four times
the approximation error.

Counting the Hamming neighborhoods covered by each choice yields a
factorial bound on the number of maxima. For order `4 * 2^k` and additive
error at most one eighth of the order, the lower bound is `(k - 10) * 2^k`.
-/

"""


if __name__ == "__main__":
    sections = []
    for name in MODULES:
        lines = (STAGE / f"{name}.lean").read_text().splitlines()
        sections.append("\n".join(line for line in lines if not line.startswith("import ")).strip())
    source = HEADER + "\n\n".join(sections) + "\n"
    audit = "\n".join(f"#print axioms {namespace}.{name}" for name, (namespace, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(source)
    (STAGE / "CombinedAudit.lean").write_text(source + "\n" + audit + "\n")
