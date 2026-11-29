from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "PathCatalog",
    "CloneForms",
    "CloneIndex",
    "ClonedDiagrams",
    "PowerPaths",
    "ClonedAssignment",
)
NAMESPACE = "PEqualNP.ResolutionCover.PathScale"
CLAIMS = {
    name: (NAMESPACE, "theorem") for name in (
        "Diagram.mem_pathProducts", "Diagram.pathProducts_positive", "CutForm.cap_clone_eq",
        "CutForm.clonedForm_bounded", "cloneGates_card", "cloneEquiv_earlier",
        "Diagram.cloneAndCap_bounded", "Diagram.cap_cloneAndCap_eq",
        "Diagram.eval_cloneAndCap_eq_of_lt", "Diagram.pathProducts_pow_of_mem",
        "Diagram.pathProducts_card_le", "Diagram.sum_pathProducts_card_le",
        "binary_assignment_deficit_le", "binary_assignment_path_clone_normalization",
        "binary_assignment_power_path_normalization",
    )
}

HEADER = """import PathProductAssignment
import MagnitudeBoundedAssignment
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Sigma

/-!
# Cloning minima by their distinct output-path products

Make one clone of each minimum for each distinct positive product along
a path to the output. In units p, a gate reading an earlier gate through
weight w now reads its clone in units pw with coefficient one. Gates
without positive output paths produce no clones.

For Boolean inputs, cap the scaled raw weights and shifts at T.
The cloned diagram preserves the capped output, and preserves the exact
output whenever it was below T. Binary assignments with approximation
error at most n/8 admit T = 2n. When the positive dependency weights
are powers of one positive base with absolute exponent at most b, there
are at most a(2ab+1) clones for a counted minima.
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
