from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "LevelAlphabet", "ThresholdLevelProgram", "AffineLevelCompilation", "DirectedAssignmentGap",
    "BoundedAssignmentCompilation",
)
LEVEL = "PEqualNP.ResolutionCover.LevelCircuits"
CLAIMS = {
    **{name: (LEVEL, "theorem") for name in (
        "delta_nonneg", "reconstruct_level", "table_level_correct", "card_bits",
        "card_thresholdSlots", "card_clauseSlots", "affineThreshold_accept_iff",
        "compile_level", "compile_eval", "compile_bipartite_perfect", "compile_bipartite_assignment_gap",
    )},
    **{name: (f"{LEVEL}.Program", "theorem") for name in ("level_true_iff", "eval_true_iff")},
    "matrix_assignment_threshold": ("PEqualNP.ResolutionCover.Assignment", "theorem"),
    "matrix_assignment_gap": ("PEqualNP.ResolutionCover.Assignment", "theorem"),
}

HEADER = """import MonotoneAffineGateBounds

/-!
# Monotone threshold programs for finite gate alphabets

On Boolean inputs only the operands and results of the counted binary gates
need a common alphabet of m+1 real levels. Encode each result by m unary
threshold bits. Reconstructing its value from successive nonnegative gaps
turns an affine cutoff into a weighted Boolean threshold. For each counted
gate, the two families of m+1 such tests are enough to compute all its output
threshold bits by positive tables. Tests at a gate only read earlier bits.
The final affine output can be compared with any real cutoff.

The replicated binary assignment reduction gives an exact bipartite perfect
matching decision or a separator for the promise with a larger score gap.
There are 2a(m+1)+1 threshold slots of arity at most d+am and am(m+1)^2 table
clause slots for d input coordinates and a counted gates.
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
