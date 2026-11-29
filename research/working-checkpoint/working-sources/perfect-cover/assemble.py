from pathlib import Path

stage = Path(__file__).resolve().parent
names = ("TrimAxioms.lean", "Transfer.lean", "Balance.lean", "TrimSemantics.lean",
         "BalancedFamily.lean", "Growth.lean")
header = """import HighGirthResolutionTripleCover

/-!
Resolution lower bounds for balanced perfect three-dimensional matching.

Every vertex in the three projections of the resulting board is demanded.
The proof eliminates rows forced to be absent and lifts the resulting
resolution derivation with maximum width equal to the old width or three,
whichever is larger. The three projected vertex sets have equal cardinality.

Check the three earlier resolution-cover files in dependency order and put
their olean directory on LEAN_PATH before checking this file.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in (stage / name).read_text().splitlines() if not line.startswith("import ")).strip()
    for name in names
) + "\n"
claims = (
    "trim_required_iff", "trim_axiom_derivable", "lift_trim_refutation", "card_requiredLabels",
    "trim_satisfiable_source", "perfectCNF_satisfiable_iff",
    "balanced_perfect_cover_family", "balanced_growing_girth_length",
)
checks = "\n".join("#print axioms PEqualNP.ResolutionCover.PerfectCover." + name for name in claims)
(stage / "Combined.lean").write_text(proof)
(stage / "CombinedAudit.lean").write_text(proof + "\n" + checks + "\n")
