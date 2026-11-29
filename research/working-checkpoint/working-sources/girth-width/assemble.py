from pathlib import Path

stage = Path(__file__).resolve().parent
modules = [
    stage.parent / "sparse-girth/GirthBase.lean",
    *(stage / name for name in ("GirthLocalLift.lean", "GirthLocalCounts.lean", "HighGirthWidth.lean",
                                    "HighGirthFamily.lean", "Growth.lean")),
]
header = """import ExpanderResolutionTripleCover

/-!
Resolution lower bounds for exact cover at large incidence girth.

The large-girth switch and its covering model are adapted from L-meta-61145
(PR 66528), retaining the project Apache-2.0 license. The prior resolution
packages give the bounded-local substitution theorem and the cubic
expander family. Each new triple still depends on at most three source
variables. The covering clauses require only one old fiber at a time.

Compile ResolutionWidthTripleCover.lean and ExpanderResolutionTripleCover.lean
first, and add their olean directory to LEAN_PATH.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in module.read_text().splitlines() if not line.startswith("import ")).strip()
    for module in modules
) + "\n"
claims = (
    "lift_row_local", "lift_vertex_exact", "localEncoding", "cover_satisfiable_source",
    "expander_girth_width_floor", "high_girth_resolution_family",
    "fixed_girth_board_length", "growing_girth_board_length",
)
checks = "\n".join("#print axioms PEqualNP.ResolutionCover.HighGirth." + name for name in claims)
(stage / "Combined.lean").write_text(proof)
(stage / "CombinedAudit.lean").write_text(proof + "\n" + checks + "\n")
