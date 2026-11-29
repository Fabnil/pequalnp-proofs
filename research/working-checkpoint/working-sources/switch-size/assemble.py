from pathlib import Path

stage = Path(__file__).resolve().parent
distance = stage.parent / "girth-distance"
modules = [
    stage.parent / "sparse-girth/GirthBase.lean",
    *(distance / name for name in (
        "MooreBound.lean", "BipartiteMoore.lean", "DifferenceGraph.lean",
        "CycleProjection.lean", "CoverDistance.lean",
    )),
    *(stage / name for name in (
        "PortCollapse.lean", "ClosedModes.lean", "ClosedGirth.lean", "SwitchLower.lean",
    )),
]
claims = (
    "closeTriple_injOn", "noShort_closed", "closed_mode_valid", "switch_size_lower",
    "switch_size_range", "switch_size_at_four", "switch_board_size_lower", "log_girth_board_size",
)

header = """import Mathlib
import PEqualNP.Defs

/-!
Lower bounds for the switch and board sizes in L-meta-61145.

The switch and board model is adapted from upstream PR 66528, retaining the
project Apache-2.0 license. The bipartite Moore bound for exact-cover differences
is from research/GirthSeparatedCovers.lean in fork commit 63ab264424c5206a1b03796f9388917f1fdfe13d.
The new proof closes the two public ports and preserves the short-cycle cutoff,
so the two switch modes become distinct covers of one demand.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in module.read_text().splitlines() if not line.startswith("import ")).strip()
    for module in modules
) + "\n"
checks = "\n".join("#print axioms PEqualNP.SwitchSize." + name for name in claims)
(stage / "Combined.lean").write_text(proof)
(stage / "CombinedAudit.lean").write_text(proof + "\n" + checks + "\n")
