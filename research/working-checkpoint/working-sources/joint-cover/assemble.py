from pathlib import Path

stage = Path(__file__).resolve().parent
modules = ("SelectorCNF", "SelectorEncoding", "ReindexCNF", "JointCover", "JointHardSource", "JointFamily")
header = """import PerfectCoverSoS
import PerfectCoverParityResolution

/-!
# Simultaneous proof-complexity lower bounds for perfect 3DM

One selector variable joins a PC-hard CNF to a real SoS-hard CNF. A two-clause
gadget per input clause preserves width three. Each constituent embeds back
by a local Boolean encoding with one variable per coordinate.

The high-girth perfect matching construction gives a single balanced family
on which PC over F₂, SoS over ℝ, and Res(⊕) have lower bounds. The SoS statement
also applies to the natural selected-row count equations.

Build the earlier cover files in dependency order with the canonical Graph
import from this branch.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in (stage / f"{name}.lean").read_text().splitlines()
              if not line.startswith('import ')).strip()
    for name in modules
) + "\n"
ns = "PEqualNP.ResolutionCover"
claims = (
    "SelectorCNF.joint_sat_iff", "SelectorCNF.joint_small", "SelectorCNF.joint_card",
    "SelectorCNF.selector_pc_left", "SelectorCNF.selector_sos_right",
    "ReindexCNF.pc_back", "ReindexCNF.sos_back",
    "SelectorCNF.joint_hard_3cnf_family",
    "PerfectCover.cover_of_pc_and_sos_hard_cnf",
    "PerfectCover.balanced_perfect_cover_joint_hardness",
    "PerfectCover.balanced_perfect_cover_joint_growing_girth",
)
(stage / 'Combined.lean').write_text(proof)
(stage / 'CombinedAudit.lean').write_text(proof + "\n" + "\n".join(
    f"#print axioms {ns}.{name}" for name in claims) + "\n")
