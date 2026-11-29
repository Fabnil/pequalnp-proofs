from pathlib import Path

stage = Path(__file__).resolve().parent
modules = (
    "SoSLocalIdeal", "SoSCNF", "SoSCoverTransfer", "SoSTseitin", "SoSMatching",
    "SoSTrim", "SoSPerfectCoverFamily",
)
header = """import PerfectCoverPC
import PEqualNP.Library.L115
import PEqualNP.Search.Helpers.Hierarchy.TseitinWidth

/-!
# Sum-of-squares degree lower bounds for balanced perfect 3DM

The local Boolean encoding transfers real sum-of-squares refutations from
the target CNF to the source CNF. The signed Boolean convention is true = -1.
This yields lower bounds for both the CNF and the natural equations requiring
exactly one selected row at every vertex.

Build the resolution and polynomial-calculus cover modules in this branch in
dependency order, then check this file under the project's Lean toolchain.
The resolution-width module imports the project's common EdgeGraph.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in (stage / f"{module}.lean").read_text().splitlines()
              if not line.startswith("import ")).strip()
    for module in modules
) + "\n"
ns = "PEqualNP.ResolutionCover"
claims = (
    "SoS.vanish_mem", "SoS.replay", "SoS.finite_entailment", "LocalEncoding.replay_sos_refutation",
    "SoS.cubic_tseitin_signCNF_family", "PerfectCover.matchingSystem_common_zero_iff",
    "PerfectCover.lift_matching_sos_refutation", "PerfectCover.trim_required_iff_of_sos",
    "PerfectCover.lift_trim_sos_refutation", "PerfectCover.balanced_perfect_cover_sos_family",
    "PerfectCover.balanced_perfect_cover_growing_girth_sos",
)
(stage / "Combined.lean").write_text(proof)
(stage / "CombinedAudit.lean").write_text(proof + "\n" + "\n".join(
    f"#print axioms {ns}.{name}" for name in claims) + "\n")
