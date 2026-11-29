from pathlib import Path

stage = Path(__file__).resolve().parent
names = ('PCIndicators', 'PCLocalAxioms', 'PCCoverTransfer', 'HardSource', 'PCTrim',
         'PCPerfectCoverFamily')
header = """import BalancedPerfectCoverResolution
import PEqualNP.ProofComplexity.L043
import PEqualNP.ProofComplexity.L046
import PEqualNP.ProofComplexity.Helpers.ThreeCnf

/-!
# Polynomial calculus for balanced perfect three-dimensional matching

A local Boolean encoding replays a target refutation of degree D in degree at
most max (d * D) (max (2 * d) (a + d * w)), for coordinate support d, local
guard size a, and target clause width w.

Apply this to bounded-degree graph pigeonhole CNFs after the accepted
width-three reduction, then to the high-girth tripartite board. Deleting
forbidden rows preserves the polynomial-calculus lower bound and leaves
ordinary perfect matching with three equally large nonempty parts.

Check the prior resolution-cover modules in dependency order before checking
this file under the project's Lean toolchain.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in (stage / f"{name}.lean").read_text().splitlines()
              if not line.startswith('import ')).strip()
    for name in names
) + "\n"
ns = 'PEqualNP.ResolutionCover'
claims = ('PCLocal.derive', 'LocalEncoding.replay_pc_refutation', 'PC.hard_3cnf_family',
          'PerfectCover.lift_trim_pc_refutation', 'PerfectCover.trim_required_iff_of_pc',
          'PerfectCover.balanced_perfect_cover_pc_family')
(stage / 'Combined.lean').write_text(proof)
(stage / 'CombinedAudit.lean').write_text(proof + "\n" + "\n".join(
    f"#print axioms {ns}.{name}" for name in claims) + "\n")
