from pathlib import Path

stage = Path(__file__).resolve().parent
modules = ("PerfectCoverRead", "PolytopeBasics", "MatchingPolytopeProjection",
           "StableSetProjection", "CorrelationTrace", "CorrelationProjection", "CorrelationSlack",
           "DisjointRectangles", "PolyhedralFace", "CorrelationRectangleBound",
           "MatchingExtensionBound")
header = """import PerfectCoverJointHardness

/-!
# Linear formulations of balanced perfect 3DM polytopes

The matching polytope projects by coordinate reads to the satisfying-assignment
polytope of a satisfiable CNF. The incidence-girth cutoff, degree bound, and
balanced parts hold on the ordinary perfect matching board.

The correlation example includes a proof of the inequality bound by the
Kaibel–Weltge rectangle argument (arXiv:1307.3543). The stable set example
transfers an input inequality lower bound with explicit size parameters.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in (stage / f"{name}.lean").read_text().splitlines()
              if not line.startswith("import ")).strip()
    for name in modules
) + "\n"
ns = "PEqualNP.ResolutionCover"
claims = (
    "PerfectCover.tap_injective", "PerfectCover.trim_full_of_source_sat",
    "PerfectCover.perfect_reads_source", "PerfectCover.source_lifts_perfect_unique",
    "Polytope.inequality_bound_of_projection", "Polytope.cnf_polytope_projection",
    "Polytope.stableSet_matching_projection", "Polytope.stableSet_matching_extension_bound",
    "Polytope.correlation_polytope_projection", "Polytope.slack_vertex",
    "DisjointRectangles.covering_count", "DisjointRectangles.cross_slack_factorization_lower",
    "PolyhedralFace.exists_tight_constraint", "Polytope.correlation_inequality_bound",
    "Polytope.correlation_matching_extension_bound", "Polytope.correlation_matching_growing_girth",
)
(stage / 'Combined.lean').write_text(proof)
(stage / 'CombinedAudit.lean').write_text(proof + "\n" + "\n".join(
    f"#print axioms {ns}.{name}" for name in claims) + "\n")
