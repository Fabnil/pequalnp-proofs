from pathlib import Path

stage = Path(__file__).resolve().parent
modules = ("NewtonFlow", "FlowComplete", "FlowSound", "FlowFormulation", "PositiveSupport",
           "MatchingNewton", "NewtonLowerBounds")
header = """import PerfectCoverPolytopes

/-!
# Monotone arithmetic addition bounds for perfect 3DM

An affine formulation of a monotone circuit's Newton polytope uses two
inequalities per addition gate. Its equations conserve the number of uses
of each gate, counting repeated reads as distinct operand occurrences.

For an enumerator of perfect 3DM matchings the Newton polytope is the matching
polytope. The earlier correlation-polytope construction gives unconditional
bounds on the number of additions. The stable-set application transfers an
input inequality lower bound. Hertrich–Loho (arXiv:2411.03006) give a
related bound for monotone networks via the support function.
-/
"""
proof = header + "\n\n".join(
    "\n".join(line for line in (stage / f"{name}.lean").read_text().splitlines()
              if not line.startswith("import ")).strip()
    for name in modules
) + "\n"
ns = "PEqualNP.ResolutionCover.NewtonFlow"
claims = (
    "flow_complete_at", "flow_sound_at", "formulation_of_flowImage", "Circuit.support_evaluate",
    "matchingPolynomial_newton", "flowImage_eq_newton", "newton_formulation",
    "real_arithmetic_newton_formulation", "matchingPolynomial_formulation",
    "matching_polynomial_addition_bound", "matching_polynomial_addition_growing_girth",
    "stableSet_matching_polynomial_addition_bound",
)
(stage / 'Combined.lean').write_text(proof)
(stage / 'CombinedAudit.lean').write_text(proof + "\n" + "\n".join(
    f"#print axioms {ns}.{name}" for name in claims) + "\n")
