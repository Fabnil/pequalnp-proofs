from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "StarThinGeometry",
    "ThinExtensions",
    "SmallStarRestriction",
    "FiveStarCases",
    "FiveStarFunctions",
)
NAMESPACE = "PnpResearch.PG3Maximal"
CLAIMS = {
    name: (NAMESPACE, "theorem") for name in (
        "thin_in_four_stars", "fiveStar_exception", "fiveStar_no_desk_degenerate_dominates",
        "avoidingLines_card_eq_natCard", "thin_negative_extension", "four_star_restriction",
        "opposing_pair_certificates_force_edge", "crossing_of_extra_pairs",
        "and_cross_pair_tests_exact", "two_taps_exact_on_four_stars", "covered_by_cardThin_iff",
        "mem_uncoveredFiveStarCases_iff", "uncoveredFiveStarCases_card",
        "uncoveredFiveStarCases_sizes", "five_star_exact_off_optional", "five_star_optional_values",
        "uncoveredFiveStarPatterns_card",
    )
}

HEADER = """import PG3MaximalTests

/-!
# Local restrictions of the order-three plane's degenerate incidence tests

The negative promise tests precisely the maximal independent inputs with
at most two points, at most two lines, or three collinear points. Every
independent input supported on at most four point stars has such an
extension. Thus a monotone function satisfying the tests is exact there.
For the specified support on five stars, only eight independent inputs
escape the promise. Each can be selected independently by adding its
six-variable term to the incidence function.

A separate argument applies to two taps with cross-pair certificates.
If both taps accept an input, the union of their two certificates is
covered by a degenerate negative test unless it contains an incidence.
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
