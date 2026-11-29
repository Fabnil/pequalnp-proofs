from pathlib import Path


STAGE = Path(__file__).resolve().parent
MODULES = (
    "RealCircuit", "RealRewire", "PeakTerms", "MonotoneSchedule",
    "BooleanTop", "MatchingTop", "SignedMatchingBound",
)
NS = "PEqualNP.SignedTropical"
CLAIMS = {
    "Circuit.maxCount_rewire": (NS, "@[simp] theorem"),
    "peakTerm_spec": (f"{NS}.Circuit", "theorem"),
    "peakTerm_card_le": (f"{NS}.Circuit", "theorem"),
    "MonotoneScheduled.realize": (NS, "theorem"),
    **{name: (NS, "theorem") for name in (
        "eval_mono", "top_iff", "eval_rewire_binary", "monotone_top_test",
        "cover_card", "cliqueCover_exists", "clique_top_iff_of_exact",
        "projected_matching_clique_transfer", "exact_matching_clique_transfer",
        "signed_matching_clique_lower_bound",
    )},
}

HEADER = """import MonotoneCliqueMatching

/-!
# Exact binary max-plus optimization with real constants

Reaching the all-one value of a real max-plus circuit on a binary mask can be
tested by a monotone Boolean circuit. At a maximum, only branches attaining
the all-one value can certify equality. Addition requires both children to
attain their all-one values, and positive scaling preserves equality.

Flattening the conjunctions between maxima gives a budget depending only on
the input count and the number of maximum gates. The model permits real
constant leaves of either sign and positive real scaling gates.

On the sparse 3DM boards from the earlier CLIQUE projection, we specialize the
real circuit to the graph inputs before translating. The transfer requires the
threshold promise on the projected masks. Exact binary-cost optimization
satisfies that promise. The final theorem takes a CLIQUE size lower bound as a
hypothesis, for instance the published bound of Cavalar, Kumar and Rossman.
-/
"""


if __name__ == "__main__":
    source = HEADER + "\n\n".join(
        "\n".join(line for line in (STAGE / f"{name}.lean").read_text().splitlines()
                  if not line.startswith("import ")).strip()
        for name in MODULES
    ) + "\n"
    axioms = "\n".join(f"#print axioms {ns}.{name}" for name, (ns, _) in CLAIMS.items())
    (STAGE / "Combined.lean").write_text(source)
    (STAGE / "CombinedAudit.lean").write_text(source + "\n" + axioms + "\n")
