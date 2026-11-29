from pathlib import Path


workspace = Path(__file__).resolve().parents[2]
scratch = workspace / ".pnp-local/tmp"
original = (workspace / "research/ClauseSearchAffineMass.lean").read_text()
envelope = (scratch / "AffineEnvelope.lean").read_text()


def section(start, end):
    begin = original.index(start)
    return original[begin:original.index(end, begin)]


defs = (
    section("def unit ", "def wt ")
    + section("lemma z2 ", "omit [DecidableEq V] in")
    + section("lemma eq_sum_unit ", "omit [Fintype V] in")
    + section("lemma translate ", "lemma part3 ")
)
imports = ["import PEqualNP.Defs"]
imports.extend(line for line in envelope.splitlines() if line.startswith("import "))
envelope_code = envelope[envelope.index("open scoped BigOperators"):]
header = "\n".join(dict.fromkeys(imports))
code = (
    header + "\n\n"
    + "-- The binary translation identities are adapted from the local development of L-pcx-406.\n"
    + "namespace ClauseSearchAffineMass\n\nopen Finset\n\n"
    + "variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}\n\n"
    + defs + "end ClauseSearchAffineMass\n\n"
    + envelope_code + "\n\n"
    + (scratch / "WeightedSyndrome.inc").read_text().strip() + "\n\n"
    + (scratch / "WeightedBadMass.inc").read_text().strip() + "\n"
)
destination = scratch / "WeightedAffineFailure.lean"
destination.write_text(code)
audit = scratch / "WeightedAffineFailureAudit.lean"
audit.write_text(code + "\n#print axioms ClauseSearchAffineMass.sharpWeightedFailure\n")
