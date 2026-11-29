"""Check the new graph argument with the independently accepted bound as a premise."""

import argparse
import json
from pathlib import Path

from ref_checker import replace_once


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("unit")
    args.add_argument("witnesses", type=Path)
    args.add_argument("one_file_proof", type=Path)
    args.add_argument("output", type=Path)
    options = args.parse_args()
    found = next(x for x in json.loads(options.witnesses.read_text()) if x["id"] == options.unit)
    index = found["constrained"][0]
    donor = found["lowers"][str(index)]
    module = "PEqualNP.Outside." + options.unit.replace("-", "_")
    source = options.one_file_proof.read_text()
    stem = donor["file"]
    start = source.index(f"\nnamespace {stem}\n")
    end = source.index(f"\nend {stem}\n", start)
    source = source[:start] + source[end + len(f"\nend {stem}\n"):]
    binder = f"(minorLower : ∀ t : ℕ, HasCircuitSize 7 minorFunction t → {donor['bound']} ≤ t)"
    source = replace_once(source, "theorem lowerBound {s : ℕ}", f"theorem lowerBound {binder} {{s : ℕ}}")
    lemma = f"{stem}.Base.{donor['theorem']}"
    source = replace_once(source, f"have contradiction := {lemma}", "have contradiction := minorLower")
    source = replace_once(source, f"theorem {module} :", f"theorem {module}_transfer {binder} :")
    source = replace_once(source, "have size := lowerBound hit", "have size := lowerBound minorLower hit")
    options.output.write_text(source + f"\n#print axioms {module}_transfer\n")


if __name__ == "__main__":
    main()
