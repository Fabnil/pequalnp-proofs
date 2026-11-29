from pathlib import Path
import sys

from promised_base import assemble_exact, directory


def assemble(number):
    donor = "PEqualNP.Outside.L_meta_1625"
    target = f"PEqualNP.Outside.L_meta_{number}.SurvivorBound3040"
    accepted = Path("pequalnp-proofs/lean/PEqualNP/Outside/L_meta_1625.lean").read_text()
    _, start, tail = accepted.partition(f"namespace {donor}\n")
    body, end, result = tail.rpartition(f"\nend {donor}\n")
    assert start and end
    result = result.replace(f"theorem {donor} :", "theorem survivorBound :", 1)
    donor_code = (body + result).replace(donor, target)
    cut_helpers = "\n".join(
        (directory / name).read_text()
        for name in ("L3040Minimal.inc", "L3040CrossZero.inc", "L3040CutSound.inc")
    )
    helpers = (
        "\n-- The survivor estimate is from the accepted proof of L-meta-1625.\n"
        "namespace SurvivorBound3040\n"
        f"{donor_code}\nend SurvivorBound3040\n"
        f"\nnamespace L3040Aux\n\n{cut_helpers}\nend L3040Aux\n"
    )
    assemble_exact(number, helpers, (directory / f"L{number}Root.inc").read_text(), "solveCutClaim")
    source = directory / f"L_meta_{number}.lean"
    (directory / f"L_meta_{number}.before-readfix.lean").write_bytes(source.read_bytes())


if __name__ == "__main__":
    assemble(sys.argv[1])
