from pathlib import Path

stage = Path(__file__).resolve().parent
workspace = stage.parents[2]
upstream = workspace / "pequalnp-proofs/lean/PEqualNP"
helpers = upstream / "ProofComplexity/Helpers"


def body(path):
    return "\n".join(line for line in path.read_text().splitlines() if not line.startswith("import ")).strip()


# The next lemma begins a separate argument which the adapter does not use.
expander = body(upstream / "Outside/L_pcx_409.lean")
expander = expander.split("\nlemma cycle_tf_eq_ft ", 1)[0].rstrip() + "\n\nend PEqualNP.Outside.L_pcx_409_aux"
assert "lemma exists_expander_perms " in expander
assert expander.count("end PEqualNP.Outside.L_pcx_409_aux") == 1
modules = [
    expander,
    *(body(helpers / name) for name in ("Resolution.lean", "Completeness.lean", "SizeWidth1.lean", "SizeWidth.lean")),
    *(body(stage / name) for name in ("Expansion.lean", "CubicFamily.lean", "TseitinCover.lean",
                                    "WidthSize.lean", "LinearCover.lean")),
]
header = """import ResolutionWidthTripleCover

/-!
Exponential ordinary resolution length for degree-three triple exact cover.

The cubic expander proof is from L-pcx-409, and the size-to-width theorem is
from the project's ProofComplexity helpers. Those source adaptations retain
the project Apache-2.0 license.

Compile ResolutionWidthTripleCover.lean first. Add the directory containing
its olean to LEAN_PATH when checking this file with the project's toolchain.
-/
"""
proof = header + "\n\n".join(modules) + "\n"
claims = (
    "PEqualNP.ResolutionCover.Expansion.majority_of_expansion",
    "PEqualNP.ResolutionCover.CubicFamily.exists_expands",
    "PEqualNP.ResolutionCover.TseitinCover.tseitin_3matching_width",
    "PEqualNP.ResolutionCover.exp_size_of_no_width",
    "PEqualNP.ResolutionCover.exp_size_of_linear_floor",
    "PEqualNP.ResolutionCover.expander_cover_width_floor",
    "PEqualNP.ResolutionCover.exponential_3matching_family",
)
(stage / "Combined.lean").write_text(proof)
(stage / "CombinedAudit.lean").write_text(proof + "\n" + "\n".join("#print axioms " + name for name in claims) + "\n")
