"""Build the 48488 certificate with the checked projection and transition shortcuts."""
import argparse
from pathlib import Path
import sys

import abbreviate_checks_48488
import cache_binops_48488
import cache_signature_guards
import compact_block_join_48488
import direct_projection_48488
import factor_direct_ref_48488
import factor_relabel_48488


TMP = Path(__file__).resolve().parent.parent
SIGNATURES = TMP / "signature-bitsets-48488"
sys.path.insert(0, str(SIGNATURES))
from quick_projection import splice_quick


def optimized(source: str, hints: str) -> str:
    for patch in (
        direct_projection_48488.patch,
        cache_signature_guards.patch,
        cache_binops_48488.patch,
        factor_direct_ref_48488.patch,
        factor_relabel_48488.patch,
        compact_block_join_48488.patch,
        abbreviate_checks_48488.patch,
    ):
        source = patch(source)
    return splice_quick(source, hints)


def generic_source(source: str, original: str) -> str:
    prefix = source[:source.index("\ndef cert_mask ")]
    prefix = direct_projection_48488.replace_once(prefix, "import PEqualNP.Defs\n",
        "import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n"
        "import PEqualNP.Defs.MetaComplexityLgpMono\n")
    join = source[source.index("\nabbrev MainBlockChecked "):source.index("\ntheorem cert_lower ")]
    return (prefix + "\n\ndef cert_check (_i : Nat) : Bool := true\n" + join + "\n\n"
            + factor_relabel_48488.generic_relabels(original)
            + "\nend PEqualNP.Outside.L_meta_48488\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, default=SIGNATURES / "L48488SignatureDag.lean")
    parser.add_argument("--hints", choices=("same", "plus20k"), default="same")
    parser.add_argument("--generic", action="store_true")
    args = parser.parse_args()
    original = args.source.read_text()
    hint_file = TMP / "line-resolution-agent" / f"48488-empty-hints-{args.hints}.inc"
    source = optimized(original, hint_file.read_text())
    final_name = "\ntheorem PEqualNP.Outside.L_meta_48488 "
    assert source[source.index(final_name):] == original[original.index(final_name):]
    size = len(source.encode())
    if size > 512 * 1024:
        parser.error(f"certificate is {size} bytes, above the 512 KiB limit")
    args.output.write_text(generic_source(source, original) if args.generic else source)
    print(f"{size} bytes for the full certificate, {512 * 1024 - size} bytes below the cap")
