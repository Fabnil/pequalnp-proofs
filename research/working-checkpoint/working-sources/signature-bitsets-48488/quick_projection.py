"""Apply the checked empty-recipe shortcut and use a selected set of cut hints."""

import argparse
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent


def splice_quick(source, hints):
    quick = (ROOT / "line-resolution-agent/QuickEmpty48488.inc").read_text()
    nil_helpers = (ROOT / "FusedProjection48488.inc").read_text().split(
        "\ntheorem recipeCloseF_nil ", 1
    )[1].split("\ndef boundClosesProjectedF ", 1)[0]
    if "(directRecipe cut stock hist start)" in source:
        quick = quick.replace("lenN, appN, zeroAdd, fits]", "lenN, appN, zeroAdd, fits, directRecipe, List.all_nil]")
    start = source.index("\ndef knownClosesF ")
    stop = source.index("\ndef insertSortedF ", start)
    known = source[start:stop].replace("boundClosesF state b", "boundClosesQuickF state b")
    known = known.replace("rw [boundClosesF_eq", "rw [boundClosesQuickF_eq, boundClosesF_eq")
    source = source[:start] + "\ntheorem recipeCloseF_nil " + nil_helpers + quick + known + source[stop:]
    start = source.index("def cert_hint_pages ")
    stop = source.index("\ndef cert_boundsFor ", start)
    return source[:start] + hints.rstrip() + "\n" + source[stop:]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("hints", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = splice_quick(args.source.read_text(), args.hints.read_text())
    args.output.write_text(source)
    print(len(source.encode()))
