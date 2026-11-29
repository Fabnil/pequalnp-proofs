"""Build the generic saturated read-once proof from the 48488 checker definitions."""
import argparse
from pathlib import Path


HERE = Path(__file__).resolve().parent
DEFS = HERE.parent / "signature-bitsets-48488/L48488SignatureDag.lean"
IMPORTS = ("import Mathlib.Data.Nat.Bitwise\n"
           "import Mathlib.Data.Fintype.Pi\n"
           "import PEqualNP.Defs.MetaComplexityLgpMono\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, default=DEFS)
    parser.add_argument("--exec", action="store_true", dest="execute")
    args = parser.parse_args()
    text = args.source.read_text()
    endpoint = "\ndef forceWs" if args.execute else "\ntheorem extractLiveBin_aux"
    text = text[:text.index(endpoint)]
    text = text.replace("import PEqualNP.Defs\n", IMPORTS, 1)
    sources = ["TightReadOnce48488.inc", "ForcedReadOnceLabels48488.inc"]
    if args.execute:
        sources += ["ReadOnceRowsF48488.inc", "ReadOnceClashProof48488.inc", "ReadOnceRowsProof48488.inc"]
    proof = "\n\n".join((HERE / file).read_text() for file in sources)
    args.output.write_text(text + "\n\n" + proof + "\nend PEqualNP.Outside.L_meta_48488\n")
