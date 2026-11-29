from pathlib import Path

stage = Path(__file__).resolve().parent
workspace = stage.parents[2]
project = workspace / "pequalnp-proofs/lean"
proofs = workspace / "research"
donor = (project / "PEqualNP/Search/Helpers/Graph.lean").read_text()
prefix, source = donor.split("\n\n", 1)
assert prefix == "import PEqualNP.Defs"
base = (proofs / "ResolutionWidthTripleCover.lean").read_text()
graph_import = "import PEqualNP.Search.Helpers.Graph\n"
if graph_import not in base:
    assert base.count(source) == 1
    assert base.startswith("import Mathlib\nimport PEqualNP.Defs\n")
    base = base.replace(source + "\n", "", 1)
    base = base.replace("import PEqualNP.Defs\n", "import PEqualNP.Defs\n" + graph_import, 1)
assert source not in base
(stage / "ResolutionWidthTripleCover.lean").write_text(base)
