# Run from lean/ using lake env sh path/to/check.sh.
# This uses the project toolchain and the cached Mathlib oleans.
# Build +PEqualNP.Outside.L_lib_823:olean before running if needed.
set -eu
audit_dir=$(dirname "$0")
research_dir=../research
build_dir="$PWD/.lake/ordered-structure-audit"
mkdir -p "$build_dir"
export LEAN_PATH="$LEAN_PATH:$build_dir"
for module in CutWitnessSearch LayeredCutGraph OrderedCutBlock \
  OrderedCutFromWitness OrderedWitnessCut OrderedTailCut TriangularWitnessTail \
  OrderedClearProfile FiniteTransformationWitness AffineTreePorts \
  AlternatingFormulaRank OrderedQuantifierAccumulator
do
  lean -j1 -M8800 --root="$research_dir" -o "$build_dir/$module.olean" "$research_dir/$module.lean"
done
lean -j1 -M8800 --root="$audit_dir" "$audit_dir/AuditOrderedStructure.lean"
