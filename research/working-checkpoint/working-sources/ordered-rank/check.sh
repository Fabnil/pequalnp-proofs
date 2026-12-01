# From lean/ use lake env sh path/to/check.sh with Mathlib oleans available.
set -eu
audit_dir=$(dirname "$0")
source_dir=${1:-../research}
build_dir="$PWD/.lake/ordered-rank-audit"
mkdir -p "$build_dir"
export LEAN_PATH="$LEAN_PATH:$build_dir"
for module in OrderedSmallGenerators OrderedRankEnvelope OrderedSuffixRankCut OrderedReplayProbe
do
  lean -j1 -M6800 --root="$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
lean -j1 -M6800 --root="$audit_dir" "$audit_dir/AuditOrderedRank.lean"
