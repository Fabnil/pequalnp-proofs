# From lean/, use lake env sh path/to/check.sh [source-dir [dependency-dir]].
set -eu
audit_dir=$(dirname "$0")
source_dir=${1:-../research}
dependency_dir=${2:-$source_dir}
build_dir="$PWD/.lake/ordered-idle-frontier-audit"
mkdir -p "$build_dir"
export LEAN_PATH="$LEAN_PATH:$build_dir"
lean -j1 -M6800 --root="$dependency_dir" -o "$build_dir/OrderedSmallGenerators.olean" "$dependency_dir/OrderedSmallGenerators.lean"
for module in OrderedCounterExit OrderedCutEnvelope OrderedBinaryReplay OrderedUnanchoredReplay
do
  lean -j1 -M6800 --root="$source_dir" -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
lean -j1 -M6800 --root="$audit_dir" "$audit_dir/AuditOrderedIdleFrontier.lean"
