set -eu
stage=../../.pnp-local/tmp/modular-clause-progress
export LEAN_PATH="$stage:$LEAN_PATH"
for module do
  lean -j1 -M4200 --root="$stage" -o "$stage/$module.olean" "$stage/$module.lean"
done
