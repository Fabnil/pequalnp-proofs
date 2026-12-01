set -eu
stage=../../.pnp-local/tmp/comparison-gate-bounds
previous=../../.pnp-local/tmp/affine-independence-depth
export LEAN_PATH="$stage:$previous:$LEAN_PATH"
for module do
  lean -j1 -M8800 --root="$stage" -o "$stage/$module.olean" "$stage/$module.lean"
done
