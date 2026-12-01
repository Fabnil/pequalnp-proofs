set -eu
stage=../../.pnp-local/tmp/graphic-coset-parity
export LEAN_PATH="$stage:$LEAN_PATH"
for module do
  lean -j1 -M8800 --root="$stage" -o "$stage/$module.olean" "$stage/$module.lean"
done
