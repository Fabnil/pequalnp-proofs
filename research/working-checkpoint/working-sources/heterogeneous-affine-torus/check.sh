set -eu
stage=../../.pnp-local/tmp/heterogeneous-affine-torus
export LEAN_PATH="$stage:${LEAN_PATH:-}"
for module do
  lean -j1 -M4100 --root="$stage" -o "$stage/$module.olean" "$stage/$module.lean"
done
