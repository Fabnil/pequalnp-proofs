set -eu
scratch=../../.pnp-local/tmp
stage="$scratch/noisy-layered-complement"
for dep in noisy-layered-complement noisy-complement bounded-complement-precision diagonal-weight-scales scaled-positive-negation quantized-negation not-depth-transfer internal-not-transfer budgeted-input-complements input-negation-gap min-color-gap powered-color-gap relative-color-gap partite-color-robust clique-saturation saturation-cover saturation-compiler sparse-disjoint-assignment disjoint-compression robust-cuts magnitude-circuits deficit-circuits rounding-circuits level-circuits \
  affine-monotone sparse-partite max-compression signed-binary binary-flow approx-flow \
  affine-flow ternary-cover newton-cover polytope-cover joint-cover sos-cover
do
  LEAN_PATH="$LEAN_PATH:$scratch/$dep"
done
export LEAN_PATH
for mod do
  lean -j1 -M8800 --root="$stage" -o "$stage/$mod.olean" "$stage/$mod.lean"
done
