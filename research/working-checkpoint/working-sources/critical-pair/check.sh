set -eu
scratch=../../.pnp-local/tmp
stage="$scratch/critical-pair"
for dep in critical-pair critical-pair-layout critical-pair-check critical-pair-interval critical-pair-separator critical-pair-pivot critical-pair-envelope parity-reach-interval monotone-not-transcript not-transcript signature-rank-code critical-rank-cut critical-cut-circuit padded-circuit-bridge critical-parity-path critical-parity-boundary critical-cut-compiler drop-rank-sandwich drop-rank drop-rank-semantics drop-certificate-check fixed-pins-ksat circuit-trace-cnf drop-canonical-barrier drop-canonical-feasibility drop-rank-envelope rounded-negation rounded-band-padding rounded-band-lower near-fischer-rank near-fischer-ordinary rank-guard-circuit sparse-hamming-band sparse-band-hash central-band-padding hamming-band balanced-fast-compilers min-plus-repeat-lower min-plus-branch-count unused-row-min-plus same-board-min-plus near-balanced-min-plus-matching balanced-min-plus-linear balanced-min-plus-positive balanced-min-plus-any-factor balanced-min-plus-approx balanced-min-plus robust-affine-matching matching-affine-lift binary-replica-barrier path-clones endpoint-calibration top-calibration correlation-l1 calibrated-approx cover-peaks switch-copies replicated-correlation minus-reuse signed-unit-half intercept-cover-face binary-cover-face branching-shared balanced-dag-separation affine-branching-bound balanced-read-bound affine-layer-bound balanced-slice single-negation branching-gap flexible-gap connected-gap constant-gap power-error clique-completeness rational-simulation bounded-description continuous-noise continuous-complements mixed-radix-complements layered-grid-tables noisy-layered-complement noisy-complement bounded-complement-precision countable-complement diagonal-weight-scales scaled-positive-negation quantized-negation not-depth-transfer internal-not-transfer budgeted-input-complements input-negation-gap min-color-gap powered-color-gap relative-color-gap partite-color-robust clique-saturation saturation-cover saturation-compiler sparse-disjoint-assignment disjoint-compression robust-cuts magnitude-circuits deficit-circuits rounding-circuits level-circuits \
  affine-monotone sparse-partite max-compression signed-binary binary-flow approx-flow \
  affine-flow ternary-cover newton-cover polytope-cover joint-cover sos-cover
do
  LEAN_PATH="$LEAN_PATH:$scratch/$dep"
done
export LEAN_PATH
for mod do
  lean -j1 -M8800 --root="$stage" -o "$stage/$mod.olean" "$stage/$mod.lean"
done
