# Polynomial trajectories on the full six-bit chain

The [polynomial five-bit theorem](thirty-two-state-polynomial.md) extends to the full numerical chain on six state bits. The decoder coordinates are jointly quadratic in the state and binary clock bits, each physical letter is nondecreasing, and the supplied horizon and query bounds are binary. Exact endpoints and canonical suffix-safe cuts are computable in deterministic polynomial time, with a polynomial-time terminal test for the cut.

The structural reduction, bounded-polar compiler, identity and absorbing core algorithms, and [triangular-tail lift](canonical-core-tail-lifting.md) work at this size. A closed independent-overwrite core with at most five non-invariant bits is covered by the five-bit result. The only additional core has one control bit and five raw register bits, of which four are retained in canonical shortened coordinates. Constant sign is already covered. Let \(M\) be the least supported sign bit weight in an aligned clock cube.

- For \(M=1\) the longest run is two, so the short-run algorithm applies.
- For \(M=2\) the raw register length is \(2M+1\). The [exact doubled-run compiler](overwrite-double-shortened-length.md) applies, with no restriction on the later sign bits or feedback rank.
- For \(M=4\) the shortened register has length \(M\). The [critical rank-three packet theorem](strict-critical-rank-three.md) applies to both possible sign patterns.
- For \(M=8\) use aligned sixteen-letter packets. The second eight letters are constant-sign, since the sign's first supported bit has weight eight. Their shortened input is valid after the first eight physical letters. A constant run of length \(2\cdot4=8\) in shortened coordinates has rank at most three by the [long constant-run estimate](strict-critical-rank-three.md#constant-runs-of-at-least-twice-the-shortened-length). Appending the raw decoration at the terminal layer keeps that rank bound. The entire sixteen-letter packet depends on a constant affine profile and one quadratic bit, so the [rank-three event algorithm](constant-profile-quadratic-bridges.md) applies.
- For \(M\ge16\) there are aligned constant-sign runs of length at least twice the raw register size. Use the [long-run compiler](overwrite-double-shortened-length.md#long-aligned-runs).

Clipped packets at the fixed scales have bounded numerical length. The longer algorithms take binary endpoints directly. Each cube evaluator passes its exact raw state to the next cube. This is a textual corollary of the core theorems, with no additional oracle.
