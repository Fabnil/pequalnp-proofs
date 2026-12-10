# Polynomial trajectories at every fixed state width

For every fixed \(d\), consider a decoder on the full \(d\)-bit numerical chain. The input specifies each output coordinate as a polynomial of total degree at most two over \(\mathbb F_2\) in the raw state and the binary layer address. Every letter \(T_t\) is assumed to be nondecreasing. Given the decoder, binary horizon, binary addresses \(s\le e\) and starting state \(x\), compute
\[
T_{e-1}\circ\cdots\circ T_s(x).
\]
There is a deterministic algorithm polynomial in the description and address lengths, at every fixed \(d\). The polynomial may depend on \(d\).

## Exhaust the scale of the remaining core

The [canonical-core reduction](eight-state-joint-quadratic.md#the-remaining-core-problem) splits the query into dyadic clock cubes and solves invariant prefixes, triangular maps, low feedback polar rank, identity and absorbing cores. The [tail lift](canonical-core-tail-lifting.md) recovers an arbitrary triangular tail by polynomially many core queries. At high polar rank the remaining core is independent overwrite, with one control bit, \(w\) raw queue bits, shortened queue length \(n=w-1\), and an affine activity sign. Small cores are covered by the [eight-state result](eight-state-joint-quadratic.md).

Constant sign is covered by the [active-core algorithm](closed-active-core-compilers.md#constant-activity-sign-and-the-absorbing-control-regime). For nonconstant sign, let \(M\) be its least supported bit weight on the current clock cube. The following intervals and equality cases exhaust all positive integers \(M\).

| Scale | Exact-trajectory compiler |
| --- | --- |
| \(2M\le n\) | [Short and exact doubled length](overwrite-double-shortened-length.md) |
| \(M<n<2M\) | [Strict medium and affine event gaps](strict-medium-polynomial.md) |
| \(M=n\) | [Critical shortened length](strict-critical-rank-three.md) |
| \(M=w\) | [Exact raw length](exact-queue-length-polynomial.md) |
| \(w<M<2w\) | [Strict two-run opposite-low lemma](strict-long-medium-opposite-low.md) |
| \(M\ge2w\) | [Long constant packets](overwrite-double-shortened-length.md#long-aligned-runs) |

The new two-run lemma covers both signs across all aligned packets and does not need control of later sign weights. The [ten-bit corollary](ten-state-bits-polynomial.md) illustrates the previous split. The general scale argument now replaces its finite complementary check with a proof for every \(w<M<2w\).

## Consequence for forced cuts

On a safe graph in this model, test whether a query node's unique suffix trajectory ends in the terminal taboo set. Its complement is the canonical suffix-safe cut. A polynomial-time taboo predicate makes that cut polynomial-time computable. In a uniform family of shared graphs of fixed state width with polynomial-time decoder and probe construction, forcing the answer to a polynomial-time probe of an NP-complete problem in every coherent cut would give \(\mathsf P=\mathsf{NP}\). With polynomial-size nonuniform graph descriptions the conclusion is \(\mathsf{NP}\subseteq\mathsf{P/poly}\), by hardwiring the descriptions in circuits for the canonical cut. These implications apply to the full jointly quadratic decoder with numerical order. They leave open other decoder models, including one with an additional explicit affine membership test.

## Comparison and uniform-width frontier

[Beaudry, McKenzie, Péladeau and Thérien](https://epubs.siam.org/doi/10.1137/S0097539793249530) evaluate circuits over a finite monoid when the product circuit is supplied. Here the input is an address-indexed quadratic transition polynomial. After pinning the local clock, a small product circuit evaluates a macroblock, but the argument must first locate and constrain the long spans between irreversible merges without expanding the word. The simultaneous basis for two flags is the classical relative-position statement from [Bruhat decomposition](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/relative-richardson-varieties/21C8EDFA23BAD518DA432682E7B9C125). The extra calculation is a polynomial list of affine branches for absence of a translated event under two first-coordinate orders with a variable numerical bound.

The two-run range \(w<M<2w\) already gives quasipolynomial time when \(w\) is part of the input. The fixed-width proof at \(M<n<2M\) has a separate bottleneck. In the long-gap test its ordinary affine profile uses \(O(\log w)\) bits once the within-run slopes and a constant number of edge samples are shared. Positive-tag avoidance uses an intersection of branch lists, one list per attainable profile. The product over \(2^{O(\log w)}\) lists does not give a quasipolynomial bound. A joint test for those profiles would remove this obstruction.

The complexity proof is textual. Lean checks the [two-order compatibility and avoidance criteria](TwoOrderLeading.lean), including the boundary case with no forced one and the case of a specified first forced one. [Lean audit](two-order-leading-audit.log)
