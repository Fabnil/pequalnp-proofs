# Quadratic ordered trajectories at fixed and variable state width

For every fixed \(d\), consider a decoder on the full \(d\)-bit numerical chain. The input specifies each output coordinate as a polynomial of total degree at most two over \(\mathbb F_2\) in the raw state and the binary layer address. Every letter \(T_t\) is assumed to be nondecreasing. Given the decoder, binary horizon, binary addresses \(s\le e\) and starting state \(x\), compute
\[
T_{e-1}\circ\cdots\circ T_s(x).
\]
At every fixed \(d\), a deterministic algorithm runs in time polynomial in the description and address lengths. With \(d\) part of the input and explicit input length \(N\), a deterministic algorithm runs in \(2^{O((\log N)^3)}\) time. These bounds count the binary layer address, the bit count of the state, the explicit coefficients, and the binary interval bounds. Neither bound depends on expanding the numerical horizon or the full state chain.

The order promise is itself recognizable in deterministic polynomial time in this representation. A failure yields an explicit decreasing adjacent pair and its layer. The corresponding promise check becomes coNP-complete at joint degree three. [Recognition theorem](ordered-decoder-recognition.md)

## Exhaust the scale of the remaining core

The [canonical-core reduction](eight-state-joint-quadratic.md#the-remaining-core-problem) splits the query into dyadic clock cubes and solves invariant prefixes, triangular maps, low feedback polar rank, identity and absorbing cores. The [tail lift](canonical-core-tail-lifting.md) recovers an arbitrary triangular tail by polynomially many core queries. At high polar rank the remaining core is independent overwrite, with one control bit, \(w\) raw queue bits, shortened queue length \(n=w-1\), and an affine activity sign. Small cores are covered by the [eight-state result](eight-state-joint-quadratic.md).

Constant sign is covered by the [active-core algorithm](closed-active-core-compilers.md#constant-activity-sign-and-the-absorbing-control-regime). For nonconstant sign, let \(M\) be its least supported bit weight on the current clock cube. The following intervals and equality cases exhaust all positive integers \(M\).

| Scale | Uniform bound | Exact-trajectory compiler |
| --- | --- | --- |
| \(2M\le n\) | Polynomial | [Short and exact doubled length](overwrite-double-shortened-length.md) |
| \(M<n<2M\), weight \(2M\) absent | Polynomial | [Guarded paired plateaus](strict-medium-uniform-paired-guard.md) |
| \(M<n<2M\), weight \(2M\) supported | Polynomial for [specified deficits and sign weights](strict-medium-second-weight.md), otherwise \(2^{O((\log N)^3)}\) | [Strict medium with effective carrier](strict-medium-variable-width.md) |
| \(M=n\), weight \(2M\) supported | Polynomial | [Critical doubled scale](critical-supported-double-uniform.md) |
| \(M=n\), weight \(2M\) absent | Polynomial | [Strict critical scale](strict-critical-polynomial.md) |
| \(M=w\) | Polynomial | [Exact raw length](exact-queue-length-polynomial.md) |
| \(w<M<2w\), \(M-w\ge\epsilon M\) for fixed \(\epsilon>0\) | Polynomial | [Fractional margin](long-medium-fractional-margin-uniform.md) |
| \(w=M-1\), control tap one | Polynomial | [Full affine sign with real doubles](control-one-real-doubles.md) |
| \(w<M<2w\) in general | \(2^{O((\log N)^3)}\) | [Strict two-run opposite-low lemma](strict-long-medium-opposite-low.md) |
| \(M\ge2w\) | Polynomial | [Long constant packets](overwrite-double-shortened-length.md#long-aligned-runs) |

The new two-run lemma covers both signs across all aligned packets for arbitrary later sign weights. The [ten-bit corollary](ten-state-bits-polynomial.md) illustrates the previous split. The general scale argument replaces its finite complementary check with a proof for every \(w<M<2w\).

At \(M<n<2M\), growing the state width grows the ordinary affine label to \(O(\log w)\) bits. The effective carrier incorporates the slope condition for matching the initial residue period. A true macro tag then fixes its origin syndrome up to a five-dimensional space. This leaves constantly many anchored labels for the positive-event avoidance test, and the polynomial number of generic labels can be used in the exact image and baseline computations. A paired-plateau guard also bounds the profile on all mark-free intervals when the second sign weight is at least \(4M\). It replaces the symbolic opposite-low search there by the polynomial guarded search. [Effective carrier and endpoint bounds](strict-medium-variable-width.md) · [Paired packet guard](strict-medium-uniform-paired-guard.md)

The core reduction, cube composition, and tail lift make polynomially many calls and do polynomial work around them. The high-rank reduction uses at most six auxiliary clock channels throughout, so the low-rank branch still costs polynomial time at variable width. The bound for each fixed width follows by keeping the logarithmic packet profiles and every complete raw state width fixed.

## Consequence for forced cuts

On a safe graph in this model, test whether a query node's unique suffix trajectory ends in the terminal taboo set. Its complement is the canonical suffix-safe cut. A polynomial-time taboo predicate gives the same polynomial or quasipolynomial bound on evaluating that cut.

In a uniform family of shared graphs at fixed state width, a polynomial-time reduction that forces an NP-complete answer at its query node in every coherent cut would give \(\mathsf P=\mathsf{NP}\). At variable width, the corresponding implication is \(\mathsf{NP}\subseteq\mathsf{QP}\). For polynomial-size nonuniform graph descriptions the corresponding consequences concern circuit size, because the graph and terminal-test circuits can be hardwired. At fixed width this gives \(\mathsf{NP}\subseteq\mathsf{P/poly}\). The implications assume the full jointly quadratic decoder with numerical order and an explicit description of polynomial bit length. The [decoder with a separate affine membership test](opposite-rank-affine-flag-hardness.md) is a different model.

## Relation to finite monoid evaluation

[Beaudry, McKenzie, Péladeau and Thérien](https://epubs.siam.org/doi/10.1137/S0097539793249530) evaluate circuits over a finite monoid when the product circuit is supplied. Here the input is an address-indexed quadratic transition polynomial. After pinning the local clock, a small product circuit evaluates a macroblock, but the argument must first locate and constrain the long spans between irreversible merges without expanding the word. The simultaneous basis for two flags is the classical relative-position statement from [Bruhat decomposition](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/relative-richardson-varieties/21C8EDFA23BAD518DA432682E7B9C125). The extra calculation is a polynomial list of affine branches for absence of a translated event under two first-coordinate orders with a variable numerical bound.

The remaining uniform-width question is whether the quasipolynomial packet searches can be made polynomial. Repeated complementary packets with both ranks equal to three rule out strengthening the rank promise by merely repeating fixed packets. The generic rank-three search is already ETH-hard on four states in the more expressive tabular model. The new polynomial ranges also use constraints on actual physical feedback. [Exact example](LongMediumExamples.lean) · [Tabular lower bound](width-four-eth.md)

The complexity proof is textual. Lean checks the [two-order compatibility and avoidance criteria](TwoOrderLeading.lean), including the boundary case with no forced one and the case of a specified first forced one. [Lean audit](two-order-leading-audit.log)
