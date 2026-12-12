# Uniform polynomial trajectories for quadratic ordered decoders

Consider a decoder on the full \(d\)-bit numerical chain, with \(d\) part of the input. The input specifies each output coordinate as a polynomial of total degree at most two over \(\mathbb F_2\) in the raw state and the binary layer address. Every letter \(T_t\) is assumed to be nondecreasing. Given the decoder, binary horizon, binary addresses \(s\le e\) and starting state \(x\), compute
\[
T_{e-1}\circ\cdots\circ T_s(x).
\]
A deterministic algorithm runs in time polynomial in the total explicit input length \(N\), with a universal exponent independent of \(d\). This counts the state bit count, the decoder description and the binary clock and interval addresses. The numerical horizon and the full state chain can be exponentially large.

The order promise is itself recognizable in deterministic polynomial time in this representation. A failure yields an explicit decreasing adjacent pair and its layer. The corresponding promise check becomes coNP-complete at joint degree three. [Recognition theorem](ordered-decoder-recognition.md)

## Exhaust the scale of the remaining core

The [canonical-core reduction](eight-state-joint-quadratic.md#the-remaining-core-problem) splits the query into dyadic clock cubes and solves invariant prefixes, triangular maps, low feedback polar rank, identity and absorbing cores. The [tail lift](canonical-core-tail-lifting.md) recovers an arbitrary triangular tail by polynomially many core queries. At high polar rank the remaining core is independent overwrite, with one control bit, \(w\) raw queue bits, shortened queue length \(n=w-1\), and an affine activity sign. Small cores are covered by the [eight-state result](eight-state-joint-quadratic.md).

Constant sign is covered by the [active-core algorithm](closed-active-core-compilers.md#constant-activity-sign-and-the-absorbing-control-regime). For nonconstant sign, let \(M\) be its least supported bit weight on the current clock cube. The following intervals and equality cases exhaust all positive integers \(M\).

| Scale | Uniform bound | Exact-trajectory compiler |
| --- | --- | --- |
| \(2M\le n\) | Polynomial | [Short and exact doubled length](overwrite-double-shortened-length.md) |
| \(M<n<2M\), weight \(2M\) absent | Polynomial | [Guarded paired plateaus](strict-medium-uniform-paired-guard.md) |
| \(M<n<2M\), weight \(2M\) supported | Polynomial | [Bounded third weight](supported-double-bounded-next-uniform.md) and [remote third weight](remote-supported-double-assembly.md) |
| \(M=n\), weight \(2M\) supported | Polynomial | [Critical doubled scale](critical-supported-double-uniform.md) |
| \(M=n\), weight \(2M\) absent | Polynomial | [Strict critical scale](strict-critical-polynomial.md) |
| \(M=w\) | Polynomial | [Exact raw length](exact-queue-length-polynomial.md) |
| \(w<M<2w\) | Polynomial | [Strict singleton solver](strict-long-medium-all-margins-uniform.md) and [lift through real doubles](affine-sign-lift.md) |
| \(M\ge2w\) | Polynomial | [Long constant packets](overwrite-double-shortened-length.md#long-aligned-runs) |

The [ten-bit corollary](ten-state-bits-polynomial.md) illustrates the earlier finite split. The uniform theorem replaces its finite complementary check with route and slope arguments for all widths.

At \(M<n<2M\), growing the state width grows the ordinary affine label to \(O(\log w)\) bits. The effective carrier incorporates the slope condition for matching the initial residue period. A true macro tag then fixes its origin syndrome up to a five-dimensional space. This leaves constantly many anchored labels for the positive-event avoidance test, and the polynomial number of generic labels can be used in the exact image and baseline computations. A paired-plateau guard also bounds the profile on all mark-free intervals when the second sign weight is at least \(4M\). It replaces the symbolic opposite-low search there by the polynomial guarded search. [Effective carrier and endpoint bounds](strict-medium-variable-width.md) · [Paired packet guard](strict-medium-uniform-paired-guard.md)

In the long-medium range the strict singleton proof keeps track of two survival modes. When neither an ideal-template violation nor a scalar equality forces a pin, every full image has at most three points. An identity span then prescribes the evolution of the two modes and fixes the lower scalar. The real-double lift controls both the fine residue profile and the coarse slopes using actual surviving triples. The same singleton certificates on shifted runs of length \(2M\) close the supported strict-medium case.

The core reduction, cube composition, and tail lift make polynomially many calls and do polynomial work around them. The high-rank reduction uses at most six auxiliary clock channels throughout, so the low-rank branch also costs polynomial time at variable width.

## Consequence for forced cuts

On a safe graph in this model, test whether a query node's unique suffix trajectory ends in the terminal taboo set. Its complement is the canonical suffix-safe cut. A polynomial-time taboo predicate gives a uniformly polynomial-time evaluator for that cut.

A uniform polynomial-time reduction that forces an NP-complete answer at its query node in every coherent cut would give \(\mathsf P=\mathsf{NP}\), including at variable width. For polynomial-size nonuniform graphs and terminal predicates, the corresponding circuit implication is \(\mathsf{NP}\subseteq\mathsf{P/poly}\), when the probe maps also have polynomial-size circuits. These implications assume the full jointly quadratic decoder with numerical order and an explicit description of polynomial bit length. The [decoder with a separate affine membership test](opposite-rank-affine-flag-hardness.md) is a different model. The [physical cubic construction](cubic-ordered-sat.md) already has NP-hard forced probes on eight states.

## Relation to finite monoid evaluation

[Beaudry, McKenzie, Péladeau and Thérien](https://epubs.siam.org/doi/10.1137/S0097539793249530) evaluate circuits over a finite monoid when the product circuit is supplied. Here the input is an address-indexed quadratic transition polynomial. After pinning the local clock, a small product circuit evaluates a macroblock, but the argument must first locate and constrain the long spans between irreversible merges without expanding the word. The simultaneous basis for two flags is the classical relative-position statement from [Bruhat decomposition](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/relative-richardson-varieties/21C8EDFA23BAD518DA432682E7B9C125). The extra calculation is a polynomial list of affine branches for absence of a translated event under two first-coordinate orders with a variable numerical bound.

Repeated complementary packets with both ranks equal to three rule out strengthening the rank promise by merely repeating fixed packets. The generic rank-three search is already ETH-hard on four states in the tabular model. The physical polynomial theorem uses constraints on the actual queue trajectories and feedback. [Exact example](LongMediumExamples.lean) · [Tabular lower bound](width-four-eth.md)

The complexity proof is textual. Lean checks the [two-order compatibility and avoidance criteria](TwoOrderLeading.lean), including the boundary case with no forced one and the case of a specified first forced one. [Lean audit](two-order-leading-audit.log)
