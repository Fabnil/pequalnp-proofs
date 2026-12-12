# Joint Boolean degree limits clock scheduling

Use the full numerical binary state chain \(\{0,\ldots,2^s-1\}\), nondecreasing letters, a binary clock, and an ordinary Boolean transition decoder. The joint degree is the exact multilinear degree in clock and state bits together. The degree promise refers to one representing polynomial for each output bit, even when only a prefix of binary clock addresses is used.

In joint degree two, one state-affine letter anywhere in the valid clock forces every letter to be state-affine. In particular a single identity padding slot in a safe graph gives an unconditional uniform polynomial-size cut compiler. On the other hand, degree two allows a common nonzero state-quadratic term at all times, including in the highest output row. For degree two or any fixed joint degree \(d\), if the highest \(s-b\) output rows are state-affine at every clock address and \(b\) is fixed, the suffix-safe label lies in \(\Delta_{2^b}^{\mathsf P}\) uniformly, even when the physical width and total defect are exponential.

## State coefficients have a separate clock budget

Write an output bit polynomial as
\[
 F(t,x)=\sum_{S\subseteq[s]} a_S(t)\prod_{i\in S}x_i .
\]
Uniqueness of multilinear interpolation on the full state cube makes \(a_S(t)\) the exact state coefficient at any fixed valid address \(t\). Total degree at most \(d\) gives \(\deg a_S\le d-|S|\) for \(|S|\le d\); higher state coefficients vanish. A state coefficient of weight \(d\) is therefore constant throughout the clock. With \(d=2\), if the letter is affine at any one address, all quadratic coefficients vanish identically. The state-affine checkpoint compiler then applies. Ordinary polynomial running time follows because its time functions, obtained by fixing state to zero or a unit probe, have degree at most two and can be tested for constancy on binary-prefix blocks using their weight-at-most-two samples. [State-affine checkpoint compiler](affine-ordered-cut-checkpoints.md)

The same obstruction can be phrased without coefficients. The second mixed difference along two state bits has no dependence on clock or on the other state bits. After fixing the other state bits, a joint quadratic polynomial has one common two-coordinate term plus a sum of terms that each involve at most one of the two chosen state coordinates. Those terms cancel in the rectangular difference. Lean checks this cancellation over any additive commutative group and its implication from one separable fibre. [Mixed second difference in Lean](ClockStateMixedDifference.lean)

On a full dyadic clock block, suppose the actual output maps switch between two fixed letters \(G_0\) and \(G_1\), with nonconstant selector \(B(t)\). Let \(r\) be the largest state degree of a component of \(G_1-G_0\). In the unique joint polynomial \(G_0(x)+B(t)(G_1(x)-G_0(x))\), any top-degree monomial of \(B\) times any degree-\(r\) state monomial of the difference remains, since \(G_0\) has no clock variables. Thus \(\deg B\le d-r\). More generally, the change in any fixed state coefficient of weight \(r\) from its value at a fixed time either vanishes everywhere on the block or is nonzero on a fraction at least \(2^{-(d-r)}\). This is the Boolean cube support bound for a nonzero multilinear polynomial, proved by fixing the variables outside an inclusion-maximal nonzero monomial. In particular, switching a quadratic elementary move against identity cannot be done at joint degree two, and isolated clock slots do not provide low-degree one-hot selectors for fixed nontrivial moves on a large clock subcube.

These claims allow nonaffine letters at every valid time. For example, on four states over \(\mathbb F_2\) with high bit \(u\) and low bit \(v\), let \(\ell(t)\) be any affine Boolean clock function. The formula
\[
 (u,v)\longmapsto (u,\ v+uv+\ell(t)u)
\]
gives respectively \((0,1,2,2)\) or \((0,1,3,3)\), both ordered, with a fixed \(uv\) coefficient in the low bit. A fixed quadratic **high** bit is also possible:
\[
 (u,v)\longmapsto (uv+\ell(t)(u+v),\ 0).
\]
Its high bit switches between AND and OR; the resulting maps are \((0,0,0,2)\) and \((0,2,2,2)\). These examples preserve the quadratic part without ever providing an affine padding letter.

## High affine output rows are autonomous

At each time, project the transition output to its highest \(s-b\) bits. This is an affine nondecreasing map from the entire \(s\)-bit chain to the shorter chain. Its nonzero input columns form a most-significant suffix of the input indices. Indeed if column \(i\) is nonzero, its highest pivot forces the map to strictly increase when \(x_i\) changes from zero to one and the other input bits are fixed. A vanished higher column \(j>i\) would imply the images of \(2^j\) and \(0\) agree, contradicting the increase between \(0,2^i,2^j\). The highest pivots of distinct nonzero columns are distinct: the pivot row at a column equals that input coordinate, as in the square affine proof. Thus there are at most \(s-b\) nonzero input columns, and none is a lower state bit. This rectangular argument applies over any field, since a Boolean-affine row in characteristic other than two depends on at most a single coordinate and can be read over \(\mathbb F_2\).

The high prefix therefore evolves on its own under an ordinary state-affine word. Its clock coefficients have degree bounded by \(d\) after substituting zero or unit states, so for fixed \(d\) the checkpoint algorithm evaluates the high trajectory from any queried start to any later clock address in polynomial time. For one original suffix query, use that high trajectory as a local input to the remaining \(b\) low state bits. At any time the high output is independent of the low input, so the low transition is nondecreasing on the full \(2^b\)-state chain. The new lower decoder is ordinary polynomial time: it computes the high trajectory up to the requested time and evaluates the original decoder on that prefix and the proposed low state.

For fixed \(b\), unrestricted ordered trajectory on \(2^b\) states lies in \(\Delta_{2^b}^{\mathsf P}\). Evaluating the original terminal predicate on the resulting high and low outputs gives the canonical suffix-safe cut in that class. At \(b=0\) only the polynomial-time affine compiler is needed. No absolute-defect promise is used. In joint degree two over \(\mathbb F_2\) the quadratic support of every row can be determined from a single valid letter using all mixed second differences at zero and unit states. [Fixed-state trajectory bound](ordered-rank-upper.md)

Lean checks the mixed second-difference statements. The degree budgeting, examples and mixed trajectory upper bound are textual.

[Axiom audit](ClockStateMixedDifference.audit.log) · [Quadratic state-only lift](quadratic-binary-chain-lift.md)
