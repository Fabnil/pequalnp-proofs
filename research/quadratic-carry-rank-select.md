# Rank and order coordinates for quadratic ordered letters

Let \(W=2^s\) with \(s\ge2\), and let \(f\) be a nondecreasing self-map of the full numerical chain \([0,W-1]\). Each output bit has exact degree at most two in the input bits over a field. Given an evaluator for \(f\), one can count the distinct image values in any order interval and select the image value of a given ordinal in time polynomial in \(s\) and the evaluator's running time. The corresponding operations on the holes of the image have the same complexity. The algorithm distinguishes the characteristic-two promise from the other characteristics and otherwise uses Boolean evaluations of the decoder.

As a consequence, a succinct word of such letters with full-product rank at least \(C=3W/4\) admits polynomial-time suffix trajectory evaluation when identities can be skipped in polynomial time. With rank at least \(C-K\) for a fixed \(K\ge0\), suffix trajectories are in \(\Delta_{K+1}^{\mathsf P}\) under that same clock assumption. Both statements apply to joint-degree-two words with a common nonzero state-quadratic term, because no valid letter can be identity. With arbitrary time dependence the corresponding classes are \(\mathsf P^{\mathsf{NP}}\) and \(\Delta_{K+2}^{\mathsf P}\). On safe graphs the canonical suffix-safe cut has the same upper bounds, for arbitrary polynomial-time terminal masks.

## Count adjacent collisions

A monotone sequence has exactly one new distinct image value at each strict increase. On inputs \(0,\ldots,u\) the number of distinct images is \(u+1\) minus the number of equal adjacent pairs with lower endpoint \(x<u\).

Partition adjacent pairs by their carry position \(i\in[0,s-1]\). The lower endpoint has the form

\[
x=2^{i+1}h+(2^i-1)
\]

and its successor has the same high bits \(h\) and lower suffix \(2^i\) instead of \(2^i-1\). Fix one carry position and one output bit. Subtracting its two evaluations cancels all terms involving only the high bits, including their quadratic terms. The difference is an affine polynomial in the high bits. The affine coefficients can be recovered by evaluating the pair at zero and the unit assignments of \(h\).

The bound \(x<u\) becomes an initial interval of high prefixes. Decompose that interval into at most \(s+1\) disjoint aligned binary subcubes. In characteristic two the affine system for a collision is over the prime field \(\mathbb F_2\), so on each subcube use Gaussian elimination, assigning zero to inconsistent systems and \(2^d\) to a solution space of dimension \(d\).

In characteristic different from two, solve the collision conditions in descending order of output bit significance. On the current subcube the higher output bits of the compared pair already agree. Monotonicity implies that the signed difference at the next output bit takes only the values zero and one on this subcube. An affine function of Boolean coordinates with at most two values can have at most one nonzero coefficient in this characteristic. Indeed, if two coefficients \(a,b\) are nonzero, fix all the other coordinates. The four resulting values are \(c,c+a,c+b,c+a+b\). If there are only two values, both \(c+a\) and \(c+b\) must be the same non-\(c\) value, so \(a=b\). The fourth value then differs from both \(c\) and \(c+a\) because \(a\ne0\) and \(2a\ne0\). Solving the next zero condition thus gives the empty set or fixes at most one coordinate of the current subcube. The nonempty solution is a subcube and its cardinality follows from the number of free coordinates. All decisions require only zero/unit evaluations on the current subcube. No representation of arbitrary elements of the field is needed.

Add these counts over subcubes and over the \(s\) carry positions. All counts have \(O(s)\) bits. This proves the input-prefix rank algorithm using only polynomially many calls to the letter evaluator.

In joint degree two the carry-system matrix is also independent of time. A term containing a high state bit and a changed low state bit already uses total degree two. Its coefficient is constant in the clock. Every varying term contributes only to the right-hand side after subtraction, and that right-hand side is affine in the clock bits. In characteristic two the nonempty collision sets at different times are cosets of a fixed linear subspace. In the other characteristics they are subcubes with the same free coordinates, precisely the zero columns of the common matrix. A free coordinate entails a zero column by comparing two solutions differing only there, and a zero column imposes no restriction. Thus over any field the full-cube collision count in one carry class has at most one nonzero value as time varies.

Lean checks the affine cancellation, time invariance of the slope, and the four-value argument used in characteristic different from two. The axiom audit reports only \(\mathrm{propext}\), \(\mathrm{Classical.choice}\), and \(\mathrm{Quot.sound}\). The count algorithm and complexity transfers are textual. [Carry difference identities](QuadraticCarryDifference.lean)

## Rectangular order coordinates

Write \(R_f(y)=|\operatorname{im}(f)\cap[0,y]|\). Find the last \(u\) with \(f(u)\le y\) by binary search, or return zero if there is no such input. The input-prefix rank algorithm then gives \(R_f(y)\). The number of holes at most \(y\) is \(y+1-R_f(y)\). A second binary search on either count function selects the point with a specified ordinal, using the least \(y\) where the count exceeds its zero-based ordinal. In particular image membership is the difference of the counts at \(y\) and \(y-1\).

Suppose \(\operatorname{rank}(f)\le C\) and let \(E_f\) consist of its image plus the first \(C-\operatorname{rank}(f)\) holes. The exact count of elements of \(E_f\) at most \(y\) is

\[
R_f(y)+\min\bigl(C-\operatorname{rank}(f),\,y+1-R_f(y)\bigr).
\]

This gives an increasing bijection \(e_f:[0,C-1]\to E_f\) and inverse on \(E_f\), with polynomial-time evaluation in both directions. It is unnecessary to list the image, its complement, or the added holes. The construction works even when \(C\) and the number of holes added are exponential in the binary description length.

## The maximal nonidentity rank endpoint

Every contiguous subword has rank at least that of the full product. A nonidentity quadratic letter has rank at most \(3W/4\) by the [single-letter rank bound](binary-state-degree-defect.md). Thus under the endpoint rank promise, every nonidentity letter has rank exactly \(C\).

For a queried suffix with at least one nonidentity letter, let \(a\) and \(b\) be its first and last nonidentity positions. On reaching layer \(a+1\), compute the ordinal of \(f_a(v)\) in \(\operatorname{im}(f_a)\), where \(v\) is the queried suffix start. Each subsequent nonidentity letter must map the prior reachable image of size \(C\) injectively onto its own size-\(C\) image. It preserves that ordinal. At the end select the same ordinal from \(\operatorname{im}(f_b)\). An all-identity suffix leaves the input state unchanged. If finding \(a,b\) is polynomial, the trajectory algorithm is polynomial. In general, an interval contains a nonidentity letter if some pair of a time and a state in it witnesses a change, an NP predicate with binary indices. Binary search finds \(a,b\) in \(\mathsf P^{\mathsf{NP}}\).

## Constant slack below the endpoint

Suppose the promised full rank is at least \(C-K\). In a queried suffix with a nonidentity letter, apply its first such letter to the start and encode the result in \(E_f\). At each later nonidentity layer replace the original letter \(f\) by \(e_f^{-1}\circ f\circ e_g\), where \(g\) is the most recent previous nonidentity letter in the suffix. Identity layers keep the current coordinate system. These are total nondecreasing maps on the chain of size \(C\), because the image of each new \(f\) belongs to \(E_f\). The new full product retains at least \(C-K\) values. Its outputs from all \(C\) starting coordinates include every old terminal value attainable from the entire first-letter image after decoding.

The rectangular order-coordinate algorithms above construct the new decoder implicitly, with the same clock length. Its cost is polynomial with an identity-skipping algorithm, and \(\mathsf P^{\mathsf{NP}}\) with an arbitrary polynomial-time transition evaluator. The ordered-word fixed-defect trajectory recursion then uses at most \(K\) further nested NP levels. Each recursive step removes one absent image value, encodes by its numerical position, and finds nonidentity times by interval search. The cost of an individual step is polynomial in the binary description lengths, so a fixed \(K\) permits exponentially large chain widths. This gives \(\Delta_{K+1}^{\mathsf P}\) or \(\Delta_{K+2}^{\mathsf P}\), respectively. [Ordered trajectory recursion](ordered-rank-upper.md)

For joint degree two with common nonzero state-quadratic part, uniqueness of multilinear coefficients excludes identity at every valid time. Initial and final positions, and each preceding nonidentity position needed in the first reduction, are then available directly from the clock. The common quadratic part need not be given separately, since zero/unit/two-coordinate state samples at any one valid address determine it. [Joint clock degree](joint-degree-clock-rigidity.md)

Finally, a vertex belongs to the suffix-safe cut if its deterministic suffix trajectory ends outside the terminal forbidden set. This cut is coherent on every safe graph, and evaluating its membership takes one suffix trajectory computation followed by the terminal predicate. The complexity bounds are uniform in the ordinary decoder descriptions, public graph, layer and state. The horizon is binary and is never enumerated.

## Obstruction to a fixed spectator half

Consider a quadratic macro construction whose letters fix the upper half of the full binary chain pointwise. Write a physical state as \((a,x)\), with \(a\) its highest bit. Restrict any lower output row to \(a=1\). It must equal its input coordinate, so every pure quadratic coefficient in the lower bits vanishes by multilinear uniqueness. Terms involving \(a\) cannot change these pure quadratic coefficients. Thus each letter's lower-coordinate map on \(a=0\) is affine. An active trajectory with both endpoints in the lower half cannot enter \(a=1\), since those states are fixed by every later letter.

It follows that each macro on a fixed lower-half codebook is the restriction of an affine map in \(s-1\) bits. If the macros realize all elementary adjacent merges, each code has an affine point indicator, obtained by subtracting an input coordinate from the corresponding output coordinate of a macro that moves only that code. Hence the codebook has at most \(s\) states. This excludes the use of a pointwise fixed spectator half for a quadratic universal lift of polynomial physical width. The bound concerns this padding construction and allows spectator sets whose trajectories move between layers.

[Axiom audit](quadratic-carry-difference-audit.log)
