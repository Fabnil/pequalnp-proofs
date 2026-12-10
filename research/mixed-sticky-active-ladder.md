# Mixed AND/OR sticky rows force a single guard down an active prefix

Let \(F_t\) be nondecreasing maps of the \(s\)-bit numerical chain with \(s\ge3\), with joint degree at most two in clock and state over \(\mathbb F_2\). Number coordinates from most to least significant. Suppose the highest output has the quadratic term \(BG\), where \(B,G\) are the two highest raw input bits. By the one-extra-bit dependence bound, the highest output only reads \(B,G\). Its only possible nondecreasing forms with this quadratic term are AND and OR, so write
\[
B'_t=BG+m(t)(B+G),
\]
where \(m=0\) denotes AND and \(m=1\) denotes OR. The mode \(m(t)\) is affine because it is the coefficient of the linear state term \(B\).

Call output row \(j\), \(2\le j<s\), active when it consumes the one extra raw input bit \(x_{j+1}\) below its own position. Assume rows \(2,\ldots,s-1\) are active. Then there are three possible ordered dynamics for the first \(s-1\) output rows. In all three, products of just \(s\) letters have rank at most \(4s+2\), independent of horizon and physical width. In the guard type \(B=G\), suffix trajectories and safe cuts have a polynomial-time evaluator, even with mixed clock-state dependence in the highest row and any admissible last output row.

The same classification applies to a leading active prefix ending at its first inactive row, after restricting to that autonomous prefix. A terminal predicate that reads only that prefix inherits the guard-\(B=G\) algorithm.

## One active quadrant in each top-output half

For an output row \(j\) that consumes \(x_{j+1}\), its derivative in this bit is affine in the raw \(j\)-bit prefix and clock. The linear coefficients on the prefix are fixed across time by joint degree. Consider the ordered projection onto the first \(j\) output rows. Within a prefix where this derivative is one, flipping the extra bit changes the final projected bit from zero to one. There cannot be two such prefixes in the same fiber of the higher \(j-1\) output bits. If the affine derivative were identically one on a valid time slice, its support would have twice the capacity of the projection's higher prefix. If its state slope is nonzero its support has exactly \(2^{j-1}\) entries, so it contains one entry per higher output prefix. Hence activity is independent of time and a nonzero derivative selects exactly one raw prefix above every higher output value.

At row 2 the raw prefixes are quadrants \((B,G)\). The highest output partitions them into one exceptional quadrant \(e\) and a collapsed triple. The exceptional quadrant is \(e=00\) under OR and \(e=11\) under AND. The active pair must consist of \(e\) and one other quadrant \(d\) in the triple. Thus the guard is
\[
A(B,G,t)=\lambda B+\mu G+\delta(t),\qquad
\delta(t)=1+(\lambda+\mu)(1-m(t)),
\]
for a fixed nonzero pair \((\lambda,\mu)\). Within the active pair the second row is exactly \(x_3\). Within the collapsed triple, quadrants before \(d\) have second output zero and quadrants after \(d\) have second output one, by comparison with the two endpoints in \(d\).

The same guard propagates down every contiguous active row. Inductively suppose the first \(j-1\) output bits copy the incoming tail \(x_3,\ldots,x_j\) on each of the two active quadrants, retaining the corresponding highest output bit. On inactive quadrants the lower part of that prefix is the all-zero or all-one endpoint, according to their position before or after \(d\) in the collapsed triple. Every output in the exceptional half has a singleton raw \(j\)-bit prefix, all lying in quadrant \(e\). The active hyperplane for row \(j\) must include all of them. Hence its defining affine equation has zero coefficients on \(x_3,\ldots,x_j\), and selects exactly two quadrants. The second must be \(d\): choosing either inactive quadrant would place at least two selected prefixes in one fiber. Consequently row \(j\) also copies its extra bit on the active pair, and its inactive value is zero or one according to which side of \(d\) the quadrant occupies. This closes the induction.

In particular, introducing more active rows below a mixed sticky top cannot introduce new independent clock-controlled guards. The guard is fixed by the single affine mode and the two highest input bits.

## Exact active and inactive dynamics

An active letter shifts the payload below the indicated guard, appending the last output bit. The allowed guard and active order are as follows:

| Slope \((\lambda,\mu)\) | Active condition | Active update before appending the last bit |
| --- | --- | --- |
| \((1,0)\) | \(B=1-m(t)\) | Shift the whole register by dropping \(B\) |
| \((0,1)\) | \(G=1-m(t)\) | Preserve \(B\) and shift the lower register by dropping \(G\) |
| \((1,1)\) | \(B=G\) | Preserve \(B\) and shift the lower register by dropping \(G\) |

For example, under the \(B\)-guard, in the OR case active \(B=0\) means \(B'=G\), and in the AND case active \(B=1\) also means \(B'=G\). Under the \(G\)-guard the active \(G\) value similarly makes \(B'=B\). Under equality both AND and OR preserve the common value \(B=G\). In each case the remaining high rows are the copied tail established above.

Writing \(x\) for the raw bit immediately below any of these active output rows, their respective formulas are
\[
Bx+m(B+x),\qquad G(x+B)+m(x+B)+B,\qquad
(1+B+G)x+(1+m)(B+G).
\]
These are joint quadratics, so all three high-prefix types are realizable, for example with a constant last row.

An inactive quadrant produces one of two high-prefix endpoints in its collapsed half, and the last output bit may be either zero or one. Thus at each time all inactive inputs have at most four possible next states. For an interval of \(s\) steps, a trajectory that stays active throughout has at most two possible initial states. In the \(B\)-guard case each initial bit reaches the first position and is prescribed by the mode when it does. In the other cases the preserved high bit has two choices and all remaining initial bits reach the second position and are prescribed there. Every other trajectory has a first inactive step and then one of at most four states. There are at most \(s\) choices for that step, giving a product image size at most \(4s+2\).

One can also list this image in polynomial time for any specified \(s\)-letter interval. The at most two fully active starting candidates are explicit from the mode values. Simulate them and also simulate the suffixes from the endpoint candidates following each possible first inactive step. This produces a polynomial-size superset. Test each candidate by ordered binary search on the complete \(s\)-letter product, whose value at one supplied state takes only \(s\) decoder calls.

## A polynomial algorithm for equality guard

For the third guard, under OR the exceptional quadrant is \(00\) and the other active quadrant is \(11\), at the end of the collapsed triple. Inactive inputs produce the high prefix \((1,0,\ldots,0)\). Under AND the exceptional quadrant is \(11\) and the other active quadrant is \(00\), at the beginning of the collapsed triple. Inactive inputs produce \((0,1,\ldots,1)\). Thus any inactive step writes \(B'=m(t)\), \(G'=1-m(t)\), and only inactive steps follow, regardless of later modes.

Before inactivity, \(B\) is fixed and the lower shift register must have first bit equal to \(B\). Simulate at most its length \(s-1\) to flush the initial contents, or stop if an inactive step occurs. If the register is not then all \(B\), some mismatched bit reaches its first position in at most \(s-1\) more steps. Otherwise the whole state stays fixed until the last output bit at this fixed raw state differs from \(B\). That last bit is quadratic in the clock. Find its first different value by bounded-degree zero testing on dyadic clock blocks and binary search. Once it appears, at most \(s-1\) explicit steps reach inactivity. These searches can stop at the queried suffix endpoint.

After the first inactive step, the entire state except its last bit is given by the preceding mode. For each later clock address the last-bit update is an ordered map on one bit, hence identity or constant. Find the last constant update, if any, by testing equality of the two last-bit outputs at the known common high prefix. The two tests have degree at most two on each borrow case for \(t-1\), since the high prefix is affine in \(m(t-1)\). Splitting by trailing zero count gives only linearly many carry cases, and dyadic interval testing finds the last event. Its value determines the terminal last bit. If there is no constant event, keep the last bit from the first inactive step.

If the first inactive *row* is before the physical bottom, retain the prefix ending at that row. By the one-extra-bit dependence bound all earlier rows read only this prefix, and by inactivity the endpoint row does too. The retained prefix is an ordered square decoder with the same active ladder up to its last row, so the same product and trajectory conclusions apply to that prefix. The arbitrary lower rows need not have been evaluated for the latter assertion.

If the first inactive row is row 2, the autonomous prefix has two bits and the separate [four-state joint-quadratic compiler](quadratic-four-state-cut.md) applies.

This is an obstruction to treating a full descending ladder under a mixed sticky flag as independently controlled predicate gates. The other two guard types still allow repeated inactive episodes. The polynomial bound on the rank of short windows does not give a polynomial evaluator for their exponentially long products. [Adjacent influence bound](binary-degree-product-loss.md) · [Earlier four-bit sticky restriction](quadratic-sticky-barrier.md)

## Deep feedback slopes cannot be clock-selected

Write \(z\) for the raw tail after \(B,G\), and \(h_t(B,G,z)\) for the last output bit. In the \(B\)-guard type both inactive quadrants have the same upper endpoint at a given time. Restricted to their union, \(h_t\) is a single nondecreasing Boolean threshold. A nonzero pure tail monomial \(z_i z_j\) would persist after every setting of \(B,G\), and hence force variation of \(h_t\) in both inactive quadrants. That contradicts the single threshold, which can vary in at most one of them. Thus \(h_t\) has no pure tail quadratic part. On either inactive quadrant it is affine in \(z\) and nondecreasing, so it can read only the highest tail bit.

For every deeper tail bit \(z_i\), its derivative has the form
\[
D_i(B,G,t)=\alpha_i B+\beta_i G+\delta_i(t),
\]
with fixed \(\alpha_i,\beta_i\). This derivative must vanish for inactive \(B=m(t)\) and both \(G\) values. Thus \(\beta_i=0\) and \(\delta_i(t)=\alpha_i m(t)\) throughout the valid clock interval. On an active quadrant \(B=1-m(t)\), it is the constant \(\alpha_i\), independent of the clock.

For the \(G\)-guard type the two inactive quadrants may have distinct upper endpoints, but each separately restricts \(h_t\) to a nondecreasing Boolean threshold on the tail. A quadratic Boolean threshold can use only the two highest tail variables by the rectangular dependence bound. All pure quadratic tail terms involving a deeper bit therefore vanish, since those terms would survive restriction to an inactive quadrant. The derivative of any deeper tail bit is again affine in \(B,G,t\). It vanishes on inactive \(G=m(t)\) for both \(B\) values, giving constant \(\beta_i\) on all active quadrants.

For the equality guard the two inactive quadrants have one common upper endpoint, so again no pure tail quadratic terms remain. For any bit below the highest tail bit, vanishing on both \((B,G)=01,10\) gives \(\alpha_i=\beta_i=\delta_i(t)\) on all valid times. Thus on the active quadrants \(B=G\) the derivative is also constant. In all three cases a putative verifier cannot route arbitrarily many independent affine clock controls to the deep recurrent coefficients of the active register. Only the first one or two tail bits can retain clock-dependent coefficients. On an uninterrupted active shift these leading bits are themselves prescribed by the nearby future mode constraints.

Lean checks the guard formulas, permanent inactivity after an equality-guard reset, and constancy of the deep active derivatives under the inactive-zero conditions. The propagation argument, short-product rank bound and clock algorithm are written proofs. [Lean](MixedStickyGuard.lean) · [Axiom audit](mixed-sticky-guard-audit.log)
