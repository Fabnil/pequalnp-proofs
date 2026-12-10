# One fresh high bit can generate an exponential inverse orbit

Consider a persistent \(s\)-bit register \(y\), \(s\ge2\), and one high fresh bit \(a\), with letters
\[
(a,y)\longmapsto(\tau(t),\Phi(a,y)).
\]
This is the critical case of the rectangular projection argument at joint degree two. There is a fixed ordered quadratic \(\Phi\) whose inverse threshold dynamics realizes any affine feedback shift register on \(s-1\) bits. In particular an inverse orbit can have period \(2^{s-1}-1\). Nonetheless, for this entire feedback subclass and bounded-degree Boolean clock \(\tau\), every suffix trajectory can be evaluated in polynomial time even at exponential width. The argument compares expected and actual clock streams without eagerly walking the inverse orbit.

## A two-bit threshold cell

Write the raw \(s+1\) input bits as \((p,u,v)\), where \(p\) is the high \(s-1\) bits, including \(a\). For an affine Boolean function \(\ell(p)\) set
\[
\Phi(p,u,v)=\bigl(p,\ uv+\ell(p)(u+v)\bigr)
\]
over \(\mathbb F_2\). The last output bit is AND if \(\ell=0\), and OR if \(\ell=1\). Thus \(\Phi\) is ordered on its whole raw domain and has degree at most two.

Write \(N=2^s\). The first raw input whose output reaches the odd threshold \(z=2m+1\) is \(4m+1\) when \(\ell(m)=1\), and \(4m+3\) otherwise. The highest raw bit of this endpoint is the highest bit of \(m\); denote it by \(e(m)\). If the actual high bit matches \(e(m)\), pullback replaces \(z\) with the odd threshold
\[
\bigl(4m+1+2(1+\ell(m))\bigr)\bmod N,
\]
where \(1+\ell(m)\) denotes the Boolean complement, interpreted as zero or one in the integer expression. Its new payload is
\[
H(m)=\bigl(2m+(1+\ell(m))\bigr)\bmod 2^{s-1}.
\]
If the actual high bit is larger than \(e(m)\), the pullback is the whole persistent chain. If it is smaller, the pullback is empty. This follows by comparing the entire selected raw half-chain to the first raw input above threshold.

The payload map \(H\) shifts left and appends an arbitrary affine feedback bit. Its affine recurrence can be represented by an \((s-1)\)-bit state, or linearly by adjoining one constant coordinate. Using the feedback coefficients of a primitive degree-\((s-1)\) polynomial over \(\mathbb F_2\), the recurrence is conjugate to multiplication by its primitive root. Every nonzero payload then has exact period \(2^{s-1}-1\). This shows exponential inverse dynamics for any supplied primitive polynomial, with existence at each width from finite fields. It makes no claim about generating a primitive polynomial in deterministic polynomial time from the width alone.

Even thresholds are simpler. The first raw input reaching \(z=2m>0\) is \(4m=2z\), independent of feedback. On a matching high bit, the new threshold is \(2z\bmod N\). Consecutive matches shift out all its nonzero bits within \(s\) steps, ending at threshold zero, and any earlier mismatch immediately gives a constant pullback.

## Find the first mismatch in polynomial time

Suppose \(\tau\) has degree at most a fixed \(D\) in the binary address bits. For an odd threshold with payload \(m_0\), the expected high bit after \(j\) matched inverse steps is a linear functional of \(H^j(m_0)\) in the homogeneous coordinates. The actual high bit comes from a previous forward address. For transitions through a suffix ending at layer \(T\), this is \(\tau(C-j)\) with \(C=T-2\), except for the first forward transition whose high bit is supplied as part of the query state. Check that exceptional bit directly if the pullback reaches it. Address arithmetic is ordinary nonnegative integer arithmetic over the interval where \(\tau(C-j)\) is needed.

On a binary-prefix block of backward offsets \(j\), the discrepancy between these two bits is a linear readout of a polynomial-dimensional product of bit-dependent matrices. For the expected bit, use the matrices \(I\) and \(H^{2^i}\) in homogeneous form when reading position \(i\) of \(j\). For the actual bit, start every monomial feature of degree at most \(D\) at one. At clock position \(i\), multiply each feature containing \(i\) by the corresponding bit of \(C-j\). Compute that bit while scanning \(j\) from lowest to highest, carrying the single borrow of subtraction from the fixed \(C\). Two copies of the feature vector, indexed by the borrow, turn this into a linear update with a known matrix for each value of the next bit of \(j\). At the end take the coefficient-weighted sum of the features for \(\tau\). Direct summation with the expected-bit representation gives the discrepancy functional. If \(\tau\) is supplied as a polynomial-time evaluator with a bounded-degree promise, its coefficients can first be recovered from evaluations on supports of weight at most \(D\).

Given fixed prefix bits and all choices for the other bits, maintain the span of reachable vectors. At a fixed bit apply its one matrix. At a free bit take the span of the two matrix images. Ordinary linear algebra suffices because the discrepancy is identically zero exactly when the final functional vanishes on that span. Every interval is a union of a polynomial number of binary-prefix blocks. Prefix queries and binary search therefore find the first mismatch, if any, in polynomial time. Its sign gives the constant pullback. If there is no mismatch, compute the final inverse payload by matrix powering and compare the resulting threshold to the queried persistent state.

This evaluates every terminal threshold in polynomial time. Binary search among threshold values recovers the exact persistent output, and the last fresh high bit is read from \(\tau\). Arbitrary polynomial-time terminal predicates therefore give uniform polynomial-time suffix-safe cuts for safe graphs in this feedback subclass. Exponential period alone is not a computational obstruction. The method uses the affine feedback recurrence and does not apply to arbitrary ordered quadratic \(\Phi\).

Lean checks the local two-bit threshold identity. The orbit description, finite field period and weighted mismatch algorithm are proved in text. [Lean](FreshHighFeedback.lean) · [Axiom audit](fresh-high-feedback-audit.log)
