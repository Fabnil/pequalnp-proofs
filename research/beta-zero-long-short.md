# Long and short clock runs in the active fresh-low overwrite case

Use the size-two quotient case with \(\beta=0\) of the active fresh-low structure. The invariant upper bits are held fixed for the query. The remaining state is \((c,w)\) in numerical order, where \(c\) is a control bit and \(w\) is an \(s\)-bit register with top bit \(b\). Put \(W=2^s\) and \(M=W-1\). At each forward step, if \(b=B(t)\) then \(c\) is preserved and \(w\) shifts left, appending the old fresh bit. Otherwise \(c\gets1-B(t)\) and \(w\gets cM\), using the old \(c\). The bit \(B\) is affine in the clock, and the next fresh bit is \(\tau(t)\), quadratic in the clock. [Active fresh-low structure](active-fresh-low-structure.md)

There is a polynomial-time suffix evaluator at exponential width and horizon if \(B\) is constant. If the least significant time bit used by \(B\) has weight \(K\), there is also a polynomial-time evaluator in either range \(K\ge16(s+2)\) or \(2K<s\). These are sufficient conditions on the actual clock after fixing the invariant upper state. The intermediate scale is separate.

## One shared threshold and two absorbing endpoints

Reverse a numerical threshold \(z\) on \((c,w)\). Thresholds zero and \(2W\) are absorbing, for the universal and empty predicate respectively. At an interior threshold \(z=CW+Z\), \(0<Z<W\), the raw pullback is
\[
 K_{\mathrm{inv}}(z)=CW+\frac W2 B+\left\lfloor\frac{Z+1-a}{2}\right\rfloor ,
\]
where \(a\) is the old fresh bit at the forward letter. In fact the active half of the \(C\)-block outputs the ordered values \(CW+2v+a\). At either side of that half, the inactive outputs are bounded by the corresponding endpoints. If the formula reaches the end of the active half, its numerical boundary is the first later input or the endpoint convention. At the shared threshold \(z=W\), inspection of the first input with output control bit one gives
\[
 K_{\mathrm{inv}}(W)=BW+W/2.
\]

Thus we can follow the rounded lower-threshold recurrence while \(C\) remains fixed. Reaching lower endpoint zero or \(W\) absorbs globally if its sign equals \(C\). The opposite endpoint gives the shared threshold \(W\). One further step at the shared threshold renews the process with control \(C=B\) and lower threshold \(W/2\).

For a constant-\(B\) interval write \(D\) for distance of the lower threshold to the \(B\)-endpoint. Its lower recurrence is
\[
 D'=\left\lfloor(D+\mathbf 1[a=B])/2\right\rfloor .
\]
So at most \(s\) steps are needed to reach distance at most one, unless the endpoint already occurs. At distance one, exactly a fresh-bit mismatch reaches the endpoint. A constant-\(B\) interval permits at most one renewal before absorption: after a renewal its control matches \(B\). Simulate the first \(s\) steps of each such phase and use small-support interval search for a mismatch thereafter. If the suffix includes the supplied first forward fresh bit, treat that backward step directly; all other old fresh values use \(\tau(t-1)\). This constant-run procedure handles either truncated end of a word, even if the truncated interval is exponentially long.

## Long aligned halves

When \(B\) is nonconstant, it is constant on every aligned half \([uK,(u+1)K)\), and its value on that half is affine in \(u\). Call the half good if the ordinary clock polynomial \(\tau(t)\) equals its \(B\) on the entire half. In a good half the old fresh bit matches at every backward step except possibly its last one, at \(t=uK\). That step uses \(\tau(uK-1)\), the value from the next half in backward order, or the supplied input if it is the first forward letter.

A bad full half forces absorption within that half when \(K\ge16(s+2)\). On the full half a nonzero quadratic discrepancy has at least \(K/4\) nonzero values. The delayed comparison loses at most one of those addresses. Therefore there are two mismatches after the first \(s+1\) backward steps and separated by at least \(s+1\) steps. If no renewal has yet occurred at the first of these mismatches, the lower distance is at most one, or the threshold is already shared. This mismatch absorbs or gives a shared threshold. After the renewal, at most \(s\) further steps suffice to warm up toward the endpoint, which now has the same sign as the control. The second mismatch then absorbs unless it has happened already. If there was a renewal before either selected mismatch, the control already has the correct sign and the same warm-up bound applies. The earliest absorption, not just its existence, is computed by the constant-run evaluator.

For a good full half with the assumed length, the initial \(K-1\) matching slots leave the lower distance one. They preserve the control except when starting at the shared threshold, in which case the first step sets the control to \(B\). Across two successive good halves, the lowest slot of the earlier processed half mismatches exactly when their \(B\)'s differ. If that mismatch does not absorb, the shared-threshold renewal at the first step of the next half sets the control to the new \(B\). The next flip between two good halves then absorbs. Thus only the first two flips between good halves need to be located.

The first bad full half in backward order is computable without enumerating the halves. On its lower address cube, compute the restricted coefficients of \(\tau-B\) in the low address bits. There are polynomially many coefficients, and each is a bounded-degree polynomial in the high index \(u\). The half is bad if any coefficient is nonzero. Small-support interval tests and binary search find the first such \(u\). The good halves before it are processed by finding the first two changes of their affine-in-\(u\) value of \(B\). When leaving the good stretch, handle its final boundary slot using the actual delayed value, since the next half may be bad or may only be present partially. Evaluate the end partial halves and the first bad full half using the constant-run procedure. This yields either the first absorbing value or the final nonabsorbed threshold with polynomial effort.

## Short runs cannot renew twice

In each pair of aligned halves the two values of \(B\) are opposite. Its maximal runs therefore have length at most \(2K\), including when the word is truncated. Suppose \(2K<s\).

Before any renewal, the first lower endpoint is found by the rounded inverse evaluator for the identity-quotient case. It determines whether to return an absorbing predicate or to start a renewal at the next step. Once renewed at midpoint, no lower endpoint can occur within the next \(s-1\) ordinary steps: even repeatedly rounding distance down toward either endpoint leaves its value positive. After at least \(s\) ordinary steps, the lower threshold is \(C_j+\gamma_j\), where \(C_j\) is the word of the last \(s\) values of \(B\) and \(\gamma_j\in\{0,1\}\) is the rounded-division carry. A zero threshold would require all \(s\) recent \(B\)'s to be zero, and a threshold \(W\) would require all of them to be one. Both are excluded by the run-length bound. The post-renewal inverse therefore continues without any further endpoint. Its final threshold is computed by the same identity-quotient evaluator. [Rounded inverse and absorption search](identity-shift-rounded-inverse.md)

Each algorithm answers the original threshold query. Binary search recovers the suffix state, hence also the suffix-safe cut. The proof is textual.
