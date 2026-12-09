# The read bound for arbitrary clipped translations

Allow a fixed-probe clock on an \(m\times B\) raw table to use the maps \(x\mapsto\operatorname{clip}_{[a_i,b_i]}(x+c_i)\) on \(0,\ldots,N\), with \(0\le a_i\le b_i\le N\). Each address has one depth-\(d\) adaptive decoder for its three integers. The forbidden terminal states form a public upper interval \([F,N]\). Require safety and full product rank at least two on every table. The forced label at a fixed probe distinguishes empty-row tables, in either polarity.

**Theorem.** For \(B=m^\alpha\) and \(T\le m^C\), with fixed \(\alpha,C>0\) and integer rounding of \(B\), one has \(d/B\ge 2^{-2C-o(1)}/(2e)\). Numerical magnitudes are unrestricted. For the polarity labelling no-empty tables by one, the suffix horizon can replace \(T\) regardless of prefix length.

## Translated windows

Write \(P_j=\sum_{i\le j}c_i\), with \(P_0=0\). Subtracting \(P_j\) from the state turns letter \(j\) into a clip to \(I_j=[a_j-P_j,b_j-P_j]\). Include \(I_0=[0,N]\). The product has rank at least two exactly when the intersection has at least two integer points. Overlapping clips compose to the intersection, and a singleton or empty intersection makes the map constant at the first step where it occurs. A constant prefix cannot regain rank. The nonconstant clip attains each integer point of the intersection, which lies in the initial interval. [Lean](ClippedTranslationProbe.lean) · [Axiom audit](clipped-translation-probe-audit.log)

For probe state \(a\) at layer \(t\), put \(q=a-P_t\) and \(y=F-P_T\). Let \([L_p,U_p]=\bigcap_{j\le t}I_j\) and \([L_s,U_s]=[-P_t,N-P_t]\cap\bigcap_{j>t}I_j\). Their intersection is the full window since the prefix window is contained in the state interval at \(t\). Safety at the largest start \(s_0\) gives \(\max(L_p,L_s)<y\). The reachable-set cut and the backward safe-set cut are valid. A forced-one probe is reachable from a start. A forced-zero probe reaches the forbidden interval, which is equivalent to \(q\ge y\) and \(U_s\ge y\) since \(L_s<y\).

## The comparison covers

If the probe is forced one on \(U\), the criterion is \(q<y\) or \(U_s<y\). Expand the latter into a disjunction of one strict comparison per suffix window. The initial-domain cap \(N-P_t<y\) would already imply \(q<y\). At most \(T-t+1\) sound single tests suffice, all expressed using the suffix letters since the common offset \(P_t\) cancels.

If the probe is forced zero on \(U\), a cover is \(q>U_p\) or \((q\ge y\ \text{and}\ q>s_0)\). Indeed a forced-zero probe has \(q\ge y\), \(U_s\ge y\). If also \(q\le U_p\) and \(q\le s_0\), then the translated terminal state from \(s_0\) would be at least \(q\ge y\), violating safety. Conversely, \(q>U_p\) rules out reaching the probe. So does \(q\ge y\) and \(q>s_0\), since \(L_p<y\). Each condition therefore rules out the forced-one label. Expand \(q>U_p\) as one strict comparison per prefix window, including \(I_0\). There are at most \(T+2\) certificates, with one two-test intersection. Each score is affine in the letter outputs. Lean checks the prefix equivalence. [Lean](ClippedTranslationProbe.lean)

## Unbounded magnitudes

Choose \(k=\lfloor\frac12\log_2m-2\log_2\log_2m\rfloor\). Independently retain a uniform \(k\)-subset of each row's cells, zeroing the rest. The [rowwise restriction lemma](rowwise-mask-capacity.md) bounds by \(T2^{k-1}\binom dk(k/B)^k\) the probability that any letter has a branch reading at least \(k\) retained bits. If this bound is at least one, \(\binom dk\le(ed/k)^k\) gives the stated lower bound. Otherwise one restriction prunes all relevant decoders to at most \(k-1\) live reads on every input. The original safety, rank, and forced-label promises survive.

Each numeric output on the restriction is a weighted sum of at most \(2^{k-1}\) leaf indicators, each visible to a player missing one logical column. Integerize the comparisons over the existing bank of visible indicators, preserving all signs. The harmonic Fourier overhead in the logarithm of the correlation bound is \(O(k+\log(T+2))\), regardless of the output values. Rao–Yehudayoff block discrepancy with \(w=\Omega(\log^4m)\) then rules out the polynomial-size cover. For the suffix-only polarity it suffices to restrict the suffix letters. [Weight normalization](rowwise-mask-capacity.md#a-threshold-gate-consequence-without-clock-geometry) · [Block discrepancy](ordered-clock-linear-nof.md#conditional-discrepancy-on-all-yes-inputs)
