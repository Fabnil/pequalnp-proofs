# Bounded-span substitution and the cost of quantified Gray words

A signed word uses letters in \(\{-1,0,1\}\), interpreted as the saturated down shift, identity and saturated up shift. Write its prefix heights as the ordinary signed sums before saturation. A bit word has all heights in \(\{0,1\}\) and signed total equal to the desired bit. Each public slot is evaluated from an independent raw Boolean array by a decision tree of depth at most \(d\) that chooses the whole letter. The slot sequence and any shared advice are fixed across the promised arrays.

Bit words admit Boolean composition at the same span. The address size and locality can nevertheless be exponential in the number of source quantifier bits. Even on singleton or empty rows, an exact bit word for the all-rows-nonempty predicate requires
\[
d\ge m,\qquad T\,2^{m-1}\binom d m\ge B^m
\]
for \(m\) rows of \(B\) columns and \(T\) slots. With a fixed balanced dyadic bucket partition, the stronger bound below matches the order of both costs for the direct composition of the bucketed Gray words.

## Boolean composition inside one band

Let outer word \(A\) and inner word \(B\) have terminal bits \(a,b\), and write \(p_i,q_j\) for their signed heights. For an outer up step, emit \(B\) in forward order. For an outer down step, emit \(B\) in reverse order with all signs negated. For an outer identity, emit a block of identities of the same length. At the start of outer block \(i\), the new height is \(p_{i-1}b\), and after the block it is \(p_i b\). On an up step \(p_{i-1}=0\), so the intermediate height at position \(j\) is \(q_j\). On a down step \(p_{i-1}=1\), so the intermediate height is \(b+(q_{|B|-j}-b)=q_{|B|-j}\). Thus all heights stay in \(\{0,1\}\), and the new terminal bit is \(ab\). The decoder obtains the orientation by evaluating the addressed outer letter, with no test of the inner terminal bit. To complement a word, prepend an up step and negate all signs of the original word in their original order. The heights are \(1-q_j\) and the terminal bit is \(1-b\). OR follows by De Morgan.

The reversal matters even when the inner bit is false. With \(A=+,-,+\) and \(B=+,-\), multiplying signs while leaving the inner order unchanged yields heights \(0,1,0,-1,0,1,0\), of span two. Substitution by the reversed, negated \(B\) on the down step stays in the original band. The finite band, start height and end height identities are checked in Lean. [Lean](GraySubstitutionCore.lean) · [Axiom audit](gray-substitution-core-audit.log)

The product length is \(|A|\,|B|\), and a decoder evaluation makes at most \(d_A+d_B\) raw queries. The bit-word construction can be put in the usual four-state reset block by following it with its reverse-negated word and using a final up shift after all blocks. The two tracks starting at 1 and 2 follow the signed heights exactly and return to 1 and 2 at every block end. At the forward midpoint with signed total one, the actual lower track reaches probe state 2. With signed total zero, the probe is on the upper track and finishes at forbidden state 3. The actual start always finishes at 2, and the full product has rank three. This uses the same two-track forcing calculation as the [shared Gray clock](shared-gray-shift-cuts.md).

## Counting the possible high-degree coefficients of one slot

For a set \(S\) of \(K\ge1\) raw coordinates and any real function \(f\) of the raw bits, write
\[
\Delta_S f=\sum_{U\subseteq S}(-1)^{K-|U|}f(\mathbf 1_U),
\]
where every coordinate outside \(S\) is zero. This is the coefficient of the full monomial on the restricted Boolean cube, and it is additive in \(f\). If \(f\) is computed by a depth-\(d\) reader and \(\Delta_S f\ne0\), some branch on that subcube must query all \(K\) members of \(S\). Indeed, on the subcube the reader's leaf expansion is a sum of constants times products of queried literals. If no branch queries all \(S\), these products have degree less than \(K\). Redundant repeated queries can be deleted from the tree.

Choose such a branch and record the \(K\) positions of those reads among the first \(d\) and the replies on the first \(K-1\) recorded positions. The answers before the last recorded read that are outside the recorded positions are zero. Simulate the reader with those replies through the last recorded query address. The queried coordinates at the marked positions recover \(S\). The last marked reply and all later replies are unnecessary. Thus one depth-\(d\) function can have \(\Delta_S f\ne0\) for at most \(2^{K-1}\binom dK\) sets of size \(K\). Lean checks recovery from the prior replies and the size of the code space. [Lean](LocalReadTranscript.lean) · [Axiom audit](local-read-transcript-audit.log)

This applies to each slot score. If the signed total is \(f=\sum_{i=1}^T s_i\) and \(\Delta_S f\ne0\) for a family \(\mathcal S\) of sets of size \(K\), then
\[
|\mathcal S|\le T\,2^{K-1}\binom dK.
\tag{1}
\]
The proof allows arbitrary repeats of a coordinate across slots and arbitrary interleaving of rows.

## Sparse promises and bucket partitions

First allow every table having at most one one per row. Restrict to one selected coordinate per row and let those \(m\) bits vary freely. On that subcube the all-rows-nonempty predicate is AND of those bits, with full coefficient one. There are \(B^m\) choices of the subcube, giving the claimed bound by (1). More generally this applies to any read-once AND/OR tree over the row-nonempty bits, because the full coefficients of the child polynomials multiply for AND and multiply with one sign change for OR. Taking binary universal address of length \(r\) and existential address of length \(q\) gives \(m=2^r\), \(B=2^q\). If \(d/m\le B^{1-\epsilon}\) for fixed \(\epsilon>0\), then \(\log T=\Omega_\epsilon(m\log B)\). A polynomial bit length for the layer address cannot be preserved when \(r\) grows linearly with the input length in this regime.

For the first-occupied-bucket cap \(c\ge1\), fix one bucket partition for the entire raw family. Let bucket \(j\) have size \(b_j\), and set \(k_j=\min(c,b_j)\) and \(K=m\sum_j k_j\). Choose independently in each row any \(k_j\) columns of bucket \(j\), and set all other raw coordinates to zero. Every assignment to these selected bits satisfies the promised cap, including every subassignment needed for the full coefficient. The full coefficient has magnitude one for an AND/OR tree over row-ORs. Equation (1) gives
\[
d\ge K,\qquad
T\,2^{K-1}\binom dK\ge\left(\prod_j\binom{b_j}{k_j}\right)^m.
\tag{2}
\]
For bucket sizes \(1,1,2,4,\dots,2^{q-1}\), where \(B=2^q\), and \(1\le c\le B^{1-\epsilon}\), one has \(K=\Theta_\epsilon(mcq)\). With \(d=O(K)\), the logarithm of the denominator from the read code is \(O(mcq)\). The numerator contributes \(\Omega_\epsilon(mcq^2)\) to the logarithm, using \(\binom bc\ge (b/c)^c\) in \(\Omega_\epsilon(q)\) of the largest buckets. The direct substitution of the bucketed Gray words has locality \(O(mcq)\) and address width \(O(mcq^2)\), so these orders are sharp at the stated locality for that bucket promise. The independent raw family excludes any assumption that the marked sets come from small verifier circuits.

## Bounded-threshold and advice variants

Suppose a single fixed threshold of a signed prefix sum in \([-H,H]\) equals the desired bit on the promise. Interpolate its indicator on those integer levels with degree at most \(2H\), then expand the powers of the signed sum. Each term is a product of at most \(2H\) slot outputs and is computable by a reader of depth at most \(2Hd\). There are at most \((T+1)^{2H}\) terms, so (1) and (2) hold with these replacements. The same argument uses \(H\) in place of \(2H\) for a common band \([0,H]\). Thus in the stated low-locality regime a constant-span reset word with a translating pair and fixed public probe still needs an exponential address width in the universal field length. The [arbitrary clipped translation bound](clipped-rank-defect-horizon.md) treats readouts that can depend on intermediate extrema.

Any advice fixed over the raw family is already part of the public slot decoder. For a list of \(A\) alternative decoders on the singleton-row promise, a separate advice string may be selected per table if every decoder's signed score vanishes when a row is empty and at least one decoder has nonzero score on each positive table. At each positive singleton table the proper subsets have empty rows, so the full transversal difference of any successful decoder is exactly its nonzero score. Applying (1) over the list gives \(A T 2^{m-1}\binom dm\ge B^m\). The soundness restriction is needed for this list statement, since with input-dependent unrestricted advice one bit can simply specify the desired output at a single probe.

## Bounded error with a common random seed

Suppose a seed is drawn independently of the table. Every seed gives a signed total in \(\{0,1\}\) on the singleton-or-empty promise, and for each table the total is correct with probability at least \(2/3\). Set \(k=\lceil\sqrt{m/24}\rceil\). Then
\[
\frac15\le T\sum_{r=k}^{\min(d,m)}\frac{2^{r-1}\binom dr}{B^r}.
\tag{3}
\]
In particular \(d\ge k\) and, for \(d/k\le B^{1-\epsilon}\) and sufficiently large \(B\), one still needs \(\log T=\Omega_\epsilon(\sqrt m\log B)\). The size of the support of the seed distribution is unrestricted.

To prove this, fix a transversal \(J\) of all rows. For each seed let \(P_J(j)\) be its mean bit value on weight-\(j\) inputs of the Boolean subcube on \(J\). This is a univariate polynomial of degree at most the degree of that seed's restriction, as the mean of a degree-\(u\) monomial is \(\binom ju/\binom mu\). Pointwise correctness gives \(\mathbb E[P_J(m)-P_J(m-1)]\ge 1/3\). For a restriction of degree \(D<k\), write \(M\) for the continuous norm of \(P_J\) on \([0,m]\). The Markov derivative bound is \(2D^2M/m\), and the nearest grid point gives \(M\le1+D^2M/m\). Thus \(M\le2\) and \(P_J(m)-P_J(m-1)\le1/6\) in this case. The gap is at most one for every seed, so at least one fifth of the seed probability gives a restriction of degree at least \(k\). [Markov inequality as used in the earlier rank bound](rank-defect-horizon.md)

A degree-\(r\) monomial using one coordinate in each of \(r\) distinct rows lies in \(B^{m-r}\) full transversals. Each seed has at most \(T2^{r-1}\binom dr\) nonzero coefficients of that kind. For a uniformly chosen full transversal, summing these coverage probabilities and then averaging over the seeds gives (3). If \(d/k\le B^{1-\epsilon}\), the sum is at most \((2\mathrm e d/(kB))^k\) when \(B\) is large enough. The interpolation replacements for bounded thresholds apply to (3) as well.

These bounds charge the horizon and raw query complexity of compiling a specified predicate into a signed total or a threshold of a bounded signed sum. The [rank-loss advice bound for witness recovery](rank-advice-witness-obstruction.md) covers arbitrary adaptive cut probes.
