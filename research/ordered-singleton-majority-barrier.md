# Shared majority with one start needs large states or many local reads

Let there be \(R\ge3\) independent raw rows with \(B\) bits each, \(B\) even. For every assignment to the raw bits, suppose the same binary clock and the same state bound \(N\) describe a safe word over the full saturating shifts on \([0,N]\). The starting set has one state and the forbidden set is the terminal top state. A deterministic procedure evaluates each letter using at most \(d\) adaptive raw-bit reads. Each row has a fixed layer and state address, independent of the raw bits. The designated bit must be forced in every coherent cut, with value one precisely for a strict majority of ones in its row.

Then either \(d^2+1>B/2\), or, for \(\Delta=\lfloor(B/2-1)/d^2\rfloor\),
\[
N\ \ge\ \max(20/19,\Delta/16)^{R-2}.
\]
The case \(d=0\) is impossible. For \(R=2^n\), \(B=2^q\) and \(q\) growing faster than \(\log(n+q)\), polynomially many local reads require \(\Omega(Rq)\) state-address bits. The conclusion also holds when the singleton starting state is chosen using the raw data. It concerns compilers acting on independent raw bits with fixed probes.

## A positive clearance that decreases along the singleton trajectory

Order the designated probes by time. Fix the first row to have a negative answer, leaving the other \(R-1\) rows independent. For every raw table, its first probe must reach the forbidden top through its suffix. Therefore every later probe is at or after the first layer with nonempty forbidden preimage. For each such layer \(t\), the forbidden preimage is the upper interval with lower endpoint \(N-P_T+P_t\), where \(P_t\) is the signed sum through layer \(t\). In particular \(P_T\) is the largest signed sum on every one of these suffixes. [Suffix threshold and cutoff](ordered-shift-shared-cut.md)

Write \(x_t\) for the actual singleton trajectory and \(y_t=x_t-P_t\) for its translated position. Safety gives \(y_t<N-P_T\). The translated upper clipping boundary at these layers is at least \(N-P_T\), so it cannot be active on the actual trajectory. Each update just takes the maximum of the old translated position and the new lower boundary. Thus \(y_t\) is nondecreasing on this interval. [Lean lower-record law](OrderedSingletonRecords.lean)

At a probe \((t_i,a_i)\) define the clearance
\[
g_i=N-P_T+P_{t_i}-a_i.
\]
Forced zero implies \(g_i\le0\). Forced one requires reachability from the singleton, since the reachable-state cut assigns zero to any unreachable state. It therefore gives \(a_i=x_{t_i}\), and \(g_i=N-P_T-y_{t_i}\) lies in \([1,N]\). If two probes are positive and \(i<j\), then \(g_i\ge g_j\).

At each fixed letter address a depth-\(d\) deterministic bit-query tree has a multilinear polynomial of degree at most \(d\) for the sign. Expand the indicator of every leaf as the product of its queried bit literals and sum with the leaf's sign. Summing these polynomials over any fixed clock prefix preserves the degree bound. Thus each \(g_i\) is a polynomial of degree at most \(d\) in the raw bits. The number of time slots has no effect on this degree bound.

## Two indistinguishable mixtures of weights

Assume \(1\le d\) and \(d^2+1\le B/2\). Denote the tied count \(B/2\) by \(c\), and let \(s_j=c+1+\Delta j^2\) for \(0\le j\le d\). All the \(s_j\) are valid strict-majority counts. After rescaling, the nodes have coordinates \(j^2\) and the evaluation point \(c\) has coordinate \(-1/\Delta\). For every polynomial \(p\) of degree at most \(d\), interpolation gives
\[
p(c)=\sum_{j=0}^d\lambda_j p(s_j).
\]
At \(j=0\),
\[
\lambda_0=\prod_{k=1}^d(1+1/(\Delta k^2))\le4.
\]
The bound follows from \(1+1/k^2\le k^2/(k^2-1)\) for \(k\ge2\), whose product telescopes. For \(j\ge1\),
\[
|\lambda_j|
=\frac{1}{\Delta j^2}\prod_{\substack{1\le k\le d\\k\ne j}}(1+1/(\Delta k^2))
  \frac{2(d!)^2}{(d-j)!(d+j)!}
\le\frac{8}{\Delta j^2}.
\]
The factorial ratio comes from factoring each \(|j^2-k^2|\) into \(|j-k|(j+k)\) in the interpolation denominator. It is at most one before the leading factor of two, by comparing the \(j\) factors above \(d\) with the \(j\) factors at or below \(d\). Since \(\sum_{j\ge1}j^{-2}\le2\), the total absolute weight is at most 20 and the total negative weight is at most \(16/\Delta\). The weights sum to one, and \(\lambda_1<0\) for \(d\ge1\).

Let \(A>1\) be the total positive weight. Define \(\mu^+\) to use the positive weights normalized by \(A\) and \(\nu^+\) to use the negative weights in absolute value normalized by \(A-1\). Rearrange the interpolation identity. The distribution \(\mu^+\) and the mixture
\[
\nu=\delta\,\delta_c+(1-\delta)\nu^+,\qquad \delta=1/A\ge1/20,
\]
have identical expectations for every polynomial of degree at most \(d\) in the row weight, with \(1-\delta=(A-1)/A\le16/\Delta\). They induce raw-bit distributions by choosing the row uniformly among strings of the sampled weight. Every multilinear monomial of degree \(k\le d\) then has conditional expectation \((s)_k/(B)_k\), a polynomial of degree \(k\) in the weight \(s\). Therefore the induced distributions have the same expectations for all row polynomials of degree at most \(d\). Both \(\mu^+\) and \(\nu^+\) are supported entirely on positive rows, and \(\delta_c\) is negative.

## Telescoping over independent rows

Give all remaining rows positive distributions, initially \(\nu^+\). When processing row \(i\), keep the distributions of the other rows the same, with earlier rows already using \(\mu^+\). Average the degree-\(d\) polynomial \(g_i\) with respect to that product distribution. By moment matching in row \(i\) and by \(g_i\le0\) when it is tied,
\[
\mathbb E_{\mu_i^+}g_i
=\mathbb E_{\nu_i}g_i
\le (1-\delta)\mathbb E_{\nu_i^+}g_i.
\]
Under \(\mu_i^+\), the next row and the current row are both positive, so \(g_i\ge g_{i+1}\). Thus replacing row \(i\) by \(\mu^+\) and advancing from \(g_i\) to \(g_{i+1}\) decreases the expectation by a factor at most \(1-\delta\). Iterate through the first \(R-2\) remaining rows. The first expectation is at most \(N\), and the last is at least 1. This proves the bound. If \(d=0\), the clearances are constants and cannot change sign when one of the remaining rows changes answer.

The same argument permits a common deterministic preprocessing step reading at most \(k\) raw bits before fixing the clock, state bound and ordered probe addresses. Fix one preprocessing path, discard the at most \(k\) rows it touched, and keep those rows fixed. Every assignment to the untouched rows follows that same path. Applying the argument there replaces \(R\) by \(R-k\) when \(R-k\ge3\).

Probe addresses can themselves use bounded direct access to the raw bits. After freezing the common setup branch and discarding its touched rows, run every remaining address decoder on the all-zero completion, then freeze the cells read by these decoders to zero. If each decoder reads at most \(b\) cells, the total number of additional frozen cells is at most \(b(R-k)\). There are at least \(\lfloor(R-k)/2\rfloor\) rows with at most \(2b\) frozen cells. Retain these rows and fix the other rows. The addresses are now fixed, and each retained row still has at least \(B-2b\) free bits. Its tie count is still \(B/2\). Use the same moment distributions when \(d^2+2b+1\le B/2\), with \(\Delta=\lfloor(B/2-2b-1)/d^2\rfloor\), sampling uniformly over the free cells at the selected weight. The hypergeometric expectation of each monomial is still a polynomial of the same degree in the weight. This gives the width bound with \(R\) replaced by \(\lfloor(R-k)/2\rfloor\) if at least three rows are retained.

## One read per letter also forces a long clock

For the fixed-probe model with \(d=1\) and even \(B\ge4\), the horizon satisfies \(T\ge\binom{B}{B/2+1}\). This requires \(\Omega(B)\) clock bits even for three rows. To prove it, fix the earliest row negative as above and write \(c=B/2\). The remaining \(g_i\) are integer-affine functions. Let \(W_i\) be the sum of the absolute coefficients of bits in other rows. Every coefficient \(\beta\) of its own row satisfies \(\beta\ge W_i+1\). Fix a tied row with that bit zero and choose the other rows to maximize \(g_i\). Then set the bit to one and choose the other rows to minimize \(g_i\). The two values differ by \(\beta-W_i\), and they are at most zero and at least one, respectively.

Choose two remaining rows \(f,j\) in chronological order. Fix the other rows and put all ones in \(f\). For every configuration \(Y\) of weight \(c+1\) in \(j\), compare \(g_f-g_j\) with its value when \(f\) is any configuration of weight \(c+1\) and \(j\) is all ones. Both rows are positive in the comparison, so \(g_f-g_j\ge0\) there. Moving to the initial table adds \(c-1\) bits in \(f\) and removes \(c-1\) in \(j\). The own-row terms increase \(g_f-g_j\) by at least \((c-1)(W_f+W_j+2)\), and the cross-row terms can decrease it by at most \(W_f+W_j\). As \(c\ge2\), \(g_f>g_j\) for every \(Y\). This requires \(y_{t_f}<y_{t_j}\), so in particular their probe times cannot coincide.

Every such \(Y\) needs a new record \(-P_u=y_{t_j}=a_j-P_{t_j}\) at some \(t_f<u\le t_j\). With the other rows fixed, \(P_{t_j}-P_u-a_j\) is affine in row \(j\). It is nonpositive on its whole Boolean cube, since \(-P_u\le y_{t_j}\le a_j-P_{t_j}\). On negative rows it is strictly negative by safety and the backward threshold. The zeros of a nonpositive affine function, when they exist, are the vertices maximizing it. They form a face of the cube, obtained by fixing every bit with nonzero coefficient. A face consisting of positive rows must fix at least \(c+1\) ones. It therefore contains at most one row of weight exactly \(c+1\). Each record time witnesses at most one such row, proving the horizon bound. With two reads per letter, \(O(R\log B)\) clock and state bits suffice. [Geometric construction](ordered-singleton-geometric-majority.md)

This lower bound separates the constructive singleton and interval-start models under local black-box access. The interval-start construction uses a constant number of reads per letter and a polynomial-length address; one start on the same type of shared graph incurs the bound above. The lower bound also applies under a final-rank-two promise, since it holds for every safely aligned word in the model. The algebraic comparison with ordinary nonuniform circuits is independent: the shared singleton construction of arbitrary exact-counting languages already yields the same \(\mathsf{PP}\subseteq\mathsf{P/poly}\) criterion for a polynomial cut-size bound.

Lean verifies the singleton lower-record recurrence and the numerical implication from the expectation recurrence to the width bound. The signed-degree bound, moment interpolation and application to the row distributions are written proofs. [Lean](OrderedSingletonRecords.lean) · [Axiom audit](ordered-singleton-records-audit.log)
