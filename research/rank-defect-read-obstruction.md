# A rank-defect obstruction to mixed-read clocks

Let \(m,B\ge1\) and \(U(X)\) assert that none of the rows of a raw \(m\times B\) Boolean table is zero. A word uses the two saturated unit shifts on \(0,\ldots,N\), has public horizon \(T\), public nonempty starts, and a public probe \((t,a)\). Only terminal state \(N\) is forbidden. At every fixed address the letter is computed by a decision tree making at most \(d\) adaptive raw bit reads of \(X\). The tree can read across rows, and the resulting letter is applied to the whole chain. For every table the word is safe, the product has rank at least two and defect at most \(H\), and every coherent cut assigns the same label to the probe.

If that forced label is one exactly on \(U\), then \(\lceil H/2\rceil d\ge m\). If it is zero exactly on \(U\), then \(2Hd\ge m\). In the zero polarity \(Hd\ge m\) also holds whenever \(N>2H\). These inequalities hold for any horizon and decoder uniformity. For square tables at a fixed read fraction \(d=\lfloor\delta m\rfloor>0\), the one polarity requires defect at least \(2\lceil m/d\rceil-1\). The construction below achieves defect \(2\lceil m/d\rceil\) in either polarity.

## The obstruction for finite-spectrum tests

Let \(S_1,\ldots,S_J\) be real scores on raw tables of Boolean degree at most \(d\), with \(S_j\) taking at most \(H_j+1\) distinct values. Select an arbitrary subset of the spectrum of each score as its passing values. Suppose the intersection of the tests is sound for \(U\) and accepts at least one table. Then

\[
d\sum_{j=1}^J H_j\ge m.
\]

For each test interpolate its indicator on the distinct values of the corresponding score. The univariate interpolating polynomial has degree at most \(H_j\). Substitute the score and multiply the resulting indicators to obtain a polynomial for the intersection of degree at most \(d\sum_j H_j\). Fix an accepted table \(X\). Replace its cells in row \(i\) by \(z_i X_{ij}\), where \(z_i\) is a Boolean variable that either preserves or zeros that row. The substitution does not increase degree. On the \(m\)-dimensional Boolean cube of choices of \(z\), the intersection indicator is one at \(z=1^m\) and is zero everywhere else by soundness. Its unique multilinear polynomial is \(\prod_i z_i\), of degree \(m\). Equivalently, the signed sum over all erasure choices vanishes for every term omitting a row, whereas only one table contributes for the sound indicator.

The same inequality follows for a cover with any number of sound certificates satisfying the stated spectral and read bounds. Select a certificate that accepts at least one table.

Lean verifies the finite-spectrum interpolation and the degree obstruction on the cube of row erasures. It also verifies the cardinality bound for the parity class of an interval of signed heights. The application of the clipping identities and the upper construction below are given in text. [Lean](FiniteSpectrumRowErasure.lean) · [Axiom audit](finite-spectrum-row-erasure-audit.log)

For the degree obstruction alone there is a second polynomial construction that counts just the rejected score values. If \(R_j\) is the set of rejected values of score \(S_j\), use the polynomial \(\prod_j\prod_{v\in R_j}(S_j-v)\). At an accepted table all factors are nonzero, and a failed test gives a zero factor. The same row erasure argument gives \(d\sum_j |R_j|\ge m\).

## The cut certificates have small spectra

Write \(P_i\) for the signed height after \(i\) letters, with \(P_0=0\). Before the rank drops to one, the product map is

\[
x\longmapsto P_T+\operatorname{clamp}\bigl(x,-\min_i P_i,\ N-\max_i P_i\bigr).
\]

The rank-at-least-two assumption therefore makes the defect equal to \(\max_i P_i-\min_i P_i\). Apply the uniform bound \(H\) to every table. For any fixed pair \(i,j\), the difference \(P_i-P_j\) lies in \([-H,H]\). It also has parity \(i-j\bmod 2\), since each letter contributes either \(+1\) or \(-1\). The corresponding parity class in that interval contains at most \(H+1\) integers. Each letter has raw Boolean degree at most \(d\), by expanding the decision tree into its signed leaf terms. Therefore every affine function of a single such height difference has degree at most \(d\) and takes at most \(H+1\) values. [Rank-defect identity](ordered-shift-rank-defect.md)

Let \(z=P_T\), \(q=a-P_t\), \(s_0\) be the largest start, \(A=q+z-N\), and \(R=q-s_0\). In the one polarity the clipping formulas give a sound cover for \(U\) consisting of the single tests \(-A>0\) and \(P_i-z>0\) for \(t\le i<T\). In the zero polarity they give a sound cover consisting of the single tests \(q+P_i-N>0\) for \(0\le i<t\) and the residual intersection \(A\ge0,\ R>0\). Every score in these covers is a public constant plus one signed height difference, using \(P_0=0\) for \(R\). The interval and parity bound applies throughout, including to the weak test \(A\ge0\). Since \(U\) is nonempty, some certificate accepts. Interpolation gives \(Hd\ge m\) in the one polarity and \(2Hd\ge m\) in the zero polarity. [Derivation of both covers](ordered-rank-two-nof-clock.md#from-the-cover-to-the-two-clock-bounds)

In the one polarity the rejected-level argument gives a sharper bound. It suffices to keep \(P_i-z>0\) at indices of odd distance from \(T\). A positive height difference at even distance is at least two. The next layer changes that difference by one and still has a positive difference. Each retained test has at most \(\lceil H/2\rceil\) rejected values, the negative odd integers in \([-H,-1]\). If \(\alpha=N-a=0\), the other test \(-A>0\) is \(P_t-z>0\) and the same argument applies. If \(\alpha\ge1\), the test \(-A>0\) rejects precisely when \(P_T-P_t\ge\alpha\), so its rejected spectrum is one parity class in \([1,H]\) and has at most \(\lceil H/2\rceil\) values. Select any accepting test and apply the rejected-level obstruction.

At \(H=1\) the whole nonempty word alternates in sign on each input, since two equal consecutive signs would have span two. The entire word and forced label are determined by the first letter and can be computed using \(d\) raw reads. A deterministic tree for \(U\) needs \(mB\) reads in the worst case. Answer zero on each new queried position until a row's last distinct position, where the answer is one. Any uncompleted row remains consistent with being empty, while the transcript remains consistent with an all-nonempty table. Hence \(H=1\) also requires \(d\ge mB\).

## The zero polarity with a large chain

Choose any table in \(U\). Its forced-zero probe must lead to terminal state \(N\). The suffix has rank at least two, since its rank is at least that of the full product. Its upper clipping endpoint in shifted coordinates is \(N-\max_{i\ge t}(P_i-P_t)\). Reaching \(N\) at the end requires that the terminal suffix height equal this suffix maximum and that \(a\) be at least the upper clipping endpoint. Hence \(a\ge N-H\). If \(N>2H\), this places the public probe above \(H\).

For every input the lower prefix clipping endpoint is \(\ell=-\min_{i\le t}P_i\). In shifted coordinates the probe is \(q\), and

\[
q-\ell=a-(P_t-\min_{i\le t}P_i)\ge a-H>0.
\]

When \(R>0\), every start is below \(q\). Prefix clipping cannot bring any of them to \(q\), since its lower endpoint is strictly below \(q\). Thus the probe is unreachable. The canonical forward cut labels it zero, so total forcing gives the zero polarity and the table belongs to \(U\). Accordingly \(R>0\) is itself sound and may replace the residual intersection in the cover. The remaining comparisons all use one spectrum each, giving \(Hd\ge m\).

## A matching order of defect with a long horizon

For \(d\ge1\) set \(K=\max\{\lceil m/d\rceil,\lceil B/d\rceil\}\). A public entry in the nonempty catalog selects one column per row. Group its \(m\) selected cells into \(K\) groups of at most \(d\) cells, allowing empty groups. That entry passes exactly when every group consists of ones. The empty-row catalog has one entry per row. Group its \(B\) cells in the same way and pass exactly when every group consists of zeros. On every table exactly one catalog has a passing entry.

For one entry take \(K\) signed unit steps, one per group, upward on a group pass and downward on a failure. Follow the steps by their reverse with negated signs. The excursion returns to signed height zero and stays in \([-K,K]\). It reaches \(K\) if all its group tests pass. A failing group prevents the height from reaching \(K\), since there are only \(K\) steps on the outgoing leg. Every address uses at most \(d\) raw reads.

Concatenate the two catalogs on either side of the public probe and finish with \(z=K-1\) up steps. Take any \(N\ge2K+1\) and both start and probe state \(a=N-z\). The signed height at the probe is zero. The lower clipping endpoint of either window is at most \(K<a-1\). If the earlier catalog has the peak \(K\), it takes the actual start to \(a-1=N-K\), while the later maximum is \(z\). The actual start ends at \(N-1\), whereas the probe itself ends at \(N\). If the later catalog has the peak \(K\), the earlier window reaches the probe, and the later window takes its state to \(a-1\) in shifted coordinates and then to \(N-1\). These two cases give safety and the forced labels. Either polarity is obtained by choosing the catalog order.

The span is at most \(2K\), so the product has rank at least two and defect at most \(2K\). The horizon is \(2K(B^m+m)+K-1\). Choosing \(N>4K\) also gives \(N>2H\) with \(H=2K\). The nonempty entries are addressed by the base-\(B\) digits of their public indices when \(B\ge2\). When \(B=1\) there is a single entry. This yields an address decoder with computation polynomial in the address length and public parameter bit lengths, without storing a list of catalog entries.

For square tables this gives defect at most \(2\lceil m/d\rceil\), within one unit of the lower bound for the one polarity. The lower bound for \(N>2H\) gives defect at least \(\lceil m/d\rceil\) in the zero polarity over the same unrestricted-horizon model.
