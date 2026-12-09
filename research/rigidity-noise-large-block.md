# Large projected blocks with the public factors included

Use the public two-sided compression distribution
\(A=UX+YV+E\), with random binary public \(U,V\) of inner sizes
\(a=\lfloor r/2\rfloor\), \(b=r-a\), and independent
Bernoulli-\(\eta\) errors. Put \(\tau=\eta r\). For any fixed
\(m_1\times m_2\) rectangle with \(m_1\ge a\) and \(m_2\ge b\),
including the full matrix, observe the rank after projecting
away the local public factors. As \(\tau\to\infty\) with
\(0<\eta\le1/2\), the joint law of that rank **and the entire public
input** has total variation distance
\[
       e^{-\Omega(r)}+e^{-\Omega(\tau)}
       \tag{1}
\]
from its law under uniform \(A\). The observation concerns one
fixed rectangle. The sharper bound for a locally good check
pair is in [Projected rank statistics at growing noise](rigidity-noise-rank-statistics.md).

## A weighted count of low-rank masks

For \(1\le s\le k=\lfloor\sqrt{\tau/1000}\rfloor\) and
\(m_1,m_2\ge r/3\), put \(m_*=\min(m_1,m_2)\) and
\(m^*=\max(m_1,m_2)\). For all sufficiently large \(\tau\),
\[
  \sum_{\operatorname{rank}M=s}(1-2\eta)^{\operatorname{wt}(M)}
  \ \le\ 2^{s m^*+r/50}.
  \tag{2}
\]
All constants and the lower threshold on \(\tau\) are uniform in
the indicated sizes. Factor \(M\) using row labels \(x_i\) and
column labels \(y_j\) in \(\mathbb F_2^s\), with
\(M_{ij}=x_i\cdot y_j\). Every rank-\(s\) matrix has such a
factorization. It suffices to bound the sum of
\(e^{-2\eta\operatorname{wt}(M)}\) over all pairs of factor lists.

Set \(\varepsilon=1/64\) and \(\delta=\varepsilon/s\).
For each list, start with the whole space and restrict to a
hyperplane whenever it retains at least a fraction \(1-\delta\)
of the current labels. Within \(s\) steps this gives subspaces
\(L_1,L_2\) of dimensions \(d,e\). Each retains at least a
fraction \(1-\varepsilon\) of its original list. A linear
functional nonzero on \(L_i\) takes value one on at least a
fraction \(\gamma=\delta(1-\varepsilon)\) of the original
labels, counting only labels within \(L_i\).

A row label outside \(L_2^\perp\) contributes at least
\(\gamma m_2\) ones in columns within \(L_2\). Similarly a
column label outside \(L_1^\perp\) contributes at least
\(\gamma m_1\) ones in rows within \(L_1\). Each one is counted
at most twice, so in the weighted sum we may charge every
such row or column a factor \(e^{-\eta\gamma m_{\rm opp}}\),
where \(m_{\rm opp}\) denotes the number of opposite labels.

Let \(z\) be the rank of the pairing of \(L_1,L_2\), and set
\(h=s-d-e+z\). The uncharged row labels inside \(L_1\) occupy
a space of dimension \(d-z\), and all uncharged row labels
occupy one of dimension \(s-e=d-z+h\). Such labels outside
\(L_1\) occupy at most an \(\varepsilon\) fraction of positions,
and are absent if \(h=0\). The corresponding column dimensions
are \(e-z\) and \(e-z+h\). In particular \(h\ge0\).
For each fixed pair of spaces, the weighted contribution is at
most
\[
  2^{(d-z)m_1+(e-z)m_2}
  B_h(m_1)B_h(m_2)
  (1+2^s e^{-\eta\gamma m_2})^{m_1}
  (1+2^s e^{-\eta\gamma m_1})^{m_2},
  \tag{3}
\]
where \(B_0(m)=1\) and
\(B_h(m)=2^{m(H_2(\varepsilon)+\varepsilon h)}\) for \(h>0\).
Indeed one first chooses the at most \(\varepsilon m\)
uncharged positions outside the core. At each of these
positions the factor-list count gains at most \(2^h\).
At other positions add the at most \(2^s\) charged label
choices with their discount to the uncharged core choices.
The binary volume bound yields the \(B_h\) factors.

Since \(\gamma\ge1/(128s)\), \(m_i\ge r/3\), and
\(s^2\le\tau/1000\), one has uniformly
\[
       2^s e^{-\eta\gamma m_i}
       \ \le\ e^{-c(\tau/s)m_i/r}
\]
for an absolute constant \(c>0\). Thus the last two factors in
(3) have logarithm \(o(m^*)\). If \(h+z\ge1\), the leading
base-two exponent is at most \((s-h-z)m^*\). When \(h>0\),
the two entropy factors cost at most
\((2H_2(\varepsilon)+2\varepsilon h)m^*<(h/2)m^*\).
There is therefore enough deficit to absorb the charged factors.

If \(h=z=0\), then \(L_1,L_2\) are orthogonal complements.
When \(m^*\le2m_*\), the charged factors have logarithm
\(o(r)\), since their total is bounded by
\(O(m_* e^{-c(\tau/s)m_*/r})\) and \(\tau/s\to\infty\).
If \(m_2>2m_1\) and \(d>0\), the leading factor
\(2^{d m_1+e m_2}\) has deficit at least \(m_2/2\) in its
base-two exponent relative to \(2^{s m_2}\), which absorbs
the \(o(m_2)\) term. If \(d=0\), there are no charged column
labels because \(L_1^\perp\) is full. The only logarithmic cost
is at most \(m_1 e^{-c(\tau/s)m_2/r}=o(r)\).
Transposition covers \(m_1>2m_2\).

Thus before summing over subspaces the bound is
\(2^{s m^*+o(r)}\). There are at most
\(16(s+1)^2 2^{s^2/2}\) pairs of subspaces of \(\mathbb F_2^s\),
by the Gaussian binomial bound. Since \(s^2\le r/2000\),
this factor and the uniform \(o(r)\) term are absorbed by
\(2^{r/50}\) for large \(\tau\). This proves (2).

## From the weighted count to public conditional rank

Let \(a',b'\) be the ranks of the restricted public factors.
They are at least \(a-\lfloor r/8\rfloor\) and
\(b-\lfloor r/8\rfloor\), respectively, except with probability
\(e^{-\Omega(r)}\), by testing independence of that many of
their columns or rows. Condition on their ranks in the following
calculation. The local check subspaces \(K_1,K_2\) are independent
uniform subspaces of dimensions \(p=m_1-a'\) and \(q=m_2-b'\).
By transposition, take \(p\le q\). Let \(\nu\) be the left
nullity of the projected block, and write
\(M_i=\mathbb E_E[{\nu\brack i}_2]\), conditional on the
actual public factors. For comparison let
\(M_i^0={p\brack i}_2\,2^{-iq}\).

The kernel-event expansion in the other note expresses
\(M_i-M_i^0\) as a nonnegative weighted sum of masks in
\(P\otimes K_2\), summed over \(i\)-subspaces \(P\subseteq K_1\).
A fixed rank-\(s\) mask occurs exactly when its column space
is in \(P\) and its row space is in \(K_2\).
A uniformly chosen \(P\), under the random \(K_1\), is a uniform
\(i\)-subspace of the ambient \(\mathbb F_2^{m_1}\).
Counting subspace containments and averaging over the public
factors conditional on their ranks gives
\[
 \mathbb E_{\rm pub}[M_i-M_i^0]
  = M_i^0\sum_{s=1}^i
       \frac{{i\brack s}_2}{{m_1\brack s}_2}
       \frac{{q\brack s}_2}{{m_2\brack s}_2}
       \sum_{\operatorname{rank}M=s}(1-2\eta)^{\operatorname{wt}(M)}.
 \tag{4}
\]
For \(i\le\min(k,p)\), the contribution of rank \(s\) in (4)
is bounded by a constant times \(2^{r/50}\) times two to the
power
\[
   i(p-q-i)-s(m_1-i+b')+s\max(m_1,m_2).
\]
If \(m_1\ge m_2\), this exponent is at most \(-sb'\).
If \(m_2\ge m_1\), it equals
\[
 -sa'-(i-s)\bigl(m_2-m_1-(b'-a')\bigr)-i(i-s),
\]
which is at most \(-sa'\) because \(p\le q\).
Thus every expected absolute moment difference through
\(i=\min(k,p)\) is \(e^{-\Omega(r)}\) on the good public ranks.

Apply the truncated Gaussian-binomial inversion pointwise in
the full public input and average its error bound.
Its coefficients are at most \(\exp(O(k^2))\), with
\(k^2\le r/2000\), so the estimated moment errors still sum to
\(e^{-\Omega(r)}\). At cutoff \(k\le p\), the uniform
moment \(M_k^0\le4\cdot2^{-k^2}\) contributes truncation and
tail error \(O((k+1)2^{-k(k-1)/2})\), and replacing it by
\(\mathbb E_{\rm pub} M_k\) costs only \(e^{-\Omega(r)}\).
For \(p<k\), truncate at \(p\), where the tail is empty.
Since the law of the public input is the same under the two
models, averaging conditional total variation is exactly the
joint total variation. This proves (1).

Lean checks the [truncated Möbius identity](TruncatedGaussianMobius.lean)
used in the inversion. The robust-span weight estimate and the
averaging in (4) are written arguments. The theorem addresses
the rank of one fixed block. A [joint local-block theorem](rigidity-overlapping-rank-statistics.md) handles a fixed number of overlaps.

## An exact-budget error distribution

Choose an even \(L\le\min(D,n^2/2)\) and flip \(L\) independent uniform
cell addresses with replacement, taking the parity of the
flips at each cell. Every outcome has weight at most \(L\).
For \(N=n^2\) and \(\eta=L/N\), the Fourier expectation at
a mask of weight \(w\) is
\[
       (1-2w/N)^L\le e^{-2\eta\min(w,N-w)}.
\]
It is nonnegative because \(L\) is even. The ordinary weighted
count (2) handles \(w\le N/2\). When \(w>N/2\) in an
\(m_1\times m_2\) rectangle, use \(N-w\ge m_1m_2-w\)
and the following complementary weighted count,
\[
   \sum_{\operatorname{rank}M=s}
       e^{-2\eta(m_1m_2-\operatorname{wt}(M))}
       \le 2^{s m^*+r/50}.
   \tag{5}
\]

To prove (5), use the same factor lists as in (2) and the
same \(\delta,\varepsilon,\gamma\), but peel by affine
hyperplanes to reach robust affine subspaces \(A_1,A_2\)
of directions \(L_1,L_2\) and dimensions \(d,e\).
A nonconstant affine functional takes each value on at
least a fraction \(\gamma\) of the original labels within
its affine subspace. Define \(R_0\) as the affine set of
row labels having dot product one with all of \(A_2\), and
\(C_0\) as the column counterpart. Each row outside \(R_0\)
yields at least \(\gamma m_2\) zeros on the core columns,
and each column outside \(C_0\) yields at least \(\gamma m_1\)
zeros on the core rows. As before, each zero receives at
most two charges.

If \(A_1\cap R_0\) or \(A_2\cap C_0\) is empty, a fraction
at least \(1-\varepsilon\) of the labels on that side is
charged. There are at least
\((1-\varepsilon)\gamma m_1m_2\) zeros, which suppresses
the sum over at most \(2^{s(m_1+m_2)}\) pairs of factor
lists to at most \(2^{s m^*}\), using \(s^2\le\tau/1000\).

Otherwise choose \(x_*\in A_1\cap R_0\) and
\(y_*\in A_2\cap C_0\), and let \(z\) be the rank of the
pairing on \(L_1,L_2\). Then \(x_*\cdot y_*=1\),
\(x_*\perp L_2\), and \(y_*\perp L_1\). In particular
\(y_*\notin L_2\), so
\(R_0=\{x:x\perp L_2,\ x\cdot y_*=1\}\) has dimension
\(s-e-1\), while \(A_1\cap R_0\) has dimension \(d-z\).
Symmetrically, \(C_0\) has dimension \(s-d-1\) and its
intersection with \(A_2\) has dimension \(e-z\).
The dimension gain for uncharged outliers is now
\(h=s-1-d-e+z\ge0\). The proof of (3) applies with
these core and gain dimensions, and the combined core
exponent is at most \((s-1-h-z)m^*\). The extra
dimension of deficit always absorbs the \(o(m^*)\) charged
factors, even when \(h=z=0\). Counting affine pairs adds at
most \(2^{2s}\) over the linear-pair count. Thus for
\(s\le\lfloor\sqrt{\tau/1000}\rfloor\) the complementary
weighted count is at most \(2^{s m^*+r/50}\), as in (2).

Equations (2) and (5) in (4) give the same joint public rank
bound (1), with \(\tau=Lr/n^2\) in this noise model. Thus the
rank obstruction also applies to a planted distribution whose
every sample lies within the exact distance budget.

## Fixed linear preprocessing

The same bound holds after any fixed binary linear maps
\(P\in\mathbb F_2^{m_1\times n}\) and
\(Q\in\mathbb F_2^{m_2\times n}\) of full row rank.
Form \(PAQ^\mathsf T\) and project away the processed public
factors \(PU,VQ^\mathsf T\). These factors are still
independent uniform matrices of the required sizes.
A kernel-test mask \(M\) on the processed entries lifts to
\(P^\mathsf T M Q\) on the original matrix. Choose column
sets \(I,J\) with \(P_{:,I},Q_{:,J}\) invertible. Its
\(I\times J\) submatrix is \(P_{:,I}^\mathsf T M Q_{:,J}\),
a rank-preserving bijective recoding of the processed masks.
Both the number of ones and the number of zeros in the full
lift dominate the corresponding counts in this submatrix.
Therefore (2) and (5) bound the lifted Fourier sums as well.
The rank comparison holds jointly with the full public input
for such fixed preprocessing.
