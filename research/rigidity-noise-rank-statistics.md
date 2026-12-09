# Projected rank statistics at growing noise

Fix binary public matrices \(U\in\mathbb F_2^{n\times a}\) and
\(V\in\mathbb F_2^{b\times n}\), with \(a=\lfloor r/2\rfloor\),
\(b=r-a\). The check-product model from
[Limited independence from two-sided low-rank compression](rigidity-compression-code.md)
uses \(A=UX+YV+E\), with independent Bernoulli-\(\eta\) error
entries and uniform factors \(X,Y\). The comparison distribution
has independent uniform entry bits.

For a fixed \(m_1\times m_2\) rectangle, let \(H_1\) annihilate the
restricted columns of \(U\), and \(H_2\) annihilate the restricted
rows of \(V\). Both check matrices have full row rank and span all
such linear relations. The projected matrix \(H_1 A H_2^\mathsf T\)
equals \(H_1 E H_2^\mathsf T\) on the planted distribution, and is
uniform on the comparison distribution. All ranks and syndromes
use \(\mathbb F_2\).

## Rank distribution with known local checks

Suppose the two check spaces have dimensions \(p\le q\), and
minimum Hamming weights \(d_1,d_2\) among nonzero words.
Transposing the rectangle gives this order of dimensions if needed.
Write \(\nu\) for the left nullity of the projected matrix. For
\(1\le k\le p\), put
\[
     \zeta=2^{kq}\exp(-2\eta d_1d_2).
\]
When \(\zeta\le1\), the total variation distance between the
planted and uniform distributions of \(\nu\) is at most
\[
     O\!\left(\zeta+(k+1)\,2^{-k(k-1)/2}\right).
     \tag{1}
\]
This comparison holds conditional on the fixed public checks.

To prove it, identify the left test vectors in \(\mathbb F_2^p\)
with the row space of \(H_1\). If \(P\) is an \(i\)-dimensional
subspace of that space, then \(P\) is contained in the left
kernel exactly when \(iq\) independent linear forms of \(E\)
are zero. Their span is \(P\otimes\operatorname{row}(H_2)\).
Every nonzero matrix in that tensor product has weight at least
\(d_1d_2\). It has a nonzero column in \(P\) and therefore at
least \(d_1\) nonzero rows, each of weight at least \(d_2\).
The indicator that all these parities vanish is the average
of the \(2^{iq}\) characters. Under the independent Bernoulli
errors this gives
\[
  2^{-iq}\ \le\
  \Pr[P\subseteq\ker((H_1 E H_2^\mathsf T)^\mathsf T)]\
  \le 2^{-iq}\bigl(1+\zeta\bigr)\quad(i\le k),
\]
by the bound \((1-2\eta)^{d_1d_2}\le e^{-2\eta d_1d_2}\) for
\(0\le\eta\le1/2\). With uniform entries the probability is
exactly \(2^{-iq}\).

Write \({u\brack i}_2\) for the number of \(i\)-dimensional
subspaces of \(\mathbb F_2^u\). Thus the moments
\(M_i=\mathbb E[{\nu\brack i}_2]\) match the uniform moments
\(M_i^0={p\brack i}_2\,2^{-iq}\) up to relative error \(\zeta\)
through \(i=k\). Counting ordered bases gives
\({u\brack i}_2\le4\cdot2^{i(u-i)}\), hence \(M_i^0\le4\cdot2^{-i^2}\).

For \(0\le s\le k\), use the truncated kernel-dimension test
\[
    T_s(v)=\sum_{i=s}^k
        (-1)^{i-s}2^{\binom{i-s}{2}}{i\brack s}_2{v\brack i}_2 .
\]
For \(v\le k\), this equals \({\bf1}_{v=s}\). For \(v>k\), first use
\({i\brack s}_2{v\brack i}_2={v\brack s}_2{v-s\brack i-s}_2\),
which counts nested pairs of subspaces. The truncated Möbius sum
obeys
\[
  \sum_{j=0}^{L}(-1)^j2^{\binom j2}{d\brack j}_2
    =(-1)^L2^{\binom{L+1}2}{d-1\brack L}_2,\qquad d\ge1.
\]
This follows by telescoping the Gaussian Pascal recurrence
\({d\brack j}_2={d-1\brack j-1}_2+2^j{d-1\brack j}_2\),
with zero terms outside the index range.
It gives
\[
    |T_s(v)|
     \le 2^{\binom{k-s+1}{2}}{k\brack s}_2{v\brack k}_2
       \quad(v>k),
\]
since \({v-s-1\brack k-s}_2\le {v-s\brack k-s}_2\).
Consequently the expectation error from truncation for each \(s\)
is bounded by \(2^{\binom{k-s+1}2}{k\brack s}_2 M_k\), and the
analogous bound for uniform uses \(M_k^0\). Their sum is
\(O(2^{-k(k-1)/2})\) because \(M_k\le(1+\zeta)M_k^0\).
The moment errors within the truncation sum satisfy
\[
 \sum_{s=0}^k\sum_{i=s}^k
   2^{\binom{i-s}{2}}{i\brack s}_2\,|M_i-M_i^0|
 \le 16\zeta\sum_{i\ge0}(i+1)2^{-i^2/2}
 =O(\zeta).
\]
Finally either distribution's tail \(\Pr[\nu>k]\) is at most its
\(M_k\). Adding these bounds proves (1). The telescoping identity
is checked, using the defining recurrence, in
[TruncatedGaussianMobius.lean](TruncatedGaussianMobius.lean).
The remaining probability and dimension arguments are written
proofs.

For random public \(U,V\), take a fixed rectangle with
\(a+\delta r\le m_1\le C r\) and \(b+\delta r\le m_2\le C r\),
where \(C,\delta>0\) are constants. With probability
\(1-e^{-\Omega(r)}\), both restricted public factors have full rank,
and both resulting check spaces have minimum distance
\(\Omega(r)\). To see the distance claim, for each nonzero word of
length \(m_1\) the probability it lies in the left check space
is \(2^{-a}\), and a binomial-volume bound for the words of
weight at most a sufficiently small constant times \(r\) gives
the result. The right side is identical. Take
\[
   k=\min\left(p,\left\lfloor\frac{\eta d_1d_2}{q\ln2}\right\rfloor\right)
\]
when this is positive. For \(\eta r\to\infty\) it follows that
\(k=\Omega(\eta r)\) and \(\zeta\le e^{-\eta d_1d_2}\).
Thus the rank of this projected block, even together with the
public factors, has total variation distance
\(e^{-\Omega(r)}+e^{-\Omega((\eta r)^2)}\) from its null law.
In particular, repeating the small-\(t\) rank test on such a
block cannot give constant advantage at growing \(t\), if
\(\eta\) is a constant fraction of the allowed noise scale.

The same bound adds across any fixed family of such rectangles
with disjoint cell sets. After conditioning on the public factors,
the projected ranks in the family are independent under each law.
For a polynomial-size family the joint distance tends to zero
when \(r/\log n\to\infty\) and \(\eta r/\sqrt{\log n}\to\infty\).
The conclusion also holds for error matrices drawn from the
independent noise distribution conditioned on weight at most
\(D\), as the conditioning costs at most
\(\Pr[\operatorname{wt}(E)>D]\), exponentially small in \(D\) when
\(\eta\le D/(2n^2)\). It does not bound tests using overlapping
rectangles or arbitrary statistics of projected entries.

## A larger individual rectangle

There is a different bound on the rank marginal that allows a
single fixed \(m_1\times m_2\) rectangle with \(m_1\ge a\) and
\(m_2\ge b\) of any size through \(n\times n\). It averages
over the public matrices, giving out their restricted ranks but
not their entries. Suppose \(\eta r\to\infty\).

At rank \(j\) in a sequential exposure of independent rows of a
Bernoulli error matrix, membership of the next row in the span
has probability at most \((1-\eta)^{m_2-j}\), by solving \(m_2-j\)
pivot coordinates given the others. For \(s=\lfloor r/8\rfloor\),
keep exposing rows, continuing past \(m_1\) if necessary, until
rank \(\min(m_1,m_2)-s\) is reached. Conditional on the span at
rank \(j\), the number of failures before the next rank increase
has the geometric failure law with failure parameter at most
\(e^{-\eta(m_2-j)}\). Its moment generating function at
\(\lambda=\eta s/2\) is at most
\(\exp(2e^\lambda e^{-\eta(m_2-j)})\) for large enough \(\eta s\).
Multiplying the conditional bounds and summing the geometric
series over \(j\) yields \(\exp(O(e^{-\eta s/2}/\eta))\).
If the process does not reach the target by row \(m_1\), at least
\(s\) failures occur before reaching the target. Exponential
Markov therefore gives failure probability
\(e^{-\Omega(\eta r^2)}\).

Independently the local public ranks are at least \(a-s\)
and \(b-s\) except with probability \(e^{-\Omega(r)}\).
For instance failure of the first \(a-s\) columns to be
independent has probability at most \(2^{-s}\). Conditional on
their ranks, the corresponding annihilators are independent
uniform subspaces. Take uniform bases for those subspaces.
Sampling the bases is equivalent to using independent uniform
binary matrices of the appropriate dimensions conditioned on
full row rank, a change costing at most \(e^{-\Omega(r)}\) in
total variation. Given a fixed \(E\) satisfying the large-rank
bound, the smaller output dimension, say \(p\), is at least
\(r/4-O(1)\) below its rank. It follows that the first
unconditioned \(p\)-row matrix times \(E\) has full row rank
except with probability \(2^{-\Omega(r)}\). Multiplication by
the other independent uniform matrix then gives a uniform
output. The transposed argument applies if the other side
has the smaller dimension. As rank does not depend on the
bases, the observed rank marginal with the two public ranks
is therefore within \(e^{-\Omega(r)}+e^{-\Omega(\eta r^2)}\) of
the null marginal. This second bound does not require the
local minimum-distance argument, and it averages over more
of the public input.

## Scope of the obstruction

These statements rule out the previous low-noise loss of rank
as a general distinguisher at growing \(t\), in the specified
models of rank access. They leave the public tensor-syndrome
problem open for polynomial-time algorithms using more than
these statistics. The known robustness and decoding results for
tensor codes do not directly give an algorithm here. The planted
space is a sum of row and column codes, namely a check-product
code. Product expansion bounds decompositions of low-weight
words in that sum. The tensor-syndrome decision problem instead
asks for a sparse representative of a coset.
[Product expansion](https://arxiv.org/abs/2206.09973) ·
[Decoding with local check-product constraints](https://arxiv.org/abs/2208.05537)

For a fixed family of \(L\) rectangles as in the larger-block
bound, possible overlaps present no difficulty for a test
flagging any individual large rank deficit. If the flag is
left-or-right nullity at least \(s\) in the smaller quotient
dimension, its probability on the uniform law is at most
\(4L\,2^{-s^2}\) by the Gaussian-binomial moment bound and a
union bound. Under the planted law the bound is
\(4L\,2^{-s^2}+L(e^{-\Omega(r)}+e^{-\Omega(\eta r^2)})\).
In particular a threshold \(s\gg\sqrt{\log n}\) gives no
constant distinguishing advantage for such scans of a fixed
polynomial-size family when \(r\gg\log n\) and \(\eta r\to\infty\).
A [joint moment bound](rigidity-overlapping-rank-statistics.md)
handles a fixed number of overlapping local blocks and all
functions of their observed ranks.
