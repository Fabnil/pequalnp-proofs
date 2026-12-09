# Randomized exact-threshold padding at polynomially growing rank

Fix a finite field \(F=\mathbb F_q\). For a matrix \(B\) over \(F\),
write \(R_s(B)\) for its Hamming distance to matrices over \(F\)
of rank at most \(s\). Let \(A\) be a binary matrix of order \(m\)
and \(d\) an integer in \([0,m^2]\). For all sufficiently large
\(m\), set
\[
 r=m,\qquad L=2m\lceil\sqrt m\rceil,\qquad M=m+rL,\qquad
 N=\min\{2^j:2^j\ge 4M\},\qquad p=N-M .
\]
For every admissible integer \(t\ge1\) with \(2r4^t\le N\), use
either exact threshold
\[
 \begin{aligned}
 D_+&=\min\left\{\left\lfloor\frac{N(N-r)}4\right\rfloor,
       \left\lfloor\frac{Nt(N-r)}{2(r+1)}\right\rfloor\right\},\\
 D_-&=\left\lfloor\frac N2
     \min\left(\left\lfloor\frac{N-r}{2}\right\rfloor,
               \left\lfloor\frac{t(N-r)}{r+1}\right\rfloor\right)
     \right\rfloor .
 \end{aligned}
\]
Write \(D\) for the chosen threshold. There is a randomized
polynomial-time construction of a binary matrix \(C\) of order
\(N=\Theta(m^{5/2})\), with target rank \(r=\Theta(N^{2/5})\), such
that
\[
       R_r(C)=D+R_1(A)-d
       \tag{1}
\]
with probability \(1-\exp(-\Omega_q(m))\). For every outcome
\(R_r(C)\le D+R_1(A)-d\). The random part has exactly the requested
Hamming weight. The hardness implication below uses randomized
reductions.

## Encoding the rank-one objective inside the anchors

For a binary matrix over any field, a rank-one competitor can be
replaced by its support rectangle of ones without increasing
Hamming cost. The zero competitor is the empty rectangle. Thus
if \(\sigma(X)\) is the maximum rectangle sum of \(2X-\mathbf1\),
including the empty rectangle, then
\(R_1(X)=\operatorname{wt}(X)-\sigma(X)\).

Choose a sign vector \(z\) of length \(L\) with \(L/2\)
positive signs. Define the binary matrix \(B_0\) by its sign
matrix
\[
 2B_0-\mathbf1=
 \begin{pmatrix}
  2A-\mathbf1 & \mathbf1_m z^\mathsf T\\
  z\mathbf1_m^\mathsf T & J_L
 \end{pmatrix},
\]
where \(J_L\) denotes the all-ones square matrix of order \(L\).
A rectangle choosing at most \(m\) anchor rows and at most \(m\)
anchor columns has score at most \(4m^2<L^2\), less than the
score of the whole anchor. An optimal rectangle must choose
more than \(m\) anchor lines in at least one direction. Every
missing anchor line in the opposite direction then has positive
marginal score, because the original part can subtract at most
\(m\). After filling that side, fill the first side by the same
argument. The balanced borders have zero score when both anchor
sides are full. Thus
\[
  \sigma(B_0)=L^2+\sigma(A),\qquad
  R_1(B_0)=mL+R_1(A).
\]

Put \(B=\operatorname{diag}(B_0,J_L^{\oplus(r-1)})\), including
zero off-diagonal strips. Then
\[
      R_r(B)=mL+R_1(A)\le mL+m^2\le L^2/8
      \tag{2}
\]
for large \(m\). The upper bound is the direct-sum competitor.
For equality, suppose a rank-at-most-\(r\) competitor has cost
\(E<R_1(B_0)\). Sample one row and one column independently
from each of the \(r-1\) pure anchors. The chosen anchor minor
is the identity except with probability at most \(E_A/L^2\),
where \(E_A\) is the error on the pure anchor subsystem.
On a good sample, taking the Schur complement of the identity
reduces the attained rank on \(B_0\) to at most one. The number
of changed entries of its \(B_0\) block is at most the sum \(Z\)
of the support-size products of the sampled cross column and
cross row for each anchor. If \(E_X\) is the total cross cost
between \(B_0\) and the pure anchors, independence gives
\(\mathbb E Z\le E_X^2/(4L^2)\). When \(E_X>0\), Markov
bounds \(\Pr[Z>E_X]\) by \(E_X/(4L^2)\). When \(E_X=0\),
\(Z=0\) for every sample. Since \(E<L^2\), a good sample with
\(Z\le E_X\) exists. It gives a rank-one-or-zero competitor
on \(B_0\) within cost \(E\), a contradiction. This step uses
the same Schur and finite-sampling estimates as the earlier
[exact padding proof](exact-rigidity-padding.md).

## Choosing the pad at the exact integer threshold

For the parameters above \(N<8M\), \(p\ge3N/4\),
\(r+1\le N\), and admissibility implies \(t=O(\log r)\).
For large \(r\) this gives \(2t\le r+1\), so the second term
in each threshold's minimum applies. Put
\[
                  K=D-mL-d .
\]
Because \(N-r\ge N/2\), \(r+1\le2r\), and the inner-floor
loss in \(D_-\) is at most \(N/2+1\) in the second term,
\[
    \frac{N^2 t}{8r}-\frac N2-1
       \ \le\ D_-\le D_+\ \le\ \frac{N^2t}{2r}.
\]
Here \(mL+d=O(N)\) and \(N/r\to\infty\).
Consequently, uniformly in the admissible \(t\), for large
\(m\) one has \(K\ge N^2 t/(16r)\) and
\[
            \frac{t}{16r}\ \le\
            \mu:=\frac K{p^2}\ \le\ \frac{8t}{9r}.
            \tag{3}
\]
In particular \(0<K<p^2\), \(\mu\to0\),
\(\log(1/\mu)=\Theta(\log r)\), and
\(\mu p=\Omega(tL)\).

Choose the support of a binary \(p\times p\) matrix \(P\)
uniformly among the \(K\)-subsets of its cells. This can be
implemented by a Fisher–Yates permutation and taking its first
\(K\) cells. Bound each integer-rejection step by \(m\) retries,
and on failure take an arbitrary fixed \(K\)-subset. Conditional
on success the permutation is uniform, and the abort event has
probability at most \(p^2\,2^{-m}\). This change gives polynomial
worst-case running time and keeps the final weight exactly \(K\).
Finally output \(C=\operatorname{diag}(B,P)\). Using an optimal
competitor for \(B\) and zero on the pad gives
\(R_r(C)\le R_r(B)+K=D+R_1(A)-d\) for every outcome.

## Uniform gain bounds for the random pad

The gain of a matrix \(Y\) on the binary pad means
\(G(P,Y)=K-d_H(P,Y)\), relative to predicting all zeros.
Its value is bounded above by
\(2|\operatorname{supp}P\cap\operatorname{supp}Y|
-|\operatorname{supp}Y|\). This also holds for nonbinary
predictions because a predicted nonzero symbol other than one
does not improve a true one.

For any specified set \(S\) of pad cells and any \(\lambda\ge0\),
\[
   \mathbb E e^{\lambda|S\cap\operatorname{supp} P|}
       \le (1+\mu(e^\lambda-1))^{|S|}.
       \tag{4}
\]
To see this, expand the product of
\(1+(e^\lambda-1)\mathbf1_{x\in\operatorname{supp}P}\)
over \(x\in S\). The probability that every cell in an
\(h\)-element subset belongs to the uniform support is at most
\(\mu^h\), by the successive ratios for sampling without
replacement. All terms have nonnegative coefficients. In
particular each row has weight at most
\(\Delta=\lceil2\mu p\rceil\) except with probability at most
\(\exp(-(2\log2-1)\mu p)\). This follows from (4) with
\(\lambda=\log2\) and exponential Markov. A union bound
gives this degree bound simultaneously for all rows, outside
an event of probability \(\exp(-\Omega_q(m))\).

### A global bound on gain

Fix a subspace \(W\le F^p\) of dimension at most \(r\).
In row \(i\), the maximum nonnegative support gain over
\(v\in W\) is
\[
    H_i(P,W)=\max\left(0,\max_{v\in W}
            (2|\operatorname{supp}P_i\cap\operatorname{supp}v|
                         -\operatorname{wt}(v))\right).
\]
Let \(H(P,W)=\sum_i H_i(P,W)\) and take
\(\lambda=\frac12\log(1/\mu)\).
Bound each exponential of a maximum by one plus the sum of
the exponentials over all predicting vectors in \(W\).
On expanding the resulting product over rows, each term
chooses at most one support per row, and these supports are
disjoint sets of cells. Applying (4) with exponent \(2\lambda\)
to their union gives
\[
  \mathbb E e^{\lambda H(P,W)}
     \le\left(1+\sum_{v\in W}
             \theta^{\operatorname{wt}(v)}\right)^p,
    \qquad
  \theta=e^{-\lambda}(1+\mu(e^{2\lambda}-1))
        =(2-\mu)\sqrt\mu .
\]
For large \(r\), \(\theta\le1\). Take an information set of
\(\dim W\) coordinates on which restriction of \(W\) is a
linear bijection to \(F^{\dim W}\). Restriction cannot increase
Hamming weight, so
\[
     \sum_{v\in W}\theta^{\operatorname{wt}(v)}
     \le (1+(q-1)\theta)^{\dim W}
     \le e^{2(q-1)r\sqrt\mu}.
\]
It follows that
\(\mathbb E e^{\lambda H(P,W)}
 \le\exp(p(\log2+2(q-1)r\sqrt\mu))\).

Now suppose all pad rows have weight at most \(\Delta\).
For any rank-at-most-\(r\) predictor, keep only those predicted
rows of strictly positive support gain. Such a row has weight
less than \(2\Delta\). The span of the kept rows therefore has
a basis of at most \(r\) such vectors. The number of possible
spans is at most \(B_*^r\), where
\[
             B_*=\sum_{w=0}^{2\Delta}\binom p w(q-1)^w,
\]
by allowing a spanning list of exactly \(r\) vectors including
zeros. For sufficiently large \(m\), \(2\Delta<p/2\), and
the binomial-volume bound gives
\(\log B_*=O_q(\Delta\log(ep/\Delta))\).
A union bound using the exponential moment yields a
simultaneous upper bound on the gain of every predictor,
except with probability at most \(\exp(-m)\) plus the
probability of degree-bound failure. The bound is
\[
 G_*=
 \frac{r\log B_*+p(\log2+2(q-1)r\sqrt\mu)+m}{\lambda}
      = O_q\!\left(p\left(t+
                 \frac{\sqrt{rt}}{\log r}\right)\right).
 \tag{5}
\]
Indeed the total gain is at most the sum over positive-score
rows, which is bounded by \(H(P,W)\) for their sparse span.
To obtain the last estimate, use
\(r\Delta=O(pt)\), \(r\sqrt\mu=O(\sqrt{rt})\),
and \(\log(1/\mu)=\Theta(\log r)\). Since
\(p=O(rL)\), \(t=O(\log r)\), and \(L=\Theta(r^{3/2})\),
the right-hand side of (5) is \(o(L^2)\) uniformly in \(t\).
Thus \(G_*\le L^2/8\) for all sufficiently large \(m\).

### A bound proportional to the active rows and columns

For a particular nonzero rank-at-most-\(r\) predictor with
\(u\) nonzero rows and \(v\) nonzero columns, write \(w\)
for its support size. Having support gain at least \(g>0\)
requires \(w\ge g\) and at least \((w+g)/2\) predicted
positions to be true ones. Counting subsets within its support
and applying the same sampling-without-replacement estimate,
the probability is at most
\(2^w\mu^{(w+g)/2}\le(2\mu)^g\) for \(\mu\le1/4\).
There are at most \((p q^r)^{u+v}\) such predictions,
by choosing the active indices and then both rank factors
on the \(u\times v\) submatrix. Take \(g=L(u+v)/4\) and
put \(\xi=(p q^r)(2\mu)^{L/4}\). Here
\(\log\xi=\log p+r\log q-(L/4)\log(1/(2\mu))\)
is less than \(-m\) for sufficiently large \(m\).
Summing over \(u,v\ge1\) bounds the exceptional event by
\(\xi^2/(1-\xi)^2=\exp(-\Omega(m))\). Thus with high
probability every nonzero rank-at-most-\(r\) predictor has
gain strictly less than \(L(u+v)/4\).

## Forcing the pad contribution in an optimum

Assume both pad gain bounds hold. For any optimal
rank-at-most-\(r\) prediction \(Y\) on \(C\), compare with
the optimal prediction on \(B\) extended by zeros. If
\(E_B\) counts the cost on \(B\) and \(E_X\) the cost on
both cross strips to the pad, then
\[
      E_B+E_X\le R_r(B)+G(P,Y_P).
\]
In particular its cost on the subsystem of \(r\) anchors
is at most \(L^2/4\), by (2) and (5). Sampling one row and
one column from each anchor gives an identity minor with
probability at least \(3/4\). On that event the sampled
columns span the column space of \(Y\), and the sampled
rows span its row space. Each pad row with a nonzero on
the pad must consequently have a nonzero on a sampled
anchor column. The chance of sampling such a nonzero is
at most the number of its nonzeros across the anchor
columns divided by \(L\). Thus each active pad row incurs
at least \(3L/4\) cross errors. The same argument with
rows and columns reversed gives \(3L/4\) errors for each
active pad column, in the other cross strip.

If the predicted pad is nonzero, this cross cost exceeds
its gain, because its gain is less than \(L(u+v)/4\).
That contradicts the displayed bound and
\(E_B\ge R_r(B)\). The predicted pad must be zero, which
gives the lower bound \(R_r(C)\ge R_r(B)+K\). This proves
(1).

## Computational consequence and the deterministic gap

The rank-one binary Hamming-approximation predicate is NP-hard,
and its far counterpart is coNP-complete. A deterministic
polynomial-time algorithm for the displayed polynomial-rank
family at either exact threshold would put that far predicate
in RP, because near inputs always map to near inputs and
far inputs map to far inputs with probability
\(1-\exp(-\Omega_q(m))\). In particular it would imply
\(\mathrm{coNP}\subseteq\mathrm{RP}\subseteq\mathrm{NP}\)
and hence \(\mathrm{NP}=\mathrm{RP}=\mathrm{coNP}\).
[Dan, Hansen, Jiang, Wang and Zhou, Theorem 7](https://doi.org/10.4230/LIPIcs.MFCS.2018.41)

The use of a random pad remains in this conclusion. Its two gain
bounds hold independently of the entries of the original \(A\),
so deterministic choices exist for every size and target pad
weight. The proof does not construct those choices in
deterministic polynomial time. A simple alternative pad of
disjoint full square blocks of side \(d_{\rm pad}\le L\) and one
partial block of that size has weight at most
\(d_{\rm pad}p\le L(N-rL)\le N^2/(4r)\).
Already at \(t=1\) the necessary pad weight is asymptotic to
\(N^2/(2r)\) in this regime. Thus this block construction alone
cannot replace the random pad.

The Schur and finite-sampling lemmas used above were checked in
Lean for the earlier padding proof. The new sparse-pad moment
bounds and the polynomial-rank randomized reduction are proved
in the written argument.
