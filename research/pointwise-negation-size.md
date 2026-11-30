# Pointwise error and circuit size at a fixed negation budget

Use fan-in-two AND and OR gates, unary NOT, and free input constants. A
randomized representation is a finite distribution over deterministic
circuits, with a common bound on the number of NOT gates. Measure the
maximum, over inputs, of the probability of a wrong output.

## Exact error with unrestricted size

For a Boolean function \(f\) on a cube, let \(D_f(x)\) be the maximum
number of \(1\to 0\) changes along an increasing chain below \(x\).
Write \(d=D_f(\mathbf1)\) and \(K=2^t-1\). The least pointwise error with
at most \(t\) NOT gates is

\[
   \epsilon_* =
   \begin{cases}
      0 & d=0,\\
      \max(0,d-K)/(2d) & d>0.
   \end{cases}
\]

On a chain attaining \(d\), each original drop survives with probability
at least \(1-2\epsilon\), by the union bound on its two endpoints. Each
sample has at most \(K\) drops, giving \(d(1-2\epsilon)\le K\). This
is the bound in Theorem 2 of Morizumi, with the same argument for
arbitrary finite weights.
[Limiting Negations in Probabilistic Circuits](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1799-13.pdf)

For the matching upper bound use the integer score \(S=2D_f+f\). This
score is nondecreasing, lies in \([0,2d+1]\), and has parity \(f\).
Among the \(2d\) interior levels, keep a cyclic block of length
\(2\min(d,K)\) at a uniform offset and overwrite the other levels by
one fair bit. The two endpoints retain their original values. The new
bit has a nondecreasing integer score in
\([0,2\min(d,K)+1]\) and is therefore computable with \(t\) NOT gates.
Each interior input has exactly \(2\max(0,d-K)\) errors among \(4d\)
equally likely seeds. The two endpoints have zero errors. The same
construction applies to any nondecreasing parity score bounded by
\(2d+1\). When its threshold tests cost at most \(a\) gates, the
compiled samples cost at most \((2d+1)a+6d+2\) gates. Without a bound
on the threshold costs one can use monotone DNF.

## A family whose small circuits have a higher error threshold

Let \(h\) be monotone on \(n\) bits. For \(q\ge 1\), form a function
\(F\) on \(3n+1+4q\) bits. It has data \(x\), two \(n\)-bit banks \(a,b\),
a selector \(e\), and two \(2q\)-bit banks \(u,v\). It outputs the parity
of \(u\) when \(e=0,\ b=\mathbf0,\ a=\neg x,\ h(x)=1\). It outputs the
parity of \(v\) when \(e=1,\ a=\mathbf1,\ b=\neg x,\ h(x)=0\). It is
zero elsewhere.

The two active regions are incomparable. Order from the right to the
left is forbidden by the selector, and order from the left to the
right would contradict monotonicity of \(h\). Between two comparable
points of one region, the complementary rails fix \(x\), the selector
and the other rail bank. Thus that region intersects any chain in an
interval, and its control parity incurs at most \(q\) drops. Define
\(P(x)=(x,\mathbf1,\mathbf0,0,\mathbf1,\mathbf0)\). For \(h(x)=1\),
the control weights \(1,2,\ldots,2q\) in the left region realize \(q\)
drops below \(P(x)\). For \(h(x)=0\), the corresponding right path
realizes \(q\) drops above \(P(x)\). In particular \(d(F)=q\).
Moreover, on a negative probe no point below it can be active, so
\(D_F(P(x))=q h(x)\). Even the first threshold of the canonical
drop rank therefore inherits the full monotone complexity of \(h\).

For a sample \(C\), read the inputs of its NOT gates in topological
order as a binary number \(R_C(X)\), with the first bit most
significant. This number is nondecreasing in \(X\) and increases
strictly across every drop of \(C\). It is at most \(K\). At each
threshold, a monotone circuit for the corresponding comparison uses
at most \(s+t\) gates if \(C\) has size \(s\). Freeze the NOT outputs
according to the threshold bits and compare the frozen probes
lexicographically. When the actual and threshold prefixes agree,
the next frozen probe agrees with the actual one. The projection
\(P\) substitutes variables and constants, with zero gate cost.

The certified drops imply

\[
 \mathbb E R_C(P(x)) \ge q(1-2\epsilon)\quad(h(x)=1),\qquad
 \mathbb E R_C(P(x)) \le K-q(1-2\epsilon)\quad(h(x)=0).
\]

For \(1\le K\le q\) and \(\epsilon=\epsilon_*\), both inequalities
saturate at the extremes of \([0,K]\). Every positive-weight sample
individually has \(R_C(P(x))=K h(x)\) on all \(x\). Its rank comparison
at 1 yields an exact monotone circuit for \(h\) of size at most \(s+t\).

More generally suppose \(0<K\) and choose a margin
\(0<\delta\le\min(1,q(1-2\epsilon)/K-1/2)\). For each \(x\), assign
the sign to the centered normalized rank \(R_C(P(x))/K-1/2\) so that
its expectation is at least \(\delta\). For the resulting \(Y\), the
elementary exponential estimate
\(\mathbb E e^{-\delta Y/2}\le e^{-\delta^2/4}\) follows from
\(|Y|\le 1\) and \(e^u\le 1+u+u^2\) for \(|u|\le1\).
With \(L\) independent samples, the expected sum of these exponential
weights over all \(2^n\) inputs is at most \(2^n e^{-L\delta^2/4}\).
If \(n<L\delta^2/4\), the sum is below one for some sample list, so
the signs are correct simultaneously. Test \(R_C(P(x))\ge j\)
for all \(1\le j\le K\) and all
sampled circuits. The number of true tests is the sum of the ranks.
A monotone circuit for the integer threshold
\(\lfloor LK/2\rfloor+1\) uses at most \(LK(LK-1)\) gates via an
insertion sorting network. This gives a monotone circuit for \(h\)
of size at most \(LK(s+t)+LK(LK-1)\), independently of the support
size of the original distribution.

### Small circuits at the upper threshold

If \(h\) has an ordinary circuit of size \(g\), use that circuit
with dual rails in each active region. The two monotone scores are
defined as follows. The left score is \(2q\) if \(e=1\), if a bit of
\(b\) is 1, or if a positive data bit and its rail in \(a\) are both
1. Otherwise it is the weight of \(u\) if every pair in \(x,a\) has a
1 and the positive rail of \(h\) accepts. It is zero in all other
cases. The right score is \(2q\) if some pair in \(x,b\) has two 1s.
Otherwise it is the weight of \(v\) if \(e=1,\ a=\mathbf1\), every
pair in \(x,b\) has a 1, and the negative rail of \(h\) accepts. It is
zero in all other cases.

Each score is between 0 and \(2q\), with parity equal to its branch
output. The sum has parity \(F\) and is at most \(4q\). Every
threshold of the sum is an OR over the \(2q+1\) possible splits
between the two scores. All those tests have polynomial-size
monotone circuits in \(n,q,g\). Apply the cyclic compiler with
\(d\) in the construction set to \(2q\). The resulting polynomial-size
samples with at most \(t\) NOT gates have pointwise error at most
\(\max(0,2q-K)/(4q)\).

In particular, when \(q=2^t-1>0\), one additional NOT gate suffices for
exact polynomial-size computation, and \(t\) NOT gates suffice at
pointwise error \(1/4\). Exact computation with \(t\) NOT gates is
possible at unrestricted size, since \(d(F)=q\).

### Bipartite perfect matching

Take \(h\) to test for a perfect matching in a bipartite graph with
\(m\) vertices on each side. It has polynomial-size ordinary circuits
and monotone circuit size \(\exp(\Omega(\sqrt m))\).
[Rao, Monotone circuit lower bounds from spread matchings, revision 5](https://eccc.weizmann.ac.il/report/2026/129/)

Set \(q=t=1\). The resulting \(F\) has \(N=3m^2+5\) inputs and a
polynomial-size exact two-NOT circuit. It also has a distribution over
eight polynomial-size one-NOT circuits with pointwise error at most
\(1/4\). For error \(1/4-\eta\) with \(\eta\) at least inverse
polynomial in \(N\), take \(L=O(N/\eta^2)\) above. The maximum sample
size must be \(\exp(\Omega(N^{1/4}))\). The same argument gives
these two size regimes for any \(q=2^t-1\) polynomially bounded in
\(m\), with the exponent expressed as \(\Omega(\sqrt m)\).

Taking \(q=2\) instead gives a separation at positive optimal error.
The one-NOT optimum over all sizes is \(1/4\), and at that error
every sample of positive mass incurs the monotone size lower bound.
With two NOT gates the small-circuit construction has pointwise
error at most \(1/8\). The one-NOT lower bound extends to any
constant error below \(3/8\).

Sung and Tanaka used saturated NOT transcripts for a deterministic
one-gate gap on a two-output family. Here the function has one output
and the lower bound extends to distributions with nonzero pointwise
error. The monotone lower bound and the asymptotic matching
consequence use Rao's theorem. The accompanying Lean modules
formalize the finite circuit reductions.
[Sung and Tanaka, An exponential gap with the removal of one negation gate](https://doi.org/10.1016/S0020-0190(01)00264-2)
