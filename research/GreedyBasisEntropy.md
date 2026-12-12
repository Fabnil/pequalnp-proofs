# Uniform logarithmic error for polynomial threshold function counts

For $1\le d\le n$, let $T_{n,d}$ count signs of real multilinear
polynomials of degree at most $d$ with no zero on the Boolean
$n$-cube. Put
$$
 N=2^n,\qquad D=\sum_{j=0}^d\binom nj,\qquad
 Q_{n,d}=2\sum_{j=0}^{D-1}\binom{N-1}j .
$$
Use natural logarithms. The classical arrangement bound gives
$T_{n,d}\le Q_{n,d}$.

**Theorem.** There is an absolute $C$ such that, for all sufficiently
large $n$ and all $1\le d\le n$,
$$
 0\le\frac{\ln Q_{n,d}-\ln T_{n,d}}{\ln Q_{n,d}}\le \frac Cn.
\tag{1}
$$
For instance, this gives relative logarithmic error $O(1/n)$ at
$d=\lfloor n/2-n^{3/4}\rfloor$, where the estimate in Anthony's
equation (32) is $O((\ln n)^2/n)$. The question of reducing the
logarithmic factors is posed in his Section 6.
[Anthony, Logarithmic asymptotics for polynomial threshold functions, v2](https://arxiv.org/html/2610.34378v2#S6)

The main step is to measure the entropy of an **ordered greedy basis**
under random arrivals, with the entropy of its order removed at the
end. This yields a basis-count inequality in terms of the whole
span-probability curve. It avoids encoding the set of rejected
columns of one sampled subset. We use Anthony's sharp-threshold
and deletion estimates, as specified below. The result is about the
logarithms of the counts. The stronger equivalence
$T_{n,d}\sim Q_{n,d}$ below the central degree remains open.

## 1. Entropy of a greedy basis

Consider any $N$ labelled columns $v_i$ of rank $D\ge1$ over
a field. Let $J_D$ be the number of $D$-subsets that are bases.
For a subset $S$ of the column indices, write
$$
 M(S)=\#\{i:v_i\notin\operatorname{span}(v_j:j\in S)\}.
$$
For $0\le t<1$, sample each index independently with probability
$t$ to obtain $S_t$. Write $S_t^{(-i)}$ for the same experiment
omitting $i$, and put
$$
 u(t)=\frac1N\sum_i
 \Pr[v_i\notin\operatorname{span}(v_j:j\in S_t^{(-i)})].
$$
In particular $\mathbb E M(S_t)=N(1-t)u(t)$. Use $0\ln0=0$.
Then
$$
 \boxed{\quad
 \ln J_D\ \ge\ D\ln N-\ln(D!)
 -N\int_0^1 u(t)\left(\ln\frac1{u(t)}
                         +\ln\frac1{1-t}\right)dt .
 \quad}
\tag{2}
$$

**Proof.** Give each index an independent uniform arrival time
in $[0,1]$. Scan indices in increasing time, accepting precisely
the columns that increase the rank. Let $B=(i_1,\ldots,i_D)$
be the sequence of accepted indices. Let $S_{<t}$ be all indices
arriving before $t$. Their span equals that of the already
accepted columns. Thus every column outside this span is still
unseen. Given any scanned prefix at an acceptance, the remaining
permutation is uniform, so the next accepted index is uniform on
the $M$ columns outside the span. The set of those columns is
determined by the accepted indices alone. Hence conditioning only
on the accepted prefix gives the same uniform law. This applies
also at the empty prefix.

The chain rule for entropy, or simply multiplying the probabilities
of the accepted indices, gives
$$
 H(B)=\mathbb E\sum_{i\ {\rm accepted}}\ln M(S_{<t_i}).
$$
Since at most $D!J_D$ ordered bases are possible,
$\ln J_D\ge H(B)-\ln(D!)$. It remains to bound
$$
 D\ln N-H(B)=
 \mathbb E\sum_{i\ {\rm accepted}}\ln\frac{N}{M(S_{<t_i})}.
$$
Condition on the arrival time $t_i=t$. The set of earlier
indices then has distribution $S_t^{(-i)}$. For a subset $S$
define $f_i(S)=\ln(N/M(S))$ if $i$ is outside its span, and
$f_i(S)=0$ otherwise, including $M(S)=0$. Since a selected index
is already in the span, $\mathbb E f_i(S_t)=(1-t)\mathbb E f_i(S_t^{(-i)})$. Summing over $i$ and integrating gives the
exact identity
$$
 D\ln N-H(B)=
 \int_0^1\frac{\mathbb E[M(S_t)\ln(N/M(S_t))]}{1-t}\,dt .
\tag{3}
$$
The function $x\mapsto x\ln(N/x)$, extended by zero at zero, is
concave on $[0,N]$. Substitute its value at $\mathbb E M(S_t)$
for the numerator as an upper bound. This yields (2). All sums
here are finite. The final integrand divided by $N$ is bounded
by $1/e+\ln(1/(1-t))$, which is integrable.

## 2. Applying the inequality to the Reed–Muller columns

Let $v_x\in\mathbb F_2^D$ be the evaluations at $x$ of all
degree-at-most-$d$ monomials. These columns have rank $D$
by the unit triangular evaluation matrix on supports of size
at most $d$. Write
$$
 \alpha=D/N,\qquad a=\ln(1/\alpha).
$$
Assume for now $1\le d<n/2$ and $a\le\delta n$, for a small
absolute $\delta>0$ chosen below. Then
$\ln 2\le a\le\delta n$, $\alpha\le1/2$, and $D$ is
exponentially large in $n$.

By the translation symmetries of the columns, $h(t)=1-u(t)$
is the probability that any one fixed column is spanned by the
other selected columns. It is continuous, strictly increasing
from zero to one, and takes values in $(0,1)$ in the interior.
Here the endpoint at one follows also from the dependence formed by
all columns since $d<n$. Anthony's Lemma 9(i) and Lemma 10 give,
for absolute $c,C_0,\delta_0>0$, taking $\delta\le\delta_0$,
$$
 \frac{d}{dt}\ln\frac{h(t)}{1-h(t)}
     \ge\frac{cn}{t\ln(e/t)},\qquad
 I:=\int_0^\alpha h(t)\,dt
   =\int_\alpha^1 u(t)\,dt
     \le C_0\frac{\alpha a}{n}.
\tag{4}
$$
[Anthony, Section 4.2.3, equations (26) and (30)](https://arxiv.org/html/2610.34378v2#S4.SS2.SSS3)

We prove the two estimates
$$
 \int_0^1 u(t)\ln(1/u(t))\,dt=O(\alpha a/n),\qquad
 \int_0^1 u(t)\ln(1/(1-t))\,dt
 \le \int_0^\alpha\ln(1/(1-t))\,dt+O(\alpha a/n).
\tag{5}
$$

For the first estimate, $u\ln(1/u)\le1-u=h$ controls the
integral up to $\alpha$ by $I$. Let
$p=\max(\alpha,h^{-1}(1/2))$. Since $u\ge1/2$ on
$[\alpha,p)$, we have $p-\alpha\le 2I$.
Reduce $\delta$ so that $2C_0\delta\le1/3$. Then
$p\le4\alpha/3\le2/3$. The part from $\alpha$ to $p$
is $O(I)$ by boundedness.

For $t\ge p$, write $b(t)=\ln(e/t)$,
$y=\ln(b(p)/b(t))$. Integration of (4) from $p$ gives
$u(t)\le e^{-cny}$, since $h(p)\ge1/2$.
Furthermore,
$$
 \frac{dt}{dy}=t b(t),\qquad
 t=p\exp(b(p)(1-e^{-y}))\le p e^{b(p)y}.
$$
For large $n$, choosing $\delta<c/4$ ensures
$b(p)\le1+a\le cn/4$. Thus
$$
 \int_p^1\sqrt{u(t)}\,dt
 \le p\,b(p)\int_0^\infty e^{-(cn/2-b(p))y}\,dy
 =O(\alpha a/n).
$$
The inequality $u\ln(1/u)\le(2/e)\sqrt u$ proves the first
part of (5).

For the second estimate, the integral to $\alpha$ is bounded
by replacing $u$ with one. From $\alpha$ to $3/4$ the
cost is at most $(\ln 4)I$. For $t\ge3/4$, the preceding
logistic estimate gives $u(t)\le e^{-\gamma n}$ with
$\gamma=c\ln(b(2/3)/b(3/4))>0$.
The function $\ln(1/(1-t))$ has integral one on $[0,1]$.
Choosing also $\delta<\gamma/2$, this last cost is
$O(\alpha a/n)$, since $\alpha\ge e^{-\delta n}$ and
$a\ge\ln2$. This proves (5) with absolute constants.

## 3. From basis entropy to threshold counts

For $f(t)=\ln(1/(1-t))$, monotonicity implies
$$
 0\le N\int_0^\alpha f(t)\,dt-\sum_{j=0}^{D-1}f(j/N)
 \le f(\alpha)-f(0)\le\ln 2.
$$
Using this and (5) in (2), with
$$
 \ln\binom ND=D\ln N-\ln(D!)-\sum_{j=0}^{D-1}f(j/N),
$$
gives the quantitative basis estimate
$$
 0\le\ln\binom ND-\ln J_D=O(Da/n).
\tag{6}
$$
The constant error is absorbed because $D$ grows exponentially
in this range.

Anthony's Lemma 1 and equation (10) give
$$
 \ln T_{n,d}\ge\ln J_D-O(Dn^2/2^d+n).
\tag{7}
$$
The argument deletes a small hitting set from each binary basis,
then counts the real intersections of the corresponding arrangement.
This is Anthony's equation (12) at $r=D$.
[Anthony, Sections 2.2 and 2.3](https://arxiv.org/html/2610.34378v2#S2.SS3)

Here $a\le\delta n$ implies $d\ge n/4$ for sufficiently
small fixed $\delta$, by the binomial entropy estimate
$a\ge n\ln(2)(1-h_2(d/n))$. Hence the error in (7) is
$o(Da/n)$. As $D\le N/2$, summing the increasing binomial
coefficients up to $D-1$ gives $Q_{n,d}\le2D\binom ND$.
Also $Q_{n,d}\ge 2\binom{N-1}{D-1}\ge2(N/D)^{D-1}$.
In particular $\ln Q_{n,d}=\Omega(Da)$, and
$\ln(2D)=O(n)=o(Da/n)$. Combining the bounds gives (1)
in the range $a\le\delta n$, $1\le d<n/2$.

## 4. The remaining degrees

When $a>\delta n$ and $d<n/2$, the lower binomial entropy
bound
$$
 a\le n\ln(2)(1-h_2(d/n))+\ln(n+1)
$$
places $d$ below $(1/2-\varepsilon)n$ for some absolute
$\varepsilon>0$. For $d\ge2$, Anthony's Theorem C at that
fixed $\varepsilon$ gives relative error $O(1/n)$. For
$d=1$, use the $O(n)$ additive logarithmic error recalled
in his Section 1.2 and $\ln Q_{n,1}=\Theta(n^2)$.
[Anthony, Theorem C and related work](https://arxiv.org/html/2610.34378v2#S1.SS1)

For $d\ge\lceil n/2\rceil$ put $d_0=\lfloor n/2\rfloor-1$.
At $d_0$ we have $D_0/N=1/2-O(n^{-1/2})$ by the central
binomial estimate. Thus $a_0=O(1)$, and the result proved
above applies. The binomial entropy bounds give
$\ln Q_{n,d_0}=N\ln(2)h_2(D_0/N)+O(n)=N\ln(2)-O(N/n)$.
Monotonicity now gives
$$
 N\ln(2)-O(N/n)\le\ln T_{n,d_0}\le\ln T_{n,d}
 \le\ln Q_{n,d}\le N\ln(2).
$$
This proves (1) for the upper range as well.

## 5. Relation to exact moments

Every strict polynomial threshold function is uniquely determined
among all labels in $[0,1]$ by its exact AND moments of orders up
to its threshold degree. Indeed, its sign pattern uniquely
maximizes its linear objective on the unit box. Consequently
(1) is also a lower bound on the logarithm of the number of
profiles having a unique real representative of this form.
The finite Bernoulli leave-one-out identity underlying (3) and
the pointwise Jensen estimate for (2) are checked in
[GreedyBasisEntropy.lean](GreedyBasisEntropy.lean). This file also checks the
alternative derivation of (2) below from the recurrences for ordered
completion counts, including the integral step. The random-arrival
argument, the estimates (4)–(7) and the final deductions are text proofs. A separate Lean file checks
strict-threshold uniqueness and the minimum binary dependence estimate.
[Short-seed profile sampler](SeededMomentProfiles.md)
· [Finite Lean verification](SeededMomentProfiles.lean)

## Appendix. Deriving (2) directly from ordered completion counts

This proof uses only finite sums, differentiation and integration.
For every subset $S$, let $A(S)$ consist of indices whose
columns lie outside the span of $S$, and let $M(S)=|A(S)|$.
Let $q(S)=D-\operatorname{rank}(S)$. Define $B(S)$ to be the
number of ordered lists of $q(S)$ indices which, adjoined to
$S$, bring the rank to $D$. The following facts connect this
definition to the hypotheses of the Lean theorem
[ordered_completion_bound](GreedyBasisEntropy.lean).

- $A(S)$ is disjoint from $S$. When $q(S)>0$, at least one
  column is outside the current span, since the full column set
  has rank $D$. Choosing any such column drops $q$ by one.
  Iterating proves $B(S)>0$.
- When $A(S)\ne\varnothing$, each completing list starts with an
  index $i\in A(S)$. Otherwise it cannot gain $q(S)$ dimensions
  in $q(S)$ steps. Removing its first index is a bijection, for
  each possible first index, with completing lists at $S\cup\{i\}$.
  Thus $B(S)=\sum_{i\in A(S)}B(S\cup\{i\})$.
- If $i\notin A(S)$, adding it preserves the span, hence also
  $q$ and $B$. This includes already selected indices.
  At full rank $A(S)=\varnothing$, $q(S)=0$ and $B(S)=1$
  by the empty list. The preceding sum recurrence is only used
  for nonempty $A(S)$.
- Each ordered completion from $\varnothing$ consists of $D$
  distinct indices and is an ordering of a basis. Every permutation
  of each basis occurs. Thus $B(\varnothing)=D!J_D$.

Put $W(S)=B(S)/N^{q(S)}$ and $g(S)=\ln W(S)$. When $M(S)>0$,
$$
 \sum_{i\in A(S)} W(S\cup\{i\})=N W(S).
$$
The mean of the positive ratios $W(S\cup\{i\})/W(S)$ over
$i\in A(S)$ is $N/M(S)$. Concavity of the logarithm bounds
the sum of their logarithms by $M(S)\ln(N/M(S))$. Every
ineligible index contributes zero. Consequently
$$
 \sum_{i=1}^N (g(S\cup\{i\})-g(S))\le M(S)\ln(N/M(S)).
\tag{8}
$$
At full rank both sides are zero by convention. No monotonicity
of $W$ under individual insertions is needed.

For $G(t)=\mathbb E g(S_t)$, differentiate the finite
multilinear expectation, with each inclusion probability set to
$t$. The contribution from varying the $i$-th coordinate
is the difference between forcing it present and forcing it
absent, averaging over the other coordinates. Thus
$$
 G'(t)=\sum_i \mathbb E[
   g(S_t^{(-i)}\cup\{i\})-g(S_t^{(-i)})].
$$
The corresponding difference for $S_t$ vanishes whenever
it already contains $i$, so multiplying by $1-t$ replaces
each $S_t^{(-i)}$ by the common $S_t$. By (8), concavity of
$x\ln(N/x)$, and $\mathbb E M(S_t)=N(1-t)u(t)$, this yields
$$
 (1-t)G'(t)
 \le \mathbb E[M(S_t)\ln(N/M(S_t))]
 \le N(1-t)u(t)\ln\frac1{(1-t)u(t)}.
$$
Divide only for $0<t<1$, then integrate. The resulting bound
is integrable since $u$ is continuous and bounded, and
$-\ln(1-t)$ is integrable. The left hand side integrates to
$$
 G(1)-G(0)=D\ln N-\ln(D!)-\ln J_D.
$$
This proves (2). The Lean theorem checks this derivation starting
from the four recurrence and counting facts above, supplied as
hypotheses. The interpretation of those facts for column sets
is the elementary argument at the start of the appendix.
