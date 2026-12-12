# Full real rank for every sublinear degree via integer lifts

Let $2\le d=o(n)$, $D=\sum_{i=0}^d\binom ni$ and
$v(x)=(\prod_{i\in S}x_i)_{|S|\le d}$. Draw $D$ independent
uniform $X_j\in\{0,1\}^n$, **with replacement**. Put
$R=D-\operatorname{rank}_{\mathbb R}(v(X_1),\ldots,v(X_D))$.

**Theorem.** For every such sequence the square matrix is nonsingular
with probability tending to one. More precisely, for
$L=\log_2(n/d)$ and $1\le t\le n/100$,
$$
 \Pr[R\ge t]\le \left(C\frac{\log_2 L}{L}\right)^t+e^{-\Omega(n)},
 \qquad \mathbb E R=O\left(\frac{\log_2 L}{L}\right)
 \tag{1}
$$
for all sufficiently large $n$, with absolute constants.
For example $d=\lfloor n/\log_2 n\rfloor$ is allowed.
Three refinements give a choice of rates for the base of the
geometric term and for the expected corank.

| Argument | Rate | Degree range |
|---|---|---|
| [Edge influence](GrowingDegreeRealRank.md) | $O(d/\sqrt n)$ | $2\le d=o(\sqrt n)$ |
| [Subspace derivatives](DyadicRankRate.md) | $O(\sqrt{dL/n})$ | $2\le d=o(n)$ |
| [Preserving the parity mask](MaskedDyadicRank.md) | $O(dL/n)$ | $2^{20}\log_2 n\le d=o(n)$ |

The proof below establishes the qualitative result using just
independent derivative samples. The two faster dyadic bounds
use this proof as a starting point.

This addresses the sublinear range of the dimension-threshold
question in [Anthony, Section 6](https://arxiv.org/html/2610.34378v2#S6)
following [Luh](https://arxiv.org/abs/2609.23858). Equivalently,
$D$ independent uniform sign vectors of length $n+1$ have
linearly independent order-$d$ tensor powers with high probability.
See the change of basis in the companion note. The proof leaves
open fixed positive degree fractions, even very small ones.

## 1. Typical parity data control all lifts

An integer lift of a binary multilinear polynomial $g$ of
degree at most $d$ is an integer multilinear polynomial $f$
of degree at most $d$ reducing coefficientwise to $g$ modulo
two. Write $e_j(u)=\exp(2\pi i u/2^j)$ and set
$$
 k=\left\lfloor\log_2\frac{L}{32\log_2 L}\right\rfloor,\qquad
 \epsilon=2^{-k},\qquad B=\binom nd,\quad A=D-B.
$$
Assume $n$ is large enough for $k\ge1$. Here
$A/D=O(d/n)=O(2^{-L})$, by summing consecutive binomial ratios.

**Lift lemma.** Except for a fraction
$2^{-\Omega(2^{-k}D)}$ of binary coefficient vectors $g$,
every integer lift $f$ satisfies
$$
   |\mathbb E_x e_j(f(x))|<\epsilon
       \quad (1\le j\le k).
 \tag{2}
$$
In particular every residue of every such $f$ modulo $2^k$
has mass at most $2^{-k}+\epsilon$. Indeed each nonzero frequency
has form $2^{k-j}a$ with $a$ odd. The polynomial $af$
is another lift of the very same $g$. Fourier inversion on
the cyclic group gives the bound, including for the zero residue.
Thus the fraction of exact integer zeros is at most $2^{1-k}$.
The lift can be chosen adversarially **after** observing $g$.
There is no coefficient-height restriction.

We prove the lemma in three steps. All expectations on the cube
are uniform.

### Counting binary words of noticeable bias

Let $0<\beta\le1$, $0<\rho<1/2$ and
$m=\lceil 2/(\rho\beta^2)\rceil$. There are at most
$$
  2^{1+mA+n+H_2(\rho)D}
  \tag{3}
$$
binary polynomials $p$ of degree at most $d$ with
$|b_p|=|\mathbb E_x(-1)^{p(x)}|\ge\beta$, where $H_2$
is binary entropy. Indeed, for uniform $h$,
$$
  \mathbb E_h(-1)^{p(x\oplus h)+p(x)}=b_p(-1)^{p(x)} .
$$
Approximate the sign of $p$ by taking the sign of the average
of $m$ independent derivative signs, multiplied by the sign
of the bias. Use any fixed convention for a tie. At every $x$
the error probability is at most $1/(m\beta^2)$ by Chebyshev.
Some choice of derivatives therefore has error fraction at most
$\rho$. Each binary derivative has degree at most $d-1$.
Recording these polynomials and the bias sign costs $mA+1$
bits. This uses the derivative approximation method of
[Kaufman, Lovett and Porat](https://eccc.weizmann.ac.il/report/2008/111/revision/2/download/).

The ball of radius $d$ about zero is an information set by
triangular evaluation, and its translates are information sets
since XOR translations preserve degree. Some translate contains
at most $\rho D$ errors, by averaging. Recording its center
and the error set costs a factor at most
$2^n\sum_{i\le\rho D}\binom Di\le2^{n+H_2(\rho)D}$.
This proves (3) without requiring the approximation error to be
smaller than the minimum distance.

### A list bound for an arbitrary complex phase

Fix a unit-modulus function $w$ on the cube and a threshold $0<c\le1$.
The number of binary polynomials $p$ satisfying
$|\mathbb E_x w(x)(-1)^{p(x)}|\ge c$ is at most
$$
   (2/c^2)\,2^{1+mA+n+H_2(\rho)D},
   \quad \beta=c^2/2
 \tag{4}
$$
with $m$ as in (3). Take a maximal subfamily with pairwise
absolute inner products less than $\beta$ between sign functions,
using uniform normalized inner products. Multiply each sign
function by a scalar of modulus one aligning its correlation
with the common target. If the subfamily has size $s$,
Cauchy-Schwarz bounds
$s^2 c^2\le s+s(s-1)\beta$, hence $s\le2/c^2$.
Every original polynomial differs from some selected one by a
binary word of absolute bias at least $\beta$. Apply (3).

### Removing the unknown high bits of leading coefficients

For an integer polynomial put
$\Delta_h f(x)=f(x\oplus h)-f(x)$.
Replacing a variable by $1-x_i$ preserves multilinearity.
On a degree-$d$ coefficient indexed by $S$, this difference
acts by the multiplier
$$
              (-1)^{|S\cap\operatorname{supp}(h)|}-1.
$$
No other monomial of degree at most $d$ can contribute to that
coefficient. After $j-1$ differences the multiplier is
$(-2)^{j-1}$ on the mask $\mathcal M$ of $d$-sets meeting
**each** shift in odd size, and zero elsewhere. Modulo $2^j$
the leading part now depends only on the original parity bits.

Suppose (2) fails at level $j$. The identity
$$
 \mathbb E_h\mathbb E_x e_j(\Delta_h f(x))
      =|\mathbb E_x e_j(f(x))|^2
$$
and Jensen's inequality, iterated for independent uniform shifts,
give expected absolute bias at least
$\epsilon^{2^{j-1}}$ after the differences. Put
$c=\epsilon^{2^{k-1}}/2$. With probability at least $c$
the resulting absolute bias is at least $c$.

For fixed $j$, each $d$-set survives with probability
$2^{1-j}$. Indicators of two distinct $d$-sets are pairwise
independent because their incidence vectors give two independent
linear forms on a binary shift. The probability of a mask smaller
than $2^{-j}B$ is at most $4\cdot 2^{j-1}/B$, by Chebyshev.
This is $o(c)$ since $B\ge\binom n2$ eventually and
$$
             c\ge 2^{-1-L/64}.
 \tag{5}
$$
For $j=1$ use the full mask and no shifts. Thus there is a
shift tuple with a large mask **and** noticeable bias, even
though the two events need not be independent.

For a fixed such tuple the differenced phase is
$$
 w(x)(-1)^{\sum_{S\in\mathcal M}g_S\prod_{i\in S}x_i}.
$$
The lower-degree phase $w$ has at most $2^{jA}$ possibilities,
since it comes from an integer polynomial of degree at most
$d-1$ modulo $2^j$. For each $w$, (4) bounds the number
of possible masked coefficient vectors. The remaining parity
bits are unrestricted. Union bounding over shift tuples, levels
and lower-degree phases bounds the exceptional fraction by
$$
 k\,2^{kn+kA}\,(2/c^2)\,
 2^{1+mA+n+H_2(\rho)D-2^{-k}B}.
 \tag{6}
$$
Take $\rho=2^{-2k-6}$, $\beta=c^2/2$.
Then $H_2(\rho)=o(2^{-k})$ and
$$
 \frac{mA}{D}=O(2^{2k}c^{-4}2^{-L})=o(2^{-k})
$$
by (5). Also $kn+n+kA+\log_2(k/c^2)=o(2^{-k}D)$
because $D\ge\binom n2$, $L\le\log_2 n$ and
$2^k\le L$. Since $B=(1-o(1))D$, (6) proves the lift lemma.

## 2. From typical parity data to the random square matrix

Use the binary bias estimate of
[Anthony, Lemma 5](https://arxiv.org/html/2610.34378v2#S3.SS3),
which applies eventually since $d=o(n)$.
We spell out the two needed consequences. Proofs appear in
[GrowingDegreeRealRank.md, Sections 1 and 4–5](GrowingDegreeRealRank.md).

* Among the binary words vanishing on the first $D-t$ points,
  the probability of even one **nonzero** word belonging to a
  prescribed exceptional family of density $\theta$ is at most
  $2^t(2^{-2n}+e^{D^{-2}}\theta)$. This follows by summing
  the individual vanishing probabilities. It is essential because
  the binary kernel need not be a uniform random subspace.
* Except with probability $e^{-\Omega(n)}$, every nonzero real
  column dependence has support larger than $D/4$.
  Indeed the corresponding binary statement follows by summing
  the moments of binary biases over possible supports. An integer
  primitive relation on any real dependent set then transfers
  this conclusion to the reals.

If $R\ge t$ and all relations are this dense, deleting $t$
random positions sequentially preserves rank with probability
at least $4^{-t}$. At each step a relation still exists and
any member of its support may be removed. Exchangeability thus gives
$$
 \Pr[R\ge t]\le e^{-\Omega(n)}
    +4^t\Pr[\text{the first }D-t\text{ columns span the last }t].
$$
After exposing the prefix, take a primitive integer polynomial
in its left kernel by rational elimination. Such a polynomial
always exists since there are fewer columns than rows. Its
coefficient reduction is nonzero. Outside the exceptional event
of the first bullet applied to (6), its zero density is at most
$2^{1-k}$, **regardless** of how the integer polynomial was
chosen from the prefix. The remaining $t$ columns are independent
of the prefix, so the probability on the right is bounded by
$$
  (2^{1-k})^t+
  2^t\big(2^{-2n}+e^{D^{-2}}2^{-\Omega(2^{-k}D)}\big).
$$
Multiplying by $4^t$ preserves an exponentially small error
for $t\le n/100$. Since $2^{-k}=O((\log_2 L)/L)$, this
proves (1). For larger $t$, use monotonicity from
$\lfloor n/100\rfloor$ and $D=2^{o(n)}$ to sum the remaining
tail. Taking $t=1$ gives full rank with high probability.

## Where the count loses linear degrees

For fixed $d/n\to\alpha\in(0,1/2)$,
$A/B\to\alpha/(1-2\alpha)$, by consecutive binomial ratios.
At level $j=k$ the typical mask contains about $2^{1-k}B$
coefficients. Even a list of size one for each fixed lower phase
would leave the crude union cost $kA$. Once
$k\alpha/(1-2\alpha)>2^{1-k}$ this cost exceeds the information
in a typical mask. Thus the present union estimate cannot even
take an arbitrarily large fixed modulus exponent at a fixed
positive degree fraction. This is a limitation of the proof.
There is also a limitation to bounding the list by counting
all biased words in the unmasked space. Each polynomial
$x_1h(x_2,\ldots,x_n)$ with $\deg h\le d-1$ has bias
$\Pr[h=0]$. At least half of the choices of $h$ have bias for
this product at least $1/2$, by pairing $h$ with $1+h$.
There are therefore at least
$2^{\sum_{i=0}^{d-1}\binom{n-1}{i}-1}=2^{(\alpha+o(1))D}$
such words. For sufficiently large fixed $k$ this global bound
already costs more than the typical number of surviving bits.

## Verification scope

[MaskedDifferences.coeff_deltas](MaskedDifferences.lean) proves
the exact top-coefficient identity for any list of XOR shifts
over a commutative ring. The [finite rank lemmas](GrowingDegreeRealRank.lean) check the
exceptional-family transfer from sampling weights, binary character
cancellation and the rank-preserving deletion recurrence under its
removable-fraction hypothesis. The counting, probability and
asymptotic arguments above are text proofs. Full rank alone
does not bound the number of additional cube points in an
almost-full span.
