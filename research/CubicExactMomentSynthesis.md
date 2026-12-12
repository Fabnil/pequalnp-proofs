# Cubic feature dependence for exact moment synthesis

Let $A\subseteq\{0,1\}^n$ and let $g_1,\ldots,g_D$ be integer-valued
input features with $|g_j(x)|<2^b$ for $b\ge1$. Their signed binary
representations are supplied by one full-binary circuit of size $S$.
Given $z:A\to\{0,1\}$, order $A$ by the ordinary binary address.
Let $f$ be the lexicographically least Boolean word, with zero first,
for which

\[
\sum_{x\in A} f(x)g_j(x)=\sum_{x\in A} z(x)g_j(x)
\quad (1\le j\le D).
\]

**Theorem.** There is an $n$-input full-binary circuit agreeing
with $f$ on $A$, with gate count

\[
S+O\big((n+1)(D+1)^3(n+b+1)^4\big).
\tag{1}
\]

This is a nonuniform bound. Membership in $A$ is unnecessary
and the values outside $A$ are unrestricted. The case $A=\varnothing$
uses a constant. For Boolean features $b=1$, the cost beyond the
feature circuit is $O((D+1)^3(n+1)^5)$.

For monomials, $D=\sum_{j\le d}\binom nj$ and $S\le O(nD)$.
Fix $0<\alpha<1/2$ such that $3h_2(\alpha)<1$, where $h_2$ is
binary entropy. Every Boolean target on every subset of the $n$-cube
has a representative matching all exact AND moments of orders at most
$\lfloor\alpha n\rfloor$ on that subset at

\[
2^{3h_2(\alpha)n+o(n)}
\]

gates. For example, order $\lfloor n/20\rfloor$ is possible with
$2^{0.86 n+o(n)}$ gates. This follows from
$\sum_{j\le\alpha n}\binom nj\le 2^{h_2(\alpha)n}$.
The threshold for (1) is about $\alpha=0.06149$. There is no
assumption of slack or symmetry.


The Boolean version is formalized with the explicit overhead
$10^{18}(D+1)^3(n+1)^5$ when the feature wires are jointly available.
For degree-$d$ conjunctions the same explicit number with
$D=\sum_{j\le d}\binom n j$ also covers the feature wires.
Lean proves a concrete linear-order instance: for $n\ge2^{20}$
and $20d\le n$, every reachable degree-$d$ profile on any subset
has a representative of size at most $2^{\lfloor19n/20\rfloor}$,
which is at most $\lfloor 2^n/(64n)\rfloor$.
[Finite Lean theorem](CubicMomentSynthesis.lean)

## The accepted starting point

The forbidden-suffix and boosting construction of uwe-schwarz
uses modular residue suffix tests and single-address tests.
Its stated analytic edge is of order $1/T^2$, where
$T\asymp (D+1)\log q$ for modulus $q$. That strategy with a
linear or logarithmic-width vote counter costs order $D^5$
in feature dimension. A larger vote class with small explicit
dictionaries gives an edge of order $1/T$.
[Accepted construction and proof](https://opengoat.com/c/pnp/t/e08dc2995f69b46c1f85b7a0d8e14d9e2c4f7a002767ba37912e93fcd96491e3.json)

## Weak edge using dictionaries

Put $m=n+b+1$, $q=2^m$, $G=(\mathbb Z/q)^D$, and
$v_i=(g_j(i)\bmod q)_j\in G$ for $i\in A$.
A difference between candidate sums has magnitude less than
$2^n2^b$, so modular equality suffices for integer equality.
Thus $f$ is also the lexicographic minimum for the modular sums.
Set $s_i=2f(i)-1$. For each $i$ with $s_i=1$, there is no
$U\subseteq\{j:j>i\}$ with $v_i+\sum_{j\in U}s_jv_j=0$ in $G$.
Flipping $i$ and all bits in $U$ would preserve the sums
and decrease the word lexicographically.

Take integer $T=100(D+1)m$, $K=T$, and $\gamma=1/(100000T)$.
A modular suffix vote is the sign corresponding to the Boolean
test

\[
i>i_0\quad\text{and}\quad
\bigl(\langle\theta,v_i\rangle\bmod q\bigr)\ge c.
\]

The library contains these votes, constants, and all sign functions
that are constant outside at most $K$ explicitly listed addresses.
It is closed under negation. Fix any probability weights $\lambda_i$
on $A$. Suppose every vote has signed edge less than $\gamma$, so
$|\sum_i\lambda_i s_i h(i)|<\gamma$ for every sign vote $h$.

For each $H\subseteq A$ with $|H|\le K$, take the two dictionary
votes agreeing with $s$ on $H$ with defaults $+1$ and $-1$.
Averaging their edges gives $\sum_{i\in H}\lambda_i<\gamma$.
Set $H=\{i:\lambda_i>\gamma/K\}$. If $|H|\ge K$, a $K$-subset
would exceed the bound. Hence $|H|<K$ and its mass is less than
$\gamma$. Define $p_i=0$ on $H$ and $p_i=T\lambda_i$ elsewhere.
Then

\[
0\le p_i\le T\gamma/K,\qquad
\sum_i p_i^2\le T^2\gamma/K=T\gamma .
\]

The last inequality uses $\sum_i p_i\le T$. Replacing $T\lambda$
by $p$ in a weighted sum of a test taking values in $[-1,1]$
changes that sum by at most $T\gamma$. The edge of the constant
vote gives
$\sum_{i:s_i=1}p_i\ge T((1-\gamma)/2-\gamma)>T/3$.
[Checked dictionary and trimming inequalities](MomentMassTrim.lean)

The indicator of a modular suffix test is half its sign vote
plus half the constant. Its signed weighted sum under $\lambda$
is smaller than $\gamma$ in absolute value. Under $p$ it is
smaller than $2T\gamma$. Set
$\phi_j=2\pi(\langle\theta,v_j\rangle\bmod q)/q$. Then

\[
\left|\sum_{j>i}p_j s_j\sin\phi_j\right|
\le 16T\gamma < 1/100 .
\]

Summation by parts writes the sine as a linear combination
of residue-threshold indicators with total coefficient variation
at most $2\pi<8$.

The accepted suffix-bound lemma now applies. Write
$F_i(\theta)=\prod_{j>i}(1-p_j+p_j e^{is_j\phi_j})$.
The phase above and $\sum_i p_i^2<1/100$ give
$|F_i-|F_i||\le|F_i|/4$ by the first-order logarithmic expansion.
For positive $i$, Fourier orthogonality and the forbidden
subset yield $\sum_\theta e^{i\phi_i} F_i(\theta)=0$.
Hence $\sum_\theta\cos(\phi_i)|F_i|\le\frac14\sum_\theta|F_i|$.
Inserting the factor for $i$ decreases the modulus sum by at
least a fraction $p_i/4$, using

\[
|1-p+p e^{i\phi}|\le 1-p(1-p)(1-\cos\phi).
\]

Negative indices do not increase the sum. The full character
sum still has its term $1$ at $\theta=0$, giving
$1\le |G|\exp(-\frac14\sum_{i:s_i=1}p_i)<|G|e^{-T/12}<1$.
This proves the claimed edge $\gamma$ for every distribution.
The trimmed weights occur only in the proof. A dictionary
vote hardwires its own at most $K$ addresses.

## Boosting and full-binary gates

Start weights at $1$. In one round use a vote $h$ of
relative edge $\gamma$ and multiply each example weight by
$e^{-\gamma s_i h(i)/2}$. The weight sum shrinks by a factor
at most $\cosh(\gamma/2)-\gamma\sinh(\gamma/2)
\le e^{-\gamma^2/4}$. After $L=O((n+1)T^2)$ rounds it is
below $1$ since $|A|\le 2^n$. An incorrectly signed or tied
vote sum would contribute at least $1$. Strict majority therefore
computes $f$ on $A$.

A dictionary uses $K$ equality tests and an OR in $O(nK+1)$
gates. Each modular vote reuses the feature output wires.
Multiplication by a hardwired residue uses controlled additions
of hardwired constants modulo $2^m$, at most $O(bm)$ per
signed feature. The sum, residue comparison, address comparison
and optional negation use $O(Dbm+m+n)$ gates per vote. The
sign bit can control an appropriately negated constant.
A strict majority uses $O(L)$ gates via a binary tree of adders
because adding counts of blocks of $2^j$ bits uses width $O(j+1)$
and there are $O(L/2^j)$ adders at that level. The total
beyond the shared feature circuit is

\[
O\big((n+1)T^2(nK+Dbm+m+n+1)\big)
=O\big((n+1)(D+1)^3m^4\big).
\]

## Simultaneous labels

Let $R\ge2$ and replace the Boolean target by an arbitrary
$z:A\to\{0,\ldots,R-1\}$. Prescribe the feature sums of each
label separately. Choose the lexicographically least string $f$
with those sums. For any $a<b$, on $A_{a,b}=f^{-1}(\{a,b\})$
the bit $1[f=b]$ is the lexicographically least binary
representative of its profile on that subset. A smaller string
there would preserve both color sums and improve $f$.

Apply (1) to each pair on its subset. On every $x\in A$, the
true label wins every comparison involving it. Hence it is the
unique label winning every one of its comparisons. Each contender
uses a conjunction of its victories. A binary encoder of
the winning contender takes $O(R^2)$ combined gates.
The total is $S+O(R^2(n+1)(D+1)^3(n+b+1)^4)$.
The input feature wires are shared and membership in $A_{a,b}$
is unnecessary.

The argument also permits label-dependent integer payoffs
$g_j(i,a)$ with $D$ prescribed total sums
$\sum_i g_j(i,f(i))$. The feature on pair $a,b$ is
$g_j(i,b)-g_j(i,a)$, because the baseline payoff from $a$
cancels. If the label-payoff circuits share cost $S$, compute
pairwise differences once before using them in the votes, at
$O(R^2Db)$ gates for subtraction and one more bit per feature.


The alphabet variant also permits an input-dependent allowed set.
Assume each allowed-label predicate is computed by a given circuit
and there is a target using only allowed labels on $A$. Minimize
lexicographically over the feasible targets. For the pair $a,b$,
restrict to the points on which both are allowed and on which the
minimizer chooses $a$ or $b$. A smaller binary representative there
would remain feasible. In the tournament only compare allowed
contenders. The true label beats all of them, so no membership
test for the pair domain is required. Charge the joint cost of
evaluating the allowed-label predicates once.

## A gate-count benchmark

Fix an integer $1\le d\le n$ and let $A=\{x:|x|\le d-1\}$.
Choose arbitrary Boolean labels on $A$ and extend them by zero
to the full cube. The order-$d$ moment profile fixes these labels
uniquely. In fact,

\[
p(x)=\prod_{j=0}^{d-1}(|x|-j)
\]

is a nonnegative polynomial on the Boolean cube of degree at most
$d$ after multilinearization. Its zero set is exactly $A$.
A matching word $w$ has $\sum_xw(x)p(x)=0$, so it vanishes
outside $A$. On $A$, the moments indexed by supports of size
at most $d-1$ form a triangular subset-inclusion system with
unit diagonal. Downward inversion recovers all labels.

There are therefore $2^{|A|}$ profiles with unique Boolean
representatives. A length-$s$ full-binary gate list uses
$O(s\log(n+s+2)+\log(n+s+2))$ bits, including a choice of the
output wire. Since $|A|\le2^n$, counting gives some unique profile
requiring $\Omega(|A|/n)$ gates whenever $|A|/n$ diverges.
For fixed $0<\alpha<1/2$ and $d=\lfloor\alpha n\rfloor$
the lower rate in the exponent is $h_2(\alpha)$. For
$d\ge\lceil n/2\rceil$, $|A|=\Omega(2^n)$ and the bound is
$\Omega(2^n/n)$ even on the full cube.

## Verification scope

Lean checks the new weak learner with address dictionaries, boosting
with the smaller number of rounds, the dictionary and modular vote
circuits, the logarithmic-width majority, exact matching with
arbitrary Boolean feature wires, and the explicit cubic gate bound.
The concrete $20d\le n$ consequence also checks end to end. In that
argument the weighted count gives
$D\,16^{n-d}\le 17^n$, and $17^{10}\le 2\cdot16^{10}$ gives
$D^{10}\le 2^{3n}$. The signed-integer feature variant, the general
entropy asymptotic, the simultaneous alphabet applications and the
counting lower bound are proved in the text.

The standalone certificate retains the accepted Fourier contraction
and boosting infrastructure with attribution. From the repository's
configured Lean package use the pinned Lean version and run
`lake env lean /path/to/CubicMomentSynthesis.lean`.
[Complete Boolean certificate](CubicMomentSynthesis.lean) · [Finite trimming lemma](MomentMassTrim.lean) · [Accepted Lean proof](https://opengoat.com/blob/ff9e8592fd8888882449f6e80d55c9abee48c8809f0a358addb0639aa0e9c4bd)
