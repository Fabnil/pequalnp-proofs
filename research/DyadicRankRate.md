# A faster rate for sublinear degree via subspace derivatives

Use the matrix and sampling model of [DyadicLiftRank.md](DyadicLiftRank.md).
In particular, $N=2^n$, $D=\sum_{i=0}^d\binom ni$,
$B=\binom nd$, $A=D-B$, $\alpha=d/n$, and $L=\log_2(1/\alpha)$.
The $D$ sampled columns are independent draws with replacement.
Write $R$ for their real corank.

**Theorem.** For $2\le d=o(n)$, uniformly for integers $1\le t\le n/100$,

$$
\Pr[R\ge t]\le (C\sqrt{\alpha L})^t+e^{-\Omega(n)},\qquad
\mathbb E R=O(\sqrt{\alpha L}).
$$

All constants are absolute. For example, $d=\lfloor n^{2/3}\rfloor$
gives a singularity probability of $O(n^{-1/6}\sqrt{\log n})$.
For small degrees the [influence bound](GrowingDegreeRealRank.md)
can still be stronger. The two estimates give the minimum of
their respective bounds.

Two ingredients allow more differencing levels in the proof of
the lift lemma. A family of pairwise independent shifts can be
described using its generators. For the larger number of levels,
the mask estimate needs an exponentially small error, obtained by
conditioning on all but two entries of a random $d$-set.

## 1. Binary word compression

As in equation (3) of [DyadicLiftRank.md](DyadicLiftRank.md),
let $0<\beta\le1$ and $0<\rho<1/2$. Put

$$
r=\left\lceil\log_2\left(1+\frac{2}{\rho\beta^2}\right)\right\rceil .
$$

The number of binary multilinear polynomials $p$ of degree at most $d$
with $|\mathbb E_x(-1)^{p(x)}|\ge\beta$ is at most

$$
2^{1+r(A+n)+n+H_2(\rho)D}.
\tag{1}
$$

Choose $r$ independent uniform vectors $h_i\in\mathbb F_2^n$.
For each nonzero $u\in\mathbb F_2^r$ form
$h_u=\sum_i u_i h_i$. Each shift is uniform. Two distinct nonzero
coefficient vectors are linearly independent, so the corresponding
shifts are independent. This holds without conditioning on the
linear independence of the $h_i$.

For each fixed $x$, the $2^r-1$ derivative signs
$(-1)^{p(x+h_u)+p(x)}$ have common mean $b_p(-1)^{p(x)}$ and
their average has variance at most $1/(2^r-1)$. By Chebyshev,
the average, with sign corrected for the sign of $b_p$, predicts
$(-1)^{p(x)}$ with error probability at most
$1/((2^r-1)\beta^2)\le\rho/2$. Use a fixed tie rule. Averaging
over $x$ gives some choice of generators with error fraction at
most $\rho$ on the cube.

It suffices to record the $r$ generators and the $r$ basic
derivatives $\Delta_{h_i}p$ over $\mathbb F_2$, each of degree
at most $d-1$. Indeed

$$
\Delta_{a+b}p(x)=\Delta_a p(x)+\Delta_b p(x+a)
$$

by cancellation, so the decoder knows all derivative signs for
the prescribed combinations. This costs $r(A+n)$ bits. Recording
the bias sign, the center of a translated information ball and at
most $\rho D$ corrections on it gives (1), by the same information
set argument as in the companion note.

For a fixed unit-modulus phase $w$ and $0<c\le1$, the number of
$p$ with $|\mathbb E_x w(x)(-1)^{p(x)}|\ge c$ is therefore bounded
by $(2/c^2)$ times (1) with $\beta=c^2/2$. This follows from the
maximal separated subfamily argument of equation (4) there.

## 2. More differencing levels

Take

$$
k=\left\lfloor\tfrac12(L-\log_2 L)\right\rfloor-8,\qquad
M=2^k,\qquad \epsilon=1/M,\qquad
c=\epsilon^{M/2}/2=2^{-1-kM/2}.
$$

Eventually $k\ge1$ and $k\to\infty$. We have

$$
k M^2\alpha\le 2^{-17},\qquad
1/M\le 512\sqrt{\alpha L}.
\tag{2}
$$

As in [DyadicLiftRank.md](DyadicLiftRank.md), suppose that some
integer lift $f$ of a binary polynomial $g$ has
$|\mathbb E_x e_j(f(x))|\ge\epsilon$ for a level $1\le j\le k$,
where $e_j(u)=\exp(2\pi i u/2^j)$. After $j-1$ independent XOR
differences, the absolute bias at level $j$ is at least $c$
with probability at least $c$, by the iterated squared-bias
identity. The top-degree phase now depends only on $g$ on the
mask of $d$-sets meeting each of these shifts in odd size.

We claim that the probability the mask has fewer than $2^{-j}B$
members is $o(c)$. Write the shifts as $z_1,\ldots,z_{j-1}$.
For $u\in\mathbb F_2^{j-1}$ form $z_u=\sum_i u_i z_i$ and let

$$
b_u=\mathbb E_{|S|=d}\prod_{i\in S}(-1)^{(z_u)_i}.
$$

Expanding the product of the odd-intersection indicators gives
the exact mask density

$$
2^{1-j}\left(1+\sum_{u\ne0}(-1)^{|u|}b_u\right).
\tag{3}
$$

For each nonzero $u$, the vector $z_u$ is uniform. Set
$\lambda=1/(16\sqrt M)$. By Hoeffding and a union bound, except
with probability at most $2M\exp(-n/(512M))$, all the sign sums
$\sum_i(-1)^{(z_u)_i}$ for nonzero $u$ have magnitude at most
$\lambda n$. This exceptional probability is $o(c)$ because
(2) gives $n/(512M)\ge256d\,kM$.

On this event expose the first $d-2$ coordinates in a uniform
ordered sample of $d$ distinct indices. Among the remaining
$m=n-d+2$ signs, the sum $w$ has $|w|\le\lambda n+d\le2\lambda n$
eventually, since $\alpha=o(\lambda)$. The conditional expectation
of the product of the two final signs is exactly

$$
\frac{w^2-m}{m(m-1)} .
$$

This follows by subtracting the $m$ diagonal terms from the
square of the sign sum. The first $d-2$ signs contribute a
multiplier of absolute value one. Since $m(m-1)\ge n^2/8$,
we have

$$
|b_u|\le 32\lambda^2+8/n\le1/(4M)
$$

for all sufficiently large $n$, as $M=o(n)$. In (3) there are
fewer than $M$ nonzero terms. Thus the mask has at least
$2^{-j}B$ members. For $j=1$ it is the entire family of $d$-sets.
This proves the claim and ensures the existence of a shift tuple
with both the required mask size and bias.

## 3. Simultaneous lift bound and corank

As before, a fixed tuple leaves at most $2^{jA}$ possible
lower-degree phases, covering all integer lifts. The list bound
in Section 1 controls the surviving top-degree parity bits for
each such phase. The other parity bits are free. The union over
levels and shift tuples therefore bounds the exceptional fraction
of parity vectors by

$$
k\,2^{kn+kA}(2/c^2)
2^{1+r(A+n)+n+H_2(\rho)D-B/M}.
\tag{4}
$$

Take $\rho=2^{-2k-6}$, $\beta=c^2/2$. Then
$r=2k+14+2kM\le4kM$ eventually. The consecutive binomial ratios
give $A/B\le d/(n-2d+1)\le2\alpha$ and
$n/B\le2/(n-1)\le2\alpha$. Hence by (2)

$$
r(A+n)/B\le16kM\alpha\le 2^{-13}/M.
$$

Also $H_2(\rho)=o(1/M)$,
$k(A+n)/B=O(k\alpha)=o(1/M)$, and
$\log_2(k/c^2)=O(kM)=o(B/M)$, the latter using
$B\ge\binom n2$ and (2). Thus (4) is at most $2^{-B/(2M)}$
eventually.

Outside this exceptional family the cyclic Fourier argument of
[DyadicLiftRank.md](DyadicLiftRank.md) applies simultaneously to
every lift and all odd multiples of it, so any exact integer zero
set has density at most $2/M$. The kernel transfer and deletion
argument there gives

$$
\Pr[R\ge t]\le (8/M)^t+e^{-\Omega(n)}
+8^t\left(2^{-2n}+e^{D^{-2}}2^{-B/(2M)}\right).
$$

Since $B/M\gg n$ with $(B/M)/n\to\infty$, the last term is
exponentially small for $1\le t\le n/100$. Equation (2) gives
the stated probability bound, for example with $C=4096$.
The expected corank follows by summing the geometric tail and
using $D=2^{o(n)}$ beyond $\lfloor n/100\rfloor$, as in the
companion proof.

This note is a text proof. The finite rank-transfer checks are
described in [GrowingDegreeRealRank.md](GrowingDegreeRealRank.md).
