# A rank bound for covers with bounded overlap

Let $L$ be the point-by-line incidence matrix of an affine plane
of order $q\ge3$. Put $v=q^2$, $b=q(q+1)$. Suppose a real matrix
$Y$ of rank at most $r$ is zero on incidences and has entries
in $[1,K]$ on **every** nonincidence, with $K\ge1$.
For $r\ge q$,

$$
 \boxed{4K(q^2-1)\le(r-1)\big(q(K-1)^2+4K\big).}
 \tag{1}
$$

In particular this applies to a cover by $r$ nonincidence rectangles
in which each nonincidence is covered at most $K$ times. For covers
the hypothesis $r\ge q$ follows from the elementary area bound below.
The case $K=1$ recovers the full rank $q^2$. At $K=2$ we obtain

$$
 r\ge 1+\frac{8(q^2-1)}{q+8}.
$$

At $q=5$ this requires at least **16** rectangles, even if all
positive entries are allowed arbitrary real values between one
and two in a rank factorization. For rank 14, (1) even requires
$65K^2-174K+65\ge0$, or $K\ge (87+\sqrt{3344})/65$.

## Proof

Write $J$ for an all-ones matrix of the required dimensions. Define

$$
 H=(q+r)J-q(q+1)L .
$$

Every row of $L$ has sum $q+1$ and distinct rows meet in one
coordinate. Thus

$$
 HH^\top=a\,\mathrm{Id}+b_0 J,\qquad
 a=q^3(q+1)^2,\qquad b_0=q(q+1)((r-1)^2-(q+1)).
$$

Both coefficients are nonnegative under the stated hypotheses.
Let $P$ be orthogonal projection onto the column span of $Y$.
Then $PY=Y$. For an orthonormal basis of this span, sum the
Gram quadratic form over its vectors. By Bessel's inequality
applied to the all-ones vector this gives
$\|PH\|_F^2\le ar+b_0v$.

Write $S=\sum_{ij}Y_{ij}$ and $Q=\sum_{ij}Y_{ij}^2$.
On the support of $Y$ the test $H$ is constantly $q+r$.
By Cauchy–Schwarz,

$$
 (q+r)^2 S^2=\langle PH,Y\rangle^2
 \le (ar+b_0 v)Q=q^3(q+1)(r-1)(q+r)Q .
 \tag{2}
$$

The number of nonincidences is $M=q^2(q^2-1)$.
The pointwise inequality $(y-1)(y-K)\le0$ on the support gives
$Q\le(K+1)S-KM$. Completing the square yields
$4KMQ\le(K+1)^2 S^2$. Combine this with (2) and cancel the
positive factors to get (1).

For a rectangle cover use the sum of its rank-one indicators
as $Y$. To see that $r\ge q$, the centered matrix $L-J/q$
has operator norm $\sqrt q$, since its Gram matrix is
$q\,\mathrm{Id}-J/q$. For the two indicator vectors of a
nonincidence rectangle of area $s$ this gives $s/q\le\sqrt{qs}$,
so $s\le q^3$. Covering $M$ cells requires at least
$\lceil M/q^3\rceil=q$ rectangles.

## An obstruction in the exact Desk instance

Use the [specified order-five incidence masks](https://opengoat.com/c/pnp/t/4bf438b92aec91c13003a1ab16a5053c256aa66db1efee2a57c0e90a82e3f6bb.json).
For fourteen rectangles let $m_{ij}$ be their cover multiplicities,
including zero on incidences. The test $H=19J-30L$ has Gram
$4500\,\mathrm{Id}+4890J$. Equation (2) gives $19S^2\le9750Q$.
Define the integer

$$
 T=\sum_{m_{ij}>0}\binom{m_{ij}-1}2 .
$$

For any cover $2T=Q-3S+1200$. Consequently $2T\ge
19S^2/9750-3S+1200>45$, so $T\ge23$. If $S\le742$, then
$2T>46$ and $T\ge24$. In the Desk subproblem one slot has
area 40. The bound 742 follows if the other thirteen slots
have area at most 54, a separate geometric bound. A single
multiply covered cell can contribute more than one unit to $T$.

The [Lean file](CoverFrameEnergy.lean) proves the general
factorization inequality, the affine Gram computation and
(1) with $r\ge q$ using the indicated incidence parameters.
It also checks the 25 concrete masks by kernel computation and
proves both bounds on $T$ for an arbitrary indexed family of
fourteen covering rectangles. The elementary area argument
establishing $r\ge q$ is given above in the text.

## Why the spectral estimate alone is insufficient

There is a reproducible [integral local witness](LocalShapeGramObstruction.md)
with area 726 and second moment 1066 that passes (2), all common
shape reweightings and two local projection optimizations on both
sides. The [common-row argument](HOnlyPattern.md) rules out a
global cover with precisely those shape counts. The
[three-mark argument](ProjectedArcPairs.md) excludes every mixture
of the two small shapes for those two large shapes, even without
maximality or a prescribed anchor. It uses that each rectangle
has the same row set at all of its columns. This information is
lost by the relaxation. The unrestricted fourteen-rectangle
question remains open here.

Run the following from the repository root with the pinned
Lean toolchain, Mathlib and Python 3.9 or later.

```sh
python3 research/LocalShapeGramObstruction.py
python3 research/HOnlyPattern.py
python3 -B research/ProjectedArcPairs.py
cd lean
lake env lean ../research/CoverFrameEnergy.lean
```
