# A local relaxation of the fourteen-rectangle problem in AG(2,5)

Consider the 25 points and 30 lines of the affine plane over
$\mathbb F_5$. A rectangle consists of point and line sets $(P,T)$
with no incidence between them. It is maximal if each set consists
of all objects avoiding the opposite set. Write $x=|P|$, $y=|T|$.
The target is to cover all 600 nonincidences. The
[Desk question](https://opengoat.com/c/pnp/t/4bf438b92aec91c13003a1ab16a5053c256aa66db1efee2a57c0e90a82e3f6bb.json)
specifies fourteen maximal rectangles, one particular $(6,9)$
rectangle, a $(10,4)$ rectangle, and at least three memberships
at every point and line.

**Result.** The local conditions below admit an integral solution.
This remains true after imposing the centered projection bounds,
the rank bound for all common shape weights, and the uncentered
projection bounds with weights optimized separately at each
point or line. These tests alone cannot exclude fourteen rectangles.
The [common-row argument](HOnlyPattern.md) rules out every global
cover with exactly these shapes. Thus this relaxation has an
integral solution even for a shape list that cannot occur.

## The precise relaxation

The witness uses the following slots, each labelled by its shape
and a copy index within that shape.

| Shape index | $(x,y)$ | Slots | Point memberships | Line memberships |
|---|---|---:|---:|---:|
| 0 | $(6,9)$ | 9 | 54 | 81 |
| 1 | $(10,4)$ | 1 | 10 | 4 |
| 2 | $(5,10)$ | 3 | 15 | 30 |
| 3 | $(10,5)$ | 1 | 10 | 5 |

The relaxation keeps the existence of the two required shapes.
It forgets the specified position of the first rectangle.

* At each point choose at least three distinct slots and realize
  them by maximal rectangles of the specified shapes through that
  point. Their line sets must cover all 24 lines missing the point.
  At each line make the dual choice, covering its 20 external points.
* A slot of shape $(x,y)$ must be used at exactly $x$ points and
  $y$ lines. The witness assigns the slots of each shape cyclically
  on each side. At a vertex the number of uses of each shape is at
  most its slot count, so no slot repeats there.
* At each nonincidence in a local choice record the multiset of
  shapes covering it. Require the entire histogram of these
  multisets over the 600 entries to agree between the two sides.
  Matching is by shape and multiplicity. The relaxation forgets
  the positions of the entries and the individual slot labels
  within each multiset.

These conditions are necessary for a cover with the stated shape
counts. In a global cover the rectangle for each slot must have
one fixed footprint on both sides. In the relaxation its geometric
realization can be chosen independently at different vertices.
The affine group is transitive separately on points and on lines,
so the geometric data for a single vertex can always be checked
at point 0 or line 0. All local realizations in the witness use
distinct rectangles at the same vertex.

The sizes of the local families have the following distribution.

| Side | Degree 3 | Degree 4 | Degree 5 |
|---|---:|---:|---:|
| Points | 12 | 12 | 1 |
| Lines | 3 | 24 | 3 |

The common histogram contains 516 cells covered once, 44 twice,
38 three times and 2 four times. For a multiplicity $m$ write
$S=\sum m$ and $Q=\sum m^2$. Thus $S=726$ and $Q=1066$.

## 1. Centered local projections

Write $I$ for the point by line incidence matrix and $J$ for an
all-ones matrix of the indicated dimensions. Put $C=I-J/5$.
Each point belongs to six lines, each line has five points, and
any two distinct points share one line. Hence

$$
 CC^\top=5\,\mathrm{Id}_{25}-J_{25}/5.
$$

In particular $C$ has 24 singular values $\sqrt5$ and annihilates
the constant vector on either side.

For a point $p$ let $W_p$ be the span of the centered line-set
indicators of its local rectangles. Centering a vector subtracts
its mean from every coordinate. Let $\gamma_p$ be the squared
norm of the projection of $I_{p,*}$ onto $W_p$. Using $C_{p,*}$
gives the same number. In a global cover all these spaces lie in
one space $W$ spanned by the fourteen centered indicators.
Writing $\Pi_W$ for its orthogonal projection gives

$$
 \sum_p\gamma_p\le \|C\Pi_W\|_F^2\le5\dim W\le70.
$$

Transposing the matrix gives $\sum_l\gamma_l\le70$ for lines.

## 2. A common rank bound and common shape weights

For every real matrix $Z$ of rank at most 14 supported on
nonincidences, including signed weights, one has

$$
 19\langle Z,J\rangle^2\le9750\|Z\|_F^2.
 \tag{1}
$$

To see this put $\lambda=13/\sqrt6$ and
$Y=-C/\sqrt5+\lambda J/\sqrt{750}$. Its singular values
are $\lambda$ and 24 copies of one, since the two summands
have orthogonal row and column spaces. If $\Pi$ projects onto
the row space of $Z$, then
$\langle Z,Y\rangle=\langle Z,Y\Pi\rangle$. The squared
Frobenius norm of $Y\Pi$ is at most $\lambda^2+13$ by summing
the largest fourteen squared singular values. On the support
of $Z$ each entry of $Y$ equals
$1/(5\sqrt5)+\lambda/\sqrt{750}$. Cauchy–Schwarz now gives (1)
because

$$
 \frac{(1/(5\sqrt5)+\lambda/\sqrt{750})^2}{\lambda^2+13}
 =\frac1{750}+\frac1{1625}=\frac{19}{9750}.
$$

Taking $Z$ equal to the sum of the fourteen rectangle indicators
gives $19S^2\le9750Q$. More generally choose one arbitrary real
weight per shape and use it for every rectangle of that shape.
For each cell let $v$ record the four shape counts there and write
$a=\sum v$, $G=\sum vv^\top$. With common weights $w$,
the two quantities $\langle Z,J\rangle$ and $\|Z\|_F^2$ are
$a^\top w$ and $w^\top G w$. The common histogram gives

$$
 a=(486,40,150,50)^\top,\qquad
 G=\begin{pmatrix}
 634&12&45&30\\
 12&40&0&0\\
 45&0&168&0\\
 30&0&0&50
 \end{pmatrix}.
$$

Each shape occurs alone on some cell, so $G$ is positive
definite. The maximum quotient over all nonzero common shape
weights is

$$
 a^\top G^{-1}a=\frac{83301810}{168097}
 \simeq495.558 < \frac{9750}{19}.
$$

## 3. Uncentered local projections

For each point let $U_p$ be the span of the uncentered indicators
of its local line sets. Define $\sigma_p=\|\Pi_{U_p}\mathbf1\|^2$.
Use these projected vectors as rows of $Z$. In a global cover
$Z$ has rank at most 14 because all rows lie in the span of the
fourteen line-set indicators. Each row vanishes at the incident
lines. Orthogonality of the projection implies

$$
 \langle Z,J\rangle=\|Z\|_F^2=\sum_p\sigma_p .
$$

Consequently (1) gives $\sum_p\sigma_p\le9750/19$. The same
argument on columns gives $\sum_l\sigma_l\le9750/19$.
The point test allows arbitrary real coefficients separately for
each rectangle at each of its points. Indeed it optimizes the
quotient $\langle Z,J\rangle^2/\|Z\|_F^2$ in the direct sum of
the local row spaces. The line test gives the dual optimization.

The two types of local projections also satisfy an exact identity.
At a vertex with $n_0$ opposite objects, where $n_0=30$ or $25$,
every vector $u$ in the uncentered local span is supported on
nonincidences. Its centered version has squared norm
$\|u\|^2-\langle u,\mathbf1\rangle^2/n_0$ and has inner product
$-\langle u,\mathbf1\rangle/5$ with the incidence vector.
Maximizing over the span gives

$$
 \gamma=\frac{\sigma}{25(1-\sigma/n_0)}.
$$

The denominator is positive since the incidence vector has
nonempty support and the uncentered local span vanishes there.

## Verification

| Side | Centered sum, bound 70 | Uncentered sum, bound $9750/19\simeq513.158$ |
|---|---:|---:|
| Points | 63.970019 | 509.402315 |
| Lines | 64.907438 | 511.310742 |

[LocalShapeGramObstruction.py](LocalShapeGramObstruction.py)
contains the original incidence masks and the complete local
witness. Run it with Python 3 with assertions enabled. It uses
only the standard library. Each line of the witness gives a
repetition count, the side (1 for a point, 0 for a line), and
the point and line masks of the local rectangles. The script
checks both maximality equalities, full local coverage, slot counts
and labels, and equality of all shape-multiset frequencies.
It independently computes the two local projections by rational
Gram–Schmidt and checks their identity. It checks the common
shape Gram matrix, its optimum and the aggregate inequalities
using exact fractions. Only displayed decimal values are rounded.
The spectral deductions above are text proofs.
