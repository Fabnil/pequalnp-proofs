# Deterministic rounding for the strengthened 3-coloring algorithm

The band and nested-core algorithm of Deguchi, Kawarabayashi, Yoneda and
Yoneda can be made deterministic while retaining its bound of
$O(n^{0.1537})$ colors on promised 3-colorable graphs. Its progress
guarantee needs one-sided bounds on local-winning probabilities. A
deterministic projection and a polynomial-size grid provide these
bounds even when the argument for the winning probabilities must use
the original, high-dimensional vectors.

This note proves the replacement for Gaussian sampling, and uses the
geometric and numerical lemmas of [Deguchi et al., v1](https://arxiv.org/html/2610.35859v1)
and the dense progress of [Kawarabayashi, Thorup and Yoneda](https://arxiv.org/abs/2406.00357).
The new algorithm is uniform in the bit model. Its polynomial degree is
very large. The result also supplies a deterministic route to the
weaker [KT17 ratio card](https://opengoat.com/c/pnp/t/6d1b504f930f8aca739b06bfa16efc8650e934042e3851a8c510629ebf9c1245.json).

## One grid for all induced cores

Let $G=(V,E)$ have $n$ vertices. Let $v_x$ be unit vectors with
$\langle v_x,v_y\rangle\le0$ for every edge, in polynomial dimension
and available to polynomial precision in polynomial bit time.
For $x$ in an induced core $F\subseteq V$, write $p_F(x)$ for
the probability that $x$ is a Gaussian local maximum, meaning its
score beats all its neighbors in $F$. For every fixed $\tau>0$,
there is a deterministic polynomial-bit-time algorithm giving a
list of rational directions and positive rational weights. Each
direction orders the vertices by rational scores. Ties use a fixed
vertex order, so the local maxima in any core form an independent set.
If $q_F(x)$ is the fraction of total weight on directions selecting
$x$, then for all sufficiently large $n$,
$$
 q_F(x)\ \ge\ n^{-\tau}\bigl(p_F(x)-5n^{-5}\bigr)
 \quad\text{for all }F\subseteq V,\ x\in F.
$$

Choose a sufficiently accurate rational approximation $\widehat v_x$
to each vector. Apply a deterministic Johnson–Lindenstrauss map
$A$ to the list of these vectors, all edge differences, and the
sums of pairs of outward differences at every vertex. The list has
polynomial size. The construction in the [ordinary-vector proof](kt17-deterministic-grid-rounding.md#an-explicit-bit-algorithm-for-the-dimension-reduction-step)
uses only rational input vectors. Computing the sums before the
normalizations handles even tiny or zero sums with ordinary rational
arithmetic. The map has $d=O(\log n)$ rows. Write $z_x=A\widehat v_x$;
its common scale $1/\sqrt d$ can be dropped when comparing scores.

For each non-isolated $x$, compare the standard normal variables
indexed by its neighbors
$$
 X_y=\frac{\langle g,v_y-v_x\rangle}{\|v_y-v_x\|},
 \qquad
 Y_y=\frac{\langle g',z_y-z_x\rangle}{\|z_y-z_x\|}.
$$
The Gaussian $g$ is in the original dimension and $g'$ is
in the projected dimension. Every original edge length lies in
$[\sqrt2,2]$. Accuracy of the rational approximations and
the squared-length guarantees make the two covariance matrices
entrywise close to any fixed accuracy $\delta>0$. To see this,
polarize using the preserved lengths of the two differences and
their sum, then divide by the respective norm products. The
products are bounded below, and the relative errors can be as
small as any fixed constant. The projected vectors can also
satisfy $\bigl|\|z_x\|^2-1\bigr|\le1/16$ and
$\|z_x-z_y\|^2\ge15/8$. If $u=z_x/\|z_x\|$, these bounds give
$$
 \left\langle u,\frac{z_y-z_x}{\|z_y-z_x\|}\right\rangle\le-\frac12.
$$
This is the inward direction used below.
[Lean checks the inward margin and covariance arithmetic](GaussianProjectionTransfer.lean).

Fix an arbitrary core, and restrict these two Gaussian vectors to the
neighbors in that core. Let $a=\sqrt{1-\delta}$ and $b=\sqrt\delta$.
Add independent standard Gaussians $\xi_y$ to the first vector and a
common standard Gaussian $\xi$ to the second, all noises independent
of the original vectors. Then $aX_y+b\xi_y$ and $aY_y+b\xi$ both have
variance one and the latter has at least the former's off-diagonal
covariances. [Slepian's inequality](https://doi.org/10.1002/j.1538-7305.1962.tb02419.x)
with $t=\sqrt{12\log n}$ gives
$$
 \Pr\!\left(\max_y(aY_y+b\xi)\le bt\right)
 \ \ge\ \Pr\!\left(\max_y(aX_y+b\xi_y)\le bt\right)
 \ \ge\ p_F(x)(1-n^{-5}).
$$
For the second inequality, use $X_y\le0$ for all $y$ and
$\xi_y\le t$ for all $y$. Omitting the event $\xi<-t$ leaves
$\max_y Y_y\le2bt/a$ with probability at least $p_F(x)-n^{-5}-n^{-6}$.
The inequalities for $X$ can be weak since every edge difference is
nonzero and ties have probability zero.

Let $\ell=\lceil\log_2 n\rceil$. In the small dimension enumerate
the centers of mesh-$h$ lattice cells in a ball of radius
$R\sqrt\ell$, as in the ordinary-vector proof. The mesh $h>0$ is
fixed independent of $n$. The cells have circumradius
$e=h\sqrt d/2$. Choose the fixed $R$ so that the Gaussian mass
outside radius $R\sqrt\ell/2$ is at most $n^{-6}$. Also discard
points with $|\langle g',u\rangle|>t$, a loss of at most $2n^{-6}$.
The remaining event has probability at least $p_F(x)-5n^{-5}$.

Translate this event by $s u$ for $s=4bt/a+4e$. In every neighbor
comparison, the inward bound gives a lead of at least $2e$
after this translation. Rounding to a lattice center loses at most
$e$, so the center strictly selects $x$. For sufficiently small
$\delta,h$ the centers lie within the enumerated ball, by the
radius bound on $g'$. On the event being translated, the Gaussian
density changes by a factor at least $\exp(-s t-s^2/2)$.
For $s_0=4bt/a$ the exponent $s_0t+s_0^2/2$ is
$O(\sqrt{\delta}\,\log n)$. Choose $\delta$ first to make this
at most $(\tau/4)\log n$. After the dimension bound and $R$
are fixed, choose $h$ to absorb the terms involving $e$
and the within-cell density loss. The exact rational weights
$(1-\|z\|^2/(2M))^M$ lose at most one more factor of $\exp(-1)$
in comparing their normalized mass to the continuous cell mass,
as proved in the ordinary-vector note. All losses fit within
$n^{-\tau}$ for sufficiently large $n$. An isolated vertex has
both probabilities one. The proof applies to every core with
the same projected vectors, directions and weights.

An angular margin is essential to this particular argument. Consider
three normals with horizontal components at angles $0,2\pi/3,4\pi/3$
and a common vertical component $-c$ with $c>0$ small. The strict
joint cone contains an open neighborhood of the upward axis. Projection
onto the horizontal plane preserves each squared normal length and
each squared pairwise sum to relative error $O(c^2)$. Yet the
projected normals sum to zero, so the strict joint cone is empty.
A nearby covariance matrix by itself does not give the claimed
probability bound at threshold zero.

The candidate count is polynomial because the integer centers have
$\ell_1$ norm $O(\log n)$, with a constant depending on $h,R,d/\ell$.
The norm bound yields the [checked binary encoding](LatticeBall.lean)
of length $O(\log n)$. Centers and their rational weights can be
enumerated with polynomially many bit operations. Only rational
scores enter the maximum comparison.

## Replacing both uses of randomness in SparseProgress

For the parameters in Table 3 of Deguchi et al., let
$\beta=0.692601$, $a_0=(1-\beta)/2=0.1536995$,
$\delta_0=n^{-a_0}$, and $T=\lceil n\delta_0/(100\ell^4)\rceil$.
The algorithm considers its bands before starting the main core loop.
Both steps can use the probability bound above, while the geometric
argument continues to use the original vectors.

For the main core loop, let $\lambda=n^{-\tau}$. At each level,
return a grid independent set of size at least $\lambda T/2$ if one
exists. If every grid set is smaller, delete vertices with
$q_F(x)\ge\lambda\delta_0/2$. The weighted average of the grid-set
sizes is $\sum_x q_F(x)$. Thus fewer than $T/\delta_0$ vertices
are deleted in each round. Over $\ell$ rounds this is $o(n)$.
For sufficiently large $n$, any vertex with $p_F(x)\ge\delta_0$
exceeds the deletion threshold. The final core is nonempty and
every survivor at every level has original probability
$p_F(x)<\delta_0$. Those are the core hypotheses in the contradiction
proof of Lemma 46. The weights and the comparisons of thresholds
can be computed with rational and integer arithmetic, since all
power exponents used by the algorithm are fixed rationals.

For the band loop, the input to the internal rounding is the
ordinary vector $k$-coloring of Lemma 35, on some $M\le n$
vertices. The parameters $k,\beta'$ range over the finite grids
specified in Section 5.2. In the low-degree regime of Appendix A,
Lemma 50 gives the pointwise lower bound $p_*$ used to show
existence of a local-max set of size at least
$\lfloor Mp_*/2\rfloor$. The weighted mean of grid-set sizes
gives at least $M^{-\tau}\lfloor Mp_*/2\rfloor$ once
$5M^{-5}\le p_*/2$. In the high-degree regime, use the source
threshold $\delta_{\rm band}=M^{-(k-2)\beta'/(2+k\beta')}$
times its inverse polylogarithm and its target $T_{\rm band}$.
The same deletion argument keeps a nonempty core with every
survivor below the source threshold. Lemmas 51 and 56 and
the cover contradiction in Lemma 32 force an independent set
of size at least $M^{-\tau}T_{\rm band}/2$.

There is one finite small-size cutoff for all the band parameters.
Below it, compute an independent set of maximum size by exhaustive
search. Empty bands are ignored. The bounds above give at least
$M^{-\tau}/2$ times the guarantee used in the proof of Lemma 35.
Adding any isolated vertices as in that lemma retains at least
$n^{-\tau}/2$ times the former band guarantee, including those
isolated vertices. Hence if a band fails the new target
$n^{-\tau}T/2$, the original numerical lower bound on its
rounded size is strictly below $T$. In particular, in a
positive band the isolated set has size less than $T$.
These are exactly the two size estimates needed in Lemma 37.
Its capacity bound on every band therefore follows unchanged.

If both deterministic loops fail, the capacity bound on every
band and the original local-maximum probability bound on every
survivor hold simultaneously. Lemma 46's lifting contradiction
then applies to precisely the same original vectors and
Gaussian analysis. The sets chosen by the loops are fixed
when that analysis draws its Gaussian. Thus the deterministic
procedure returns an independent set of at least
$n^{1-a_0-\tau-o(1)}$ vertices on every promised graph of
maximum degree at most $n^\beta$. The loops do not compute any
of the neighborhood tail or lifting functions in the proof.

## Bit model and final color bound

Use BuildVector from Appendix B with a rational tolerance
$2^{-5n}$, at most the paper's $e^{-3n}$. The ellipsoid
runs in bit time polynomial in $n$ because its inner
radius has a polynomial bit-length exponent. Its outer
oracle only checks the bands of the current Gram matrix,
at most $O(n\log n)$ of them, despite the exponentially
many subset inequalities used to define the inner convex
body. Each auxiliary $\Theta_m$ SDP, $m\in\{1,2\}$, has
an explicit strictly feasible point in the affine space of
its Gram equalities. For $q=m|S|$ and
$\zeta=1/(4(q+1))$, use the anchor block $1$, the
anchor-to-coordinate entries $\zeta$, and the remaining
block $\zeta I_q$. Its minimum eigenvalue is at least
$\zeta/2$ and the complement inequalities have slack
at least $1/2$.
[Lean checks these quantitative interior bounds](ThetaFeasibility.lean).

Both the band assignment and the retained-mass comparisons can
use rational Gram entries and rational band endpoints. Rational
PSD separation and rational Gram factorization followed by
square-root approximation give the vector approximations needed
by the grid. Normalizations in the positive bands have mass
bounded away from zero and one after removing isolated vertices.
In the negative bands the retained mass is bounded away from
zero. These margins follow from the witness inequalities in
Lemma 35. Appendix B.2 continues to justify the approximation
of the high-dimensional Gaussian analysis using the actual
BuildVector output. The projected vectors are used to enumerate
independent sets; they never stand in for the SDP data in that
analysis.

With the fixed choice $\tau=10^{-7}$, let
$\alpha=a_0+\tau<0.1537$. The dense wrapper at
cutoff $n^{1-2\alpha}$ can use this sparse procedure since
$1-2\alpha<\beta$. It gives a proper coloring with
$n^{\alpha+o(1)}=O(n^{0.1537})$ colors. As usual the finitely
many graph sizes below the large-size cutoff can use exhaustive
search. The input is a promised $n$-vertex 3-colorable graph
given by its $n^2$ adjacency bits. All operations on the
input and rational data run in a fixed polynomial in this
size, with no randomness or advice.

Lean checks the new inward margin, polarization bounds,
covariance order after adding noise, exponent arithmetic,
the earlier grid and core bounds, and the auxiliary SDP
interior bound. Slepian's comparison and the literature's
Gaussian lifting, interval certificate in Appendix C, and
dense progress enter as cited results. The combined bit algorithm is justified in the text.
A checked TM2 compiler and a Lean development of the cited
results remain separate obligations.
