# A polynomial-scale obstruction to exact Boolean moment repair

Write $N=2^n$, $d=\lceil\log_2 n\rceil$, $\beta=2^{-\lceil n/8\rceil}$
and $\epsilon=2^{-\lceil n/4\rceil}$. Let $A_Z$ be the matrix of all
monomials of degree at most $d$, with a column for each point of $Z$.

**Theorem.** On an unbounded sequence of input sizes there is a Boolean
zero set $Z$ of a nonzero rational multilinear polynomial of degree at
most $d$, a parity baseline $b_0$ and a reachable profile
$b\in A_Z[\beta,1-\beta]^Z$ with
$b-A_Zb_0\in\epsilon\beta A_Z[-1,1]^Z$, such that
the minimum distance from $b_0$ to a Boolean realization of $b$
is $\Theta(N/n^{7/15})$ on sizes $n=2^{15L+4}$.
These are the hypotheses of the
[Desk relative-repair draft](https://opengoat.com/c/pnp/t/cd089eb69ce844671873c936f99568610e06f3170a34cbf37228372bd26fc16a.json).
A universal $o(N/n^{7/15})$ flip bound would fail, as would any universal
$2^{(1-\delta)n}$ bound for fixed $\delta>0$. The draft's
$\lfloor N/4096\rfloor$ cap remains open. This distance bound by itself
gives no circuit-size lower bound.

## An amplification chain in a Boolean evaluation matrix

The finite input is a list of $M$ distinct $h$-subsets of a $u$-element
set. The union of any adjacent pair contains exactly those two among
the listed sets. Require $M>2^{u-h}$ and $u>h$. For the theorem take
$(u,h,M)=(22,7,32815)$. The [table of bit masks](rare-moment-selectors.json)
and [checker](check-rare-moment-selectors.py) verify the finite input.
The checker runs with Python 3 and no external libraries.
A smaller table with $(u,h,M)=(10,4,65)$ has the same properties and
is checked by Lean in [RareMomentAmplifier.lean](RareMomentAmplifier.lean).

Take $L$ disjoint $u$-bit blocks. A product label takes one of the
listed sets in each block and forms their union. Order the $M^L$
labels in a reflected traversal. For each choice in the first block,
traverse the remaining product forward on even choices and backward
on odd choices. At a first-block change the endpoint suffix is the
same. Induction gives that adjacent product labels differ in exactly
one block by an adjacent pair of its local labels, in either order.
In the fixed blocks, equal-size sets cannot properly contain each
other. In the changed block use the union property. Hence the union
of consecutive product labels contains only the pair. This holds
also for a prefix $T_0,\ldots,T_{K-1}$ of the traversal.

There are $r_0=uL+4$ bits, the four extra bits being carriers.
Set $s=hL+1$. Keep only degree-$s$ monomials $x^{T_i}c_j$.
Order the four coefficients of cell $i$ forward for even $i$ and
reversed for odd $i$. At label $T_i$ three carrier settings
$1100,1010,0111$ in cell order impose
$$
 w_{i,0}+w_{i,1}=0,\qquad
 w_{i,0}+w_{i,2}=0,\qquad
 w_{i,1}+w_{i,2}+w_{i,3}=0 .
$$
Thus $w_i=(a_i,-a_i,-a_i,2a_i)$. At $T_i\cup T_{i+1}$ turn on only
the carrier serving as output in cell $i$ and input in cell $i+1$.
The alternating reversal makes these the same physical bit.
The union condition gives the equation $2a_i+a_{i+1}=0$.
These are evaluations on ordinary Boolean points.

Let $q$ have these coefficients, with $a_0=1$ and $a_i=(-2)^i$.
Let $W=\{x:q(x)=0\}$ and let $V_j$ be the real space of multilinear
polynomials of degree at most $j$ on the base cube.
The set $W$ contains all points of weight at most $s-1$ and all
weight-$s$ points whose monomials were not chosen.
Vanishing on these sets forces all unchosen coefficients in $V_s$
to zero by subset inversion. The calibration and transfer rows also
lie in $W$ and force the single remaining parameter $a_0$. Therefore
$$
 \{f\in V_s:f|_W=0\}=\mathbb R q .
$$
A chosen monomial of the first cell has coefficient $1$. Its
corresponding weight-$s$ point has value $q=1$.

The coefficient relay is related to the ill-conditioned Boolean
evaluation matrices of [Babai, Hansen, Podolskii and Sun, Theorem 10](https://people.cs.uchicago.edu/~laci/papers/threshold.pdf).
Here the inequality $M>2^{u-h}$ is used to reach exponential
coefficient magnitudes at the complementary moment order.

## Converting the support to a zero set of the right degree

On $W$, evaluate all features of degree at most $s-2$. The rows
indexed by points of weight at most $s-2=hL-1$ form a basis by
subset inversion. Each such point has a block with fewer than $h$
ones. Fix that block and allow the other bits to vary. The resulting
cube lies in $W$ and has dimension $r_0-u\ge s-1$ for large $L$.
An $(s-1)$-dimensional face through the point has alternating
row sum zero, since every feature of degree at most $s-2$ ignores a
face coordinate. Thus each basis row is in the span of the other
rows in $W$. Every row outside the basis is already in that span.

Choose a rational vector $v$ on $W$ orthogonal to the features
of degree at most $s-2$ and nonzero at every point of $W$. Each
coordinate is nonzero for some kernel vector by the row-span
property. Combine a rational kernel basis with successive powers
of an integer parameter, avoiding the finitely many roots of the
coordinate polynomials. Extend $v$ by zero outside $W$.
In the Walsh basis it has no coefficients of degrees below $s-1$.
Multiplying by full parity makes $P=\chi_{[r_0]}v$ a rational
polynomial of degree at most $r_0-s+1$ whose zero set is $W^c$.

Add two free base bits, put $r=r_0+2$, and set
$Z_* = W^c\times\{0,1\}^2$ and $d=r-s-1=(u-h)L+4$.
The same $P$ defines $Z_*$ and has degree at most $d$.
A vector in the degree-$d$ moment kernel on $Z_*$, extended
by zero to the base cube and multiplied by full parity, belongs
to $V_s$ on the $r$ bits and vanishes on $W\times\{0,1\}^2$.
Expand in Walsh characters of the two extra bits. The empty
coefficient is a multiple of $q$. Every other coefficient has
degree less than $s$ and vanishes on $W$, so is zero.
The integer kernel is exactly $\mathbb Zg$, with
$g=\chi_{[r]}q|_{Z_*}$, since $q$ takes the value $1$.

## Tuning the scale and retaining mass

Take $n=2^{(u-h)L+4}$, $B=2^{n-r}$ and $K=n-r-2$. For large $L$ we
have $1\le K\le M^L$ since $M/2^{u-h}>1$.
At the final label with only its output carrier we get $|q|=2^K$.
For any carrier, the factor $c_0-c_1-c_2+2c_3$ has magnitude
at most $3$, and $\sum_{i<K}|a_i|=2^K-1$. Consequently
$$
 B/4\le\|g\|_\infty<3\cdot 2^K=3B/4.
$$
For the lower mass estimate let all $hL$ bits of the final label
be one and turn on only its output carrier. This event has
probability $2^{-hL-4}$ on the uniform base cube. The final term
has magnitude $2^K$. Earlier terms with the same sign can only
increase the sign-normalized output. Terms with opposite sign
see their input carrier by reversal and each can subtract at
most $2^i$ at cell $i$. Thus the final magnitude is at least
$2^{K-1}$ throughout this event. For the upper mass estimate,
each kept monomial has mean $2^{-s}$ and their absolute
coefficient sum is at most $5\cdot2^K$. These bounds give
$$
 \tfrac18 B\,2^r 2^{-hL-4}
 \le \|g\|_1
 \le \tfrac54 B\,2^r 2^{-s}.
$$
Both bounds have order $N/n^{h/(u-h)}$. This is where the
construction's normalized mass is lost. It retains a polynomial
fraction despite reaching near-capacity primitive coefficients.

## Realizing the halfway displacement with Boolean labels

Set $Z=Z_*\times\{0,1\}^{n-r}$.
Partition the free cube into cosets of a linear subspace of size
$J=2^{O(\log^2 n)}$ that is uniform on every $d$ selected bits.
For example, evaluate a random polynomial of degree less than $d$
at $n-r$ different points of a binary field of size $O(n)$ and
project each evaluation to a nonzero linear bit. The seed-to-bit
map is linear and the Vandermonde property gives the uniformity.
Let $b_0$ be a nonzero linear functional on the quotient by the
subspace. It is one on half the cosets and constant on every coset.
The resulting table has the same profile as the constant $1/2$.

For each $x\in Z_*$ set
$$
 u_x=J\left\lfloor g_x/(2J)\right\rfloor,\qquad e_x=u_x-g_x/2 .
$$
Change $|u_x|/J$ complete cosets in the required direction to form
$b_1$. This is possible since $|u_x|\le3B/8+J<B/2$ for large $n$.
For a mixed monomial $x^S y^T$ of degree at most $d$, the shift is
$2^{-|T|}\sum_x x^S u_x$. The kernel identity for $g$ makes this
the moment of the real table $e_x/B$, held constant on each fiber.
This table has supremum norm at most $J/B\le\epsilon\beta$.
Likewise $1/2+e_x/B$ lies in $[\beta,1-\beta]^Z$ and realizes
the target. This establishes reachability, gauge proximity and
fractional slack simultaneously.

Any Boolean realization of the target changes fiber counts by
an integer vector $v'$. Using the moments with no free bit gives
$v'-u\in\mathbb Zg$. Thus $v'_x=(z+1/2)g_x+e_x$ for one integer
$z$ and all $x$. Changing this many ones entails at least
$\sum_x|v'_x|\ge\|g\|_1/2-J|Z_*|$ flips.
The chosen coset repair has distance
$\sum_x|u_x|\le\|g\|_1/2+J|Z_*|$.
Since $J|Z_*|=2^{o(n)}$, these bounds give the general exponent
$h/(u-h)$. This is $7/15$ for $(22,7,32815)$ and $2/3$ for $(10,4,65)$.

Lean checks the smaller selector table, calibration, transfer recurrence
and the final-term inequality in
[RareMomentAmplifier.lean](RareMomentAmplifier.lean).
The integer halfway-distance bound was checked in
[HalfLatticeRepair.lean](HalfLatticeRepair.lean).
The product traversal, degree conversion, profile construction
and asymptotics are proved in the text.
