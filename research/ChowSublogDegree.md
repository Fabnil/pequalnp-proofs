# Exact Chow compression below one third of the logarithmic order

Fix constants $0<c<1/3$ and $\eta>0$. For all sufficiently large $n$,
for every integer $0\le d\le c\log_2 n$ and every Boolean table
$z:\{0,1\}^n\to\{0,1\}$, there is a table $w$ with all the same
AND moments through degree $d$ which has a full-binary circuit of size
at most $\eta\,2^n/n$. There is no interior hypothesis on the profile.
In particular, taking $\eta<1/64$ meets the size target of
[the Desk moment question](https://opengoat.com/c/pnp/t/9df9d6d823288ee0355f4660c8731c175edb80152cf69febd72ad115d29da883.json)
at these lower orders. The order $\lceil\log_2 n\rceil$ of that
question remains outside the range proved here.

Throughout, upper bounds are uniform over the target table.
All circuits are nonuniform. The proof does not require a
polynomial-time procedure for finding the circuits.

## Two compilation facts

Write $M_f=\sum_{j\le d}\binom f j$, and use the normalized uniform
measure on any cube with $f$ free coordinates. For the degrees under
consideration, $M_f\le(f+1)^d=2^{O(\log^2 n)}$. First, a profile on this
cube with a fractional witness in $[\epsilon,1-\epsilon]$ for
$\epsilon\ge512 M_f^6/2^f$ has a Boolean realization of size
$\operatorname{poly}(f,M_f)$. This is the
[parity-bank interior theorem](ParityBankMomentRepair.md). Its proof
requires $M_f=2^{o(f)}$, rather than any particular value of $d$,
and uses a parity on more than $d$ free coordinates.

A polynomial threshold function of degree at most $d$ on $f$ bits
also has size $\operatorname{poly}(f,M_f)$, including an exact
choice of zero as the negative label. To see this, subtract a
small positive constant to make the sign strict everywhere,
then scale the polynomial to margin at least one. Its signs
are represented by a feasible system with one linear inequality
per input in the $M_f$ Walsh coefficients. The inequality
normal vectors span dimension $M_f$ by Walsh orthogonality.
From a feasible coefficient vector, if the tight inequalities
do not span, move along a nonzero orthogonal direction to a
first new tight inequality in one of the two directions. At
least one finite hit exists since the normals span. Repeating
gives $M_f$ independent tight constraints. Cramer's rule
gives integer coefficients after positive scaling of the
solution, with coefficient magnitudes at most $M_f!$. Their
word lengths are $O(M_f\log(2M_f))$. All Walsh monomials and
the signed comparison of their weighted sum have polynomial
size in $f,M_f$.

Second, for every $\gamma>0$ there is a $\delta>0$ such that
every Boolean function supported on at most $\delta2^f$ inputs
has size at most $\gamma2^f/f$ for sufficiently large $f$.
Here is a circuit construction. Take a suffix of
$s=\lceil2\log_2 f\rceil$ bits. Its truth table has length
$L=2^s$, and the number of prefixes is $P=2^f/L$. Precompute
all prefix and suffix minterms by sharing their conjunction
prefixes, for $O(P+L)$ gates. Partition suffix values into
groups of length $b=\lceil C f\rceil$, aside from a possible
short final group, with $C$ fixed. Put $r=\lfloor f/A\rfloor$.
Choose the constant $A$ large enough, depending on $C$, that
$\sum_{i\le r}\binom b i\le 2^{f/2}$ for all sufficiently large
$f$. This follows from $\binom b i\le (eb/i)^i$ and the fact
that $\log_2(eCA)/A$ tends to zero as $A$ grows.
Within each group precompute the OR corresponding to every
set of at most $r$ suffix minterms. The entire library costs
$\operatorname{poly}(f)2^{f/2}$ gates.

For each prefix, in each suffix group partition its support
there into pieces of size at most $r$ and OR the corresponding
library entries. A total of $K$ support points requires at most
$K/r+P\lceil L/b\rceil$ entries, counting across all prefixes.
AND with each prefix minterm and OR the results. The total is

$$
\frac{K}{r}+\frac{2^f}{b}+O(2^f/f^2)+\operatorname{poly}(f)2^{f/2}.
$$

Choose $C$ large and $\delta$ small so that this is at most
$\gamma2^f/f$ when $K\le\delta2^f$. Fixing, for example,
$C=1,A=64$ gives a universal bound $C_0 2^f/f$ on arbitrary
Boolean functions for some absolute $C_0$.

## A small-slack certificate on each separate subcube

On a current cube of dimension $f$, let $z$ denote the
original table restricted there and let $\mu$ be its
profile. Use $\epsilon=512 M_f^6/2^f$. If the interior
compilation fact applies, the whole cube is processed.
Otherwise $\mu$ lies outside the image of $[\epsilon,1-\epsilon]^{2^f}$
under the moment map. A separating linear functional gives a
nonzero degree-at-most-$d$ polynomial $p$ such that, after scaling
to $\|p\|_\infty=1$,

$$
\sum_{\{x:z(x)\ne\mathbf 1[p(x)>0]\}} |p(x)|
  < \epsilon\sum_x |p(x)| \ \le\ 512 M_f^6. \tag{1}
$$

Indeed the maximum of the linear functional over the image
is $\sum_{p>0}p-\epsilon\sum|p|$, and its value at $\mu$ is
$\sum_x z(x)p(x)$. This also proves (1) for profiles
on the boundary of the full zonotope. It uses no lower
bound on the available slack.

## Processing part of the cube

Let $b_j=2^{-(j+1)f/[4(d+1)]}$ for $0\le j\le d$.
The scale uses the dimension at the beginning of the round.
In a restriction tree for $p$, maintain a degree-at-most-$j$
polynomial $p_j$ in the currently free bits with initial
$p_d=p$, taking all coefficients in the Walsh basis
on Rademacher inputs.

Use Grebennikov's small-ball bound, [Theorem 1.2, v2](https://arxiv.org/abs/2610.08708v2).
For a degree-$j$ multilinear polynomial on independent uniform
Rademacher variables, if it has $r$ pairwise disjoint degree-$j$
monomials of coefficient magnitude at least $b_j$, then

$$
\Pr\bigl[|p_j|\le b_j\bigr]\le C_*2^j\sqrt{j/r},
$$

with one absolute $C_*$ for all $j$. The statement directly
uses the radius $b_j$, with no need for variance normalization.
Choose $r_j=\lceil C_*^2 4^j j/\delta_0^2\rceil$, where
$\delta_0>0$ will be a fixed small constant. If the rank at
scale $b_j$ reaches $r_j$, stop at this leaf and mark it
processed. Otherwise take a maximal disjoint family of the
heavy degree-$j$ monomials. Its union, of size less than
$j r_j$, meets every heavy degree-$j$ monomial. Query all
these coordinates and descend in every branch. After the
restriction, each remaining degree-$j$ monomial has original
magnitude less than $b_j$, since any term meeting the query
set has lost degree. Drop these degree-$j$ terms and advance
with $p_{j-1}$. The sup-norm error of this step is at most
$M_f b_j$. The total query length along any path in this
one tree is at most

$$
H=\sum_{j=1}^d j r_j=O_{\delta_0}(d^2 4^d).
$$

On a current degree-$j$ leaf the total accumulated uniform
error is at most $M_f\sum_{i>j} b_i\le 2M_f b_{j+1}<b_j/2$
whenever $f$ is large and $f\ge n/2$. This uses $d=O(\log n)$.
On a high-rank leaf, outside the slab $|p_j|\le b_j$,
the signs of $p$ and $p_j$ agree and $|p|>b_j/2$. By (1) there
are at most $1024 M_f^6/b_j\le1024 M_f^6\,2^{f/4}$
wrong labels outside that slab. Since the leaf has at
least $2^{f-H}$ points, these errors are an $o(1)$ fraction
uniformly when $H=o(n)$ and $f\ge n/2$. The slab itself has
relative size at most $\delta_0$. Thus the table on a
processed high-rank leaf is exactly a polynomial threshold
function XOR a function supported on density $\delta_0+o(1)$.
It has a circuit of size at most $\gamma2^{f'}/f'$,
where $f'$ is the leaf dimension, for any prescribed
$\gamma>0$ if $\delta_0$ was chosen small enough. This
includes the quasipolynomial threshold and XOR overhead.

At degree zero, mark a leaf processed if its constant
$p_0$ has magnitude greater than $b_0$. Then the same
bound without a slab gives a constant XOR a sparse
correction. Any unprocessed leaf must have $|p(x)|<2b_0$
everywhere on that leaf. The recursive assembly below
recurses only on the unprocessed leaves, retaining the
exact local table on all low-slack leaves processed here.

## Uniform progress even if the separator has a tiny support

Define $a_j=2^{-(j+1)f/[8(d+1)^2]}$. Since
$\sum_S|\widehat p(S)|\ge\|p\|_\infty=1$, at least one Walsh
coefficient has magnitude at least $1/M_f>a_0$. Choose the
largest $j$ for which some degree-$j$ coefficient has magnitude
at least $a_j$, and choose such a set $S$. Fix every coordinate
outside $S$ arbitrarily. The Walsh coefficient on $S$ in the
remaining $j$ variables is $\widehat p(S)$ plus contributions
from strict supersets of $S$. When $j<d$, the total magnitude
of these contributions is at most $M_f a_{j+1}<a_j/2$,
uniformly over the fixing. There are no such contributions
when $j=d$. Thus the remaining polynomial has some value
of absolute magnitude at least $a_j/2$, since a normalized
Walsh coefficient has magnitude at most the maximum
absolute value on its cube. In every fiber this is at
least $a_d/2>2b_0$. Hence

$$
\Pr_x[|p(x)|>2b_0]\ge 2^{-j}\ge 2^{-d}. \tag{2}
$$

Every one of these inputs lies in a processed leaf.
Thus a round processes at least a $2^{-d}$ fraction even
for arbitrarily low slack. This deduction uses only the
Walsh basis and the separation of the two coefficient
scales. In particular it does not require a lower bound
on the analytic support measure of a near-zero polynomial.

## Bounded-depth assembly and the exact moments

Starting with the whole input cube, perform the round
above on each as-yet unprocessed leaf. At each invocation
form the profile and the separator solely from the original
table restricted to that subcube. If it has quantitative
slack, process the whole subcube using the interior theorem.
Otherwise the low-slack restriction tree processes at least
a $2^{-d}$ fraction of it by (2).

Take $K=\lceil 2^d\log(4C_0/\eta)\rceil$ rounds, increasing
$C_0$ if necessary so that $4C_0/\eta>1$. At that point the
remaining volume is at most $\eta/(4C_0)$ times the original
cube. The number of fixed coordinates on every path is at
most

$$
D=K H=O_\eta(d^2 8^d)
 =O_\eta((\log n)^2 n^{3c})=o(n).
$$

Here the rank constant $\delta_0$ is chosen from the desired
per-leaf gate budget, which only depends on $\eta$. The bound
on $D$ ensures all cubes used above have $f\ge n-D\ge n/2$.
On the unprocessed final leaves, use the universal compiler
for the original local table. The case $d=0$ can be handled
directly with the comparator $x<\mu_\emptyset$ on the input
index, using only a polynomial number of gates.

Let the final leaf dimensions be $f_\ell$. They satisfy
$\sum_\ell 2^{f_\ell}=2^n$ and $f_\ell\ge n-D$. Choose the
processed per-leaf budget $\gamma=\eta/4$. The leaf gate
sum is at most

$$
\Bigl(\frac{\eta}{4}+C_0\frac{\eta}{4C_0}\Bigr)
 \frac{2^n}{n-D}.
$$

The routing tree adds only $O(2^D)$ gates, using one
constant-size multiplexer per internal node. Together
these are at most $\eta2^n/n$ for all sufficiently large
$n$. Each processed leaf either computes the old table
exactly or matches every local moment through degree $d$.
An original AND monomial through degree $d$ restricts to
zero or to an AND monomial of no greater degree in the
free variables. Summing on the disjoint leaves therefore
gives equality of each original moment.

The limiting degree comes from the worst-case product
of a query budget proportional to $4^d$ per round and
a progress rate of $2^{-d}$. Both were used after allowing
quantitative slack to fail on every restricted leaf.

## A polynomial saving over the general truth-table bound

The constants may vary with $n$ to give a stronger gate bound.
Fix $\theta>0$ with $3c+2\theta<1$. Every profile in the stated
range has a realization of size $O(2^n/n^{1+\theta})$.
The proof uses the same two cases with the following parameter
changes, all in terms of the original dimension $n$.

In the sparse-function compiler take suffix table length
$L$ of order $n^{2+\theta}$, group length
$b=\lceil n^\theta f\rceil$, and
$r=\lfloor f/(A\log_2 n)\rfloor$ with $A$ fixed and large.
The library still has size $\operatorname{poly}(n)2^{f/2}$
because $r\log_2(eb/r)=(\theta/A+o(1))f$.
A support of relative size $O(n^{-\theta}/\log n)$ then
compiles to $O(n^{-\theta}2^f/f)$ gates by the same
$K/r+2^f/b$ estimate, with the prefix overhead $O(2^f/L)$
lower order. Choose $\delta_0=n^{-\theta}/\log_2 n$
in the stopping criterion. Rare errors from (1) are
exponentially smaller than this density since every leaf
still has $f\ge n-o(n)$. Processed high-slack leaves are
again covered by the quasipolynomial bound.

The variable budget in a single round is now
$H=O(d^2 4^d n^{2\theta}(\log n)^2)$.
Take $K=\lceil 2^d\theta\log n\rceil$ rounds to make
the residual volume at most $n^{-\theta}2^n$. Their depth
bound is

$$
D=O(d^2 8^d n^{2\theta}(\log n)^3)=o(n),
$$

using $3c+2\theta<1$. Thus the assumption $f\ge n/2$
and the uniform rare-error estimate both hold. The same
leaf sum and routing bounds give $O(2^n/n^{1+\theta})$ gates.

The [Lean file](ChowRestrictionProgress.lean) checks
the superlevel count from a surviving fiber coefficient,
the charged count of sign errors outside a margin slab,
the monomial factorization under fixing variables, and the
exact addition of the local profiles. The analytic
small-ball theorem and the circuit-size estimates enter
the written proof.

For a concrete obstruction to extending this particular rank
argument to $d=\lceil\log_2 f\rceil$, let $p$ count all-one
blocks among $\lfloor f/d\rfloor$ disjoint blocks of size $d$.
All top-degree monomials occupy those disjoint blocks,
but the probability that $p\ne0$ is only
$1-(1-2^{-d})^{\lfloor f/d\rfloor}=O(1/d)$.
The near-zero slab therefore keeps almost the entire cube,
and a restriction eliminating all top-degree monomials must
touch every block. This illustrates the need for an
additional ingredient to handle the top order itself.

As an immediate consequence, a nonempty property depending
only on these exact low-order moments cannot, by itself,
force every table having the property above the circuit-size
bound proved here. Every attained profile already has a
small realization. This concerns the expressiveness of the
moment profiles used by the Desk task.
