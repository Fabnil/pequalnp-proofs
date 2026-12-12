# Exact Chow compression below half the logarithmic order

Fix $0<c<1/2$ and $\eta>0$. For all sufficiently large $n$, every
Boolean profile of AND moments through any order $d\le c\log_2 n$
has a Boolean realization with at most $\eta\,2^n/n$ full-binary
gates. No interior condition on the profile is required. In addition,
for $c,\theta>0$ with $2c+3\theta<1$ the gate bound is
$O(2^n/n^{1+\theta})$. The earlier count based on worst-case query
depth gives the same saving under $3c+2\theta<1$, which can be
stronger for larger $\theta$. These are lower-order results for
[the exact Desk question](https://opengoat.com/c/pnp/t/9df9d6d823288ee0355f4660c8731c175edb80152cf69febd72ad115d29da883.json),
whose order $\lceil\log_2 n\rceil$ remains open.

The change to the [first restriction proof](ChowSublogDegree.md)
is to amortize the number of fixed coordinates against the mass
actually processed. Two ingredients make it possible. Independent
copies amplify the rank of a polynomial that is usually very small.
A window of scales where the separator's upper-tail probability
is stable allows the resulting bound to survive degree reductions.

All distributions on cubes below are uniform. The circuits are
nonuniform, as in the Desk formulation.

## Disjoint top monomials force enough large values

Let $q$ have degree at most $j\ge1$ in Rademacher variables,
with $r$ pairwise disjoint degree-$j$ monomials of coefficient
magnitude at least $b>0$. Write

$$
t=\frac{b}{16\,2^j},\qquad \delta=\Pr(|q|>t).
$$

For $r\ge1$, fix the variables outside any one of the $r$ blocks.
Its top coefficient is unchanged. As that coefficient is a
normalized signed average, at least one point in each fiber
has magnitude at least $b$. Thus $\delta\ge 2^{-j}$.

Suppose first that $\delta\le1/2$ and set
$m=\lfloor 1/(2\delta)\rfloor$. Then $m\ge1/(4\delta)$.
The sum $Q$ of $m$ independent copies of $q$ has at least $mr$
disjoint top monomials of magnitude at least $b$. With probability
at least $1-m\delta\ge1/2$ every copy has magnitude at most $t$,
so $|Q|\le mt\le b$. Here $\delta\ge2^{-j}$ gives
$m\le2^{j-1}$, hence $mt\le b/32$. Apply
[Grebennikov, Theorem 1.2](https://arxiv.org/abs/2610.08708v2), whose
small-ball estimate has radius $b$ and coefficient cutoff $b$.
It gives, with an absolute $C_*$,

$$
\frac12\le \Pr(|Q|\le b)
  \le C_*2^j\sqrt{\frac{j}{mr}},\qquad
r\le 16 C_*^2\,j4^j\delta. \tag{1}
$$

For $\delta>1/2$, we will only query a node when its rank is
below the ordinary small-ball threshold
$R_j=\lceil C_*^2j4^j/\delta_0^2\rceil$. Here $\delta_0$ is
the target slab density of a processed leaf. In that case
$r\le R_j\le O(j4^j\delta/\delta_0^2)$. Combining both cases,
when the ordinary threshold has failed, the number of queried
coordinates in a maximal top-monomial hitting set is bounded by

$$
j r=O(j^2 4^j\,\delta/\delta_0^2). \tag{2}
$$

## Selecting one scale window for an entire round

Consider a fresh subcube of dimension $f\ge n/2$ and the original
table $z$ restricted there. Put $M=\sum_{i\le d}\binom f i$.
If its profile has a fractional witness with slack at least
$512M^6/2^f$, the [parity-bank theorem](ParityBankMomentRepair.md)
handles the whole subcube at quasipolynomial size. Otherwise
the exact separating-hyperplane argument from the first proof
gives a polynomial $p$ through degree $d$, normalized by
$\|p\|_\infty=1$, with

$$
\sum_{z(x)\ne\mathbf 1[p(x)>0]} |p(x)|\le 512M^6. \tag{3}
$$

This step is used also when the profile is on the boundary.
The separator is found anew for each active subcube and does
not assume any slack inherited from its parent.

Define $\Delta(s)=\Pr(|p|>s)$. Uniformly for
$0<s\le 2^{-f/8}$, one has $\Delta(s)\ge2^{-d}$.
Indeed, choose the largest $j$ for which some Walsh coefficient
on a set $S$ of size $j$ has magnitude at least
$a_j=2^{-(j+1)f/[16(d+1)^2]}$. The choice exists since
some coefficient has magnitude at least $1/M>a_0$.
On fixing all coordinates outside $S$, its coefficient
changes only by strict-superset contributions. Their
total magnitude is at most $M a_{j+1}<a_j/2$ if $j<d$,
with no contributions if $j=d$. These inequalities
hold uniformly since $d=O(\log n)$, $M=2^{O(\log^2 n)}$,
and $f\ge n/2$. As a result every such fiber has a point
with magnitude at least $a_j/2>2^{-f/8}$.

Let $R$ be a power of two with
$128M\,2^d\le R<256M\,2^d$. Partition as much as possible of
the scale interval $[2^{-f/4},2^{-f/8}]$ into contiguous
multiplicative windows, each of ratio $R^{d+2}$.
There are more than $d$ windows for sufficiently large $n$,
because their logarithmic widths are $O(d\log M+d^2)$.
The tail $\Delta$ is decreasing and stays in $[2^{-d},1]$.
The product of the endpoint tail ratios across the windows
is at most $2^d$. Hence one window $[\mathrm{lo},\mathrm{hi}]$
has

$$
\mathrm{hi}=\mathrm{lo}\,R^{d+2},\qquad
\Delta(\mathrm{lo})\le 2\Delta(\mathrm{hi}). \tag{4}
$$

Throughout this round use the coefficient cutoffs
$b_j=\mathrm{lo}\,R^{d+1-j}$ for $0\le j\le d$.

## Expected query cost of a whole round

Start with $p_d=p$. On a node at degree at most $j\ge1$,
if $p_j$ has $R_j$ disjoint top monomials of magnitudes at
least $b_j$, its slab $|p_j|\le b_j$ has relative measure
at most $\delta_0$ by Grebennikov. Mark the node processed.
Otherwise query the union of a maximal disjoint family
of the heavy top monomials, branch on all outcomes, and
drop the degree-$j$ terms in each branch. All surviving
terms of that degree have magnitude below $b_j$. Each
reduction introduces uniform error at most $M b_j$.
Consequently the error between $p_j$ and $p$ restricted to
its node is at most

$$
M\sum_{i>j} b_i\le \frac{M b_j}{R-1}< \frac{b_j}{64\,2^d}.
$$

In particular the event $|p_j|>b_j/(16\,2^j)$ is contained
in the event $|p|>\mathrm{lo}$ on its node.
Thus (2) charges the number of coordinates queried at
that node by $O(j^2 4^j/\delta_0^2)$ times the conditional
probability of $|p|>\mathrm{lo}$. At a fixed degree the
nodes being queried are disjoint. Summing over all degrees
and over a uniformly chosen input gives a total expected
query cost at most

$$
O(d^2 4^d/\delta_0^2)\,\Delta(\mathrm{lo}). \tag{5}
$$

At degree zero process any node where $|p_0|>b_0$. Any
node left unprocessed has $|p|\le2b_0\le\mathrm{hi}$
throughout, so the round processes at least
$\Delta(\mathrm{hi})\ge2^{-d}$ of its initial measure.
By (4) this makes (5) at most
$O(d^2 4^d/\delta_0^2)$ times that round's processed mass.
The worst-case query depth of one whole round is also
bounded by $H=O(d^2 4^d/\delta_0^2)$, using the caps $R_j$.

As in the first proof, every processed high-rank node
can compute the original local table exactly as a degree-
$d$ threshold XOR a sparse correction. Outside its slab,
the signs of $p_j$ and $p$ agree and $|p|\ge b_j/2$.
By (3) there are at most $1024M^6/b_j$ wrong labels there.
Since $b_j\ge2^{-f/4}$, this is at most $2^{n/4+O(\log^2 n)}$
points. On any leaf with at least $n/2$ free coordinates
these errors have exponentially small density. Processed
degree-zero nodes have the same estimate without the slab.
All circuits on processed nodes therefore have the same
gate budgets as in the first proof at slab density $\delta_0$.

## Global depth cutoff and gate count

Run whole rounds on the unresolved subcubes. A round starts
only where the cumulative queried depth is below
$D=\lfloor n/3\rfloor$. After a whole round, an unresolved
leaf at depth at least $D$ is marked for universal
compilation and has no further rounds. In the parameter
ranges stated below, $H=o(n)$. Thus along every path the
final depth is at most $D+H$ and all leaves in the
construction have at least $n/2$ free coordinates.

Charge the expected queries of each complete round to the
mass it processes, as just proved. Over all attempted
rounds and subcubes the processed sets are disjoint.
Consequently on a uniform global input the expected total
number of queried variables is $O(d^2 4^d/\delta_0^2)$.
The total cutoff volume is at most
$O(d^2 4^d/(\delta_0^2 D))$ by Markov. Inputs marked for
universal compilation at the cutoff are counted here
even if they have not advanced a degree reduction at the
next would-be round.

Every attempted round processes at least $2^{-d}$ of
its currently unresolved subcube. The total active
volume thus drops by a factor of at most $1-2^{-d}$
per global iteration, with cutoff leaves leaving
the active set as well. After
$K=\lceil 2^d\log(1/\upsilon)\rceil$ iterations,
the active volume is at most $\upsilon$ of the cube.
These still active leaves also use the universal compiler.

For the constant-factor theorem choose $\delta_0$
constant small enough that processed leaves cost at most
$\eta 2^{f'}/(16 f')$, and choose $\upsilon$ a small
constant in terms of $\eta$ and the universal compiler
constant. If $c<1/2$ the cutoff volume is $o(1)$ and
$H=o(n)$. Since $\sum_\ell 2^{f_\ell}=2^n$ and
$f_\ell\ge n/2$, the desired gate bound follows by
summing leaf sizes and adding the routing cost
$O(2^{D+H})=o(2^n/n)$.

For the polynomial-saving theorem take
$\delta_0=n^{-\theta}/\log n$ and $\upsilon=n^{-\theta}$.
The [sparse synthesis estimate](ChowSublogDegree.md#a-polynomial-saving-over-the-general-truth-table-bound)
then gives $O(2^{f'}/(f' n^\theta))$ gates per
processed leaf. Along any path,
$H=O(d^2 4^d n^{2\theta}(\log n)^2)=o(n)$ given
$2c+3\theta<1$. The cutoff mass is
$O(d^2 4^d n^{2\theta-1}(\log n)^2)=O(n^{-\theta})$.
The same sum of the processed, remaining, and routing
circuits gives $O(2^n/n^{1+\theta})$ gates.

Finally, each processed leaf matches its exact local
AND moments through order $d$, and each other leaf
computes the original local table. Restricting an
original monomial to a leaf either kills it or yields
a monomial of no greater order in the free variables.
Additivity over the final partition preserves each
original moment exactly. For $d=0$, a comparator
selecting the desired number of input indices handles
the profile directly.

The [Lean file](ChowCopyCharge.lean) checks the probability lower
bound for the independent finite product and the arithmetic
converting the small-ball inequality into the rank charge (1).
The scale-window selection, use of the analytic small-ball
theorem, and the compilation estimates are proved in the text.
