# Efficient exact moments with doubly exponential threshold weight

For every sufficiently large $q$ there are $N=\Theta(q)$
physical bits, an order $d$, and a Boolean table $z$ with
all the following properties.

* A deterministic polynomial-time algorithm given $1^q$
  constructs circuits reading $z$ and each of its exact AND
  moments of order at most $d$, both of size polynomial in $q$.
* Among all $[0,1]$-valued tables, $z$ is uniquely determined
  by those moments. It is a strict degree-at-most-$d$
  polynomial threshold function.
* Every real polynomial of degree at most $d$ with unit
  sign margin for $z$ has total absolute monomial coefficient
  weight at least
  $$
  2^{2^q}.
  $$
  This applies in particular to every strict integer polynomial
  threshold representation at that degree.
* The maximum perturbation of any moment can be as small as
  $2^{-2^q}$ for a fractional table that changes a designated
  label by one.

The order in this version is $2q+O(\log(q+2))$. With packed
indices one can take $N=O(q^2/\log(q+2))$ and
$d=O(q/\log(q+2))$, with the same explicit weight bound.
This is an obstruction to small-margin-cost inversion via a
threshold polynomial. The displayed table itself has a small
Boolean circuit.

## A chain encoded in the local equations

Use the construction and two size improvements of
[IndexedMomentTableau.md](IndexedMomentTableau.md).
Write $T=2^q-1$. Logical addresses are the $q$-bit reflected
Gray representations of times $0\le t\le T$. Put variables
$x_t,y_t$ on each tile. Impose
$$
 x_t=2y_t,\qquad
 y_t=x_{t-1}\text{ for }t>0,\qquad y_0=0.
$$
The first equation is a triple with two distinct copies of
$y_t$ and the complement of $x_t$. For the second, use a
multiplexer whose output is equated to $y_t$. It selects
$y_t$ when $t=0$ and the predecessor's $x$ otherwise.
For the third, let $f_t$ be the output of a multiplexer selecting
$y_t$ when $t=0$, and zero otherwise. Add two fresh
ordinary masters $u_t,c_t$, with $f_t+u_t=1$ and
$u_t+c_t=1$. Pin $c_t$ to zero at every address and
do not use it elsewhere. It is the only pin that will be
allowed a defect in the argument. In the occurrence graph
the master $c$ has degree one. Its only neighbour is the
ordinary complement variable linking it to its one occurrence.
There is no need to split this master in the bounded-degree
transformation.

This template uses $O(q)$ names and equations. The predecessor
state can be read with two ports for each of the $q$ axes.
Decode the binary time by a prefix XOR scan from the most
significant end, then use a running conjunction of lower zero
bits to locate the least significant one. The corresponding
Gray bit is the one that changes on subtraction of one.
At time zero, choose any fixed port index for the unused
predecessor read. Select the desired value by a linear-size
multiplexer array. The graph operation making master copies
keeps the number of names $O(q)$, as all gates have bounded
fan-in and a linear number of connections. The compressed
nonedge construction therefore gives the asserted dimensions.

In the exact system, $x_t=y_t=0$ at every time by induction
even in the interval relaxation. All other variables and
auxiliaries are forced integrally by the gate and port
constraints. The physical table is Boolean and unique over
$[0,1]$. It has a small evaluator because all chain values
are zero and the remaining logic is local on the address.
Its exact moment reader is the one from the indexed construction.

For completeness, fractional uniqueness of a Boolean vertex
gives strict sign separation. Let $v(x)$ be the full vector
of AND monomials through degree $d$, including the constant.
If zero were in the convex hull of
$(2z(x)-1)v(x)$, the convex coefficients $\lambda_x$
would make $z(x)-(2z(x)-1)\lambda_x$ a distinct fractional
representative. Separation from that finite convex hull gives
a degree-at-most-$d$ polynomial with strictly correct signs.
Finite strict inequalities admit rational coefficients after
a sufficiently small perturbation, and scaling gives integers.

## A nearby fractional competitor

Use instead
$$
 x_t=2^{t-T},\qquad y_t=2^{t-T-1}.
$$
The updated values satisfy all chain equations except for
the pin on $c_0$, where the defect is exactly
$\delta=2^{-T-1}=2^{-2^q}$. Port values for a signal are
its two endpoint values. The multiplexer controls are integral
and the data values may be fractional. All requisite OR flag
equations admit a fractional assignment: for inputs $u,v$
choose the four flag masses
$(1-u)(1-v),(1-u)v,u(1-v),uv$. The resulting OR output is
$1-(1-u)(1-v)$. In particular selection by a Boolean control
is exact on every fractional input. The two occurrences of
$y_t$ in the doubling constraint have the same fractional
value, as required by their links. This gives a fractional
assignment to every logical variable, with precisely the
single defective pin.

Lift these values by the signed formula of the indexed
construction. At nonzero tags the labels are fractional
values or their complements and all relevant base-axis line
sums are unchanged. Set each zero-tag value to its prescribed
line total minus the new nonzero-tag contributions. Call the
resulting real table $Z'$. All its specified moments agree
with those of the original $z$ by the reader identities.
That argument uses only the alternating formula and the
prescribed totals, so it holds for $Z'$ before imposing
its zero-tag range constraints.

At each zero-tag cell the only condition is
$h-1\le A\le h$, with the notation of the indexed
construction. Every full pair and triple still has sum one.
A proper subpair has sum at most one by nonnegativity and
the full triple. All valid singleton pins agree. A violation
can occur only where the exposed clique is the singleton
$c_0$ at time zero. There $h=0$ and $A=\delta$, so
the value is $-\delta$ or $1+\delta$. Clamp these
zero-tag values to $[0,1]$, giving the table $w$.

### The exact maximum moment error

Write $c'$ for the sole neighbour of the pinned master
$c$. Let $Q_c,Q_{c'}$ denote the corresponding product
components at time zero in the base grid. A point of $Q_c$
can share a support only with $c'$, because nonneighbours
are disjoint. Moreover $c'$ is an ordinary name, so any
such intersection uses the same time-zero address. Hence
the changed points have tag zero and base set precisely
$$
 E=Q_c\setminus(Q_c\cap Q_{c'}).
$$
At such a point $w-Z'$ equals $\delta s(y)$, since the
negative residual at positive sign is raised by $\delta$
and the excessive residual at negative sign is lowered by
$\delta$.

A query incompatible with those rows has zero error. For
every other query the tag is either free or zero and the
base restrictions define a product $P$. The error divided
by $\delta$ is
$$
 \sum_{y\in P\cap Q_c}s(y)
 -
 \sum_{y\in P\cap Q_c\cap Q_{c'}}s(y).
$$
If no base axis is free, the difference is a signed indicator
of one point lying in $E$. Otherwise the first sum vanishes,
as a free axis of $Q_c$ is an opposite-sign pair. The second
sum factors over the axes, each permitting an empty set, a
singleton or an opposite-sign pair. Its magnitude is at most
one. These arguments also apply with the packed data axes.
Finally a query pinning **all** $d$ base axes at a private
point of $Q_c$, leaving the tag free, has error magnitude
exactly $\delta$. Therefore
$$
 \max_{|S|\le d}|M_S(w)-M_S(z)|=\delta.
$$
At the positive-sign nonzero tag exposing $x_T$, the
label changes from zero to one. Clamping affected only
zero tags.

## Threshold weight

For a polynomial $P=\sum_{|S|\le d} a_S m_S$
with $(2z(x)-1)P(x)\ge1$ at every Boolean point, all
terms $P(x)(z(x)-w(x))$ are nonnegative, and the
designated term is at least one. Therefore
$$
 1\le\sum_x P(x)(z(x)-w(x))
   =\sum_S a_S(M_S(z)-M_S(w))
   \le \delta\sum_S |a_S|.
$$
This proves the weight bound. Repeated variables in a monomial
can be reduced on Boolean inputs without increasing the total
absolute coefficient weight.

Doubly exponential threshold weight in the linear-degree
regime is known. The additional specifications here are a
polynomial-time exact moment reader, an explicit fractional
perturbation changing one label completely, and an
implementation through the same local equations that support
the computational reductions.
[Podolskii, Lower Bound on Weights of Large Degree Threshold Functions](https://arxiv.org/abs/1204.2652)

[Lean](FractionalMomentWeight.lean) checks the unit-margin
weight inequality for arbitrary finite real features and the
doubling recursion. The companion indexed-circuit proof checks
the signed interval test and gate propagation. The grid
construction, quantitative perturbation and degree accounting
are proved in the text.
