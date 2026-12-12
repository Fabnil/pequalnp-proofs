# A unit moment change requiring exponential Boolean repair

Let $L$ be a sufficiently large positive integer, let $n=6L+3$,
and let $d=\lceil\log_2 n\rceil$. There is a subset $Z$ of the
$n$-cube with the following properties.

- The set $Z$ is the cube zero set of a multilinear polynomial
  of degree at most five that is nonnegative on the cube. It
  has density at least one half and is a union of parallel
  coordinate cubes of dimension $3L+1$.
- A Boolean word $b_0$ on $Z$ has exactly the order-$d$ moments
  of the constant fractional word $1/2$. It has a polynomial-size
  full-binary circuit on the $n$ input bits, with zero output off $Z$.
- There is a reachable Boolean word $b_1$ whose order-$d$ AND
  profile differs from that of $b_0$ in exactly one coordinate,
  of order $d$, by exactly one in absolute value. The profile of
  $b_1$ also has a fractional representative taking values in
  $[1/3,2/3]$ on all of $Z$. The word $b_1$ also has a
  polynomial-size full-binary circuit.
- Every Boolean word on $Z$ with the profile of $b_1$ differs
  from $b_0$ on at least $2^{L+d-2}$ rows. More generally, every
  signed real table on $Z$ representing this profile difference
  has $\ell_1$ norm at least $2^{L+d-2}$. The explicit repair
  $b_1-b_0$ has $\ell_1$ norm at most $2^{L+d+1}$.

This shows that even for this geometry and slack there is no
general subexponential signed or Boolean repair bound from an
absolute constant raw moment error. The lower bound concerns the
number of changed rows. The repair here has a succinct description
by intervals of unused-tail offsets.

## The head patterns and the zero set

Use $r=3L+1$ head bits, one guard bit $\gamma$, and
$g=3L+1$ free tail bits. Index the head coordinates in the order
$s_0,u_0,v_0,s_1,\ldots,u_{L-1},v_{L-1},s_L$.
Let $A$ be the $r$-by-$r$ integer matrix defined by the system
\[
s_0=1,\quad u_i+s_i=0,\quad v_i+s_i=0,\quad
s_{i+1}+u_i+v_i=0 \quad(0\le i<L).
\]
Thus the system is $Ac=e_{s_0}$. Its solution is
$s_i=2^i$ and $u_i=v_i=-2^i$, and the sum of all its entries
is one. Its matrix is zero-one unit lower triangular, so it
is invertible over the integers and over $\mathbb F_2$.
Every column has weight at most three. The columns, together
with the zero vector, form $r+1$ distinct head patterns.
Call this set $T$ and give its zero pattern coefficient $-1$.
The resulting coefficients $c_t$ on $T$ satisfy
\[
\sum_{t\in T}c_t=0,\qquad
\sum_{t\in T}c_t t=e_{s_0},\qquad
c_{t_*}=2^L,
\]
where $t_*$ is the column indexed by $s_L$.
[Lean checks the recurrence](DenseCosetRepairBarrier.lean).

Set
\[
Z=\{(\gamma,t,y):\gamma=0\text{ or }t\in T\},
\]
with all tail strings $y$ allowed. Interpolate on head strings
of weight at most three. There is a unique multilinear
polynomial $p_0$ of degree at most three equal to zero on $T$
and one at the other head strings of weight at most three.
In fact the coefficient of $\prod_{i\in I}t_i$ is the signed
Möbius sum of these prescribed values on subsets of $I$.
Set $p=p_0+C\sum_{|I|=4}\prod_{i\in I}t_i$ for any constant
$C>\max_x|p_0(x)|$. The new term vanishes on the interpolated
strings and makes $p$ strictly positive on strings of weight
at least four. Therefore $Z$ is the zero set of the degree-five
polynomial $\gamma p(t)$.

## An actual Boolean residual from a midpoint profile

Choose a set $S$ of $d-2$ tail bits. Write
$K=S\cup\{\gamma\}$, so $q=2^{d-1}$ is the number of strings
on $K$. On any packet obtained by fixing a head type to
$t\in T$, fixing all tail bits outside $S$, and allowing the
bits of $K$ to vary, use the flip sign
$\operatorname{sgn}(c_t)\chi_K(x)$.
Both guard halves of this packet lie in $Z$.

List $|c_t|$ packet copies of type $t$, each with its required
sign. There are equally many positive and negative copies.
Pair a positive with a negative copy and allocate the same
unused-tail offset to the two members, with distinct offsets
across pairs. The paired types are distinct because each
type carries one sign. Choose the offsets to have even parity
on a set $B$ of $d+1$ free bits disjoint from $S$. There
are $2^{g-|S|-1}$ such offsets, more than $2^{2L}$ for large $L$,
and the number of pairs is less than $2^{L+1}$. The actual
packets are all disjoint.

Take a phase $\sigma$ and a head character $\chi_a$ satisfying
$\sigma\chi_a(t)=\operatorname{sgn}(c_t)$ for all $t\in T$.
Choose the sign $\sigma$ to handle $t=0$, and solve for
$a$ on the remaining $r$ basis vectors over $\mathbb F_2$.
Define on $Z$
\[
b_0(x)=\frac{1-\sigma\chi_a(t)\chi_K(x)\chi_B(x)}{2}.
\]
On each fixed-guard, fixed-head cube the free parity in this
formula has degree $|S|+|B|>d$. Consequently all moments under
consideration coincide with those of the fractional word $1/2$.
The membership test for $Z$ uses $O(nr)$ gates by comparing
the allowed head patterns, and the phase is one parity.

On every selected packet, the prescribed flip signs are
exactly $1-2b_0(x)$. Flip all these rows to obtain $b_1$.
Order both the positive and the negative lists by head type.
Index the even-$B$-parity offsets by all their bits except one
fixed bit of $B$, which the parity determines. Use these
indices in consecutive order for the pairs. For each head type
the selected offsets then form a single index interval inside
that parity class. The flip region has a circuit of size $O(nr)$
using the head tests, a parity, and interval comparisons.

For any moment mask not containing $K$, the sum of signs
on each packet cancels, including when other coordinates
are present in the mask. A mask through degree $d$
containing $K$ can add at most one further coordinate.
For $K$ itself the contribution is zero because
$\sum_t c_t=0$. If the extra coordinate is a tail bit,
the equal offsets of the pairs make the contribution zero.
If the extra coordinate is a head bit $j$, the contribution
is
\[
q\sum_{t\in T}c_t(-1)^{t_j}
 = -2q\,\mathbf 1[j=s_0].
\]
Thus the only nonzero raw Walsh moment change is
$-2^d$ at $\beta=K\cup\{s_0\}$, which has size exactly $d$.
Expanding each AND monomial in Walsh characters gives the
single raw AND change $(-1)^{d+1}$ at $\beta$.

For the fractional witness, spread all signed packets of
type $t$ across every unused-tail offset with equal signed
weight $c_t/2^{g-|S|}$ rather than using a Boolean selection.
Each point has magnitude at most $2^L/2^{g-|S|}$ in
this signed perturbation. Cancellation on all low moments
works as above, with the cancellation of each extra free
character following from averaging over offsets.
Adding the perturbation to $1/2$ gives the stated
fractional witness.

## The forced large coefficient

Let $h$ be any real signed table on $Z$ with the same moment
change as $b_1-b_0$. For each $t\in T$ define
\[
\lambda_t=\sum_{\substack{x\in Z:\\
                 \gamma=1,\ \operatorname{head}(x)=t}}
            h(x)\chi_S(x).
\]
The test $\gamma\chi_S$ has degree $d-1$, equals the half
difference of the masks $S$ and $K$, and shows
$\sum_t\lambda_t=0$. The tests $\gamma\chi_{S\cup\{j\}}$
have degree $d$ and use the two masks with and without the
guard. They show
\[
\sum_{t\in T}\lambda_t(-1)^{t_j}
  = q\,\mathbf 1[j=s_0].
\]
Equivalently $A(\lambda_t)_{t\ne0}=-(q/2)e_{s_0}$.
The coefficient at $t_*$ is therefore $-2^{L+d-2}$.
It follows that $\|h\|_1\ge|\lambda_{t_*}|=2^{L+d-2}$.
This accounts for all possible use of vertices in the
unrestricted guard-zero half of $Z$.
[Lean checks the guarded difference identity](DenseCosetRepairBarrier.lean).

For a Boolean representative with the new profile, take
$h=b-b_0$. Its $\ell_1$ norm is the Hamming distance.
The constructed repair has $q\sum_t|c_t|$
flips and $\sum_t|c_t|=2^{L+2}-2$, yielding the upper bound.

This mechanism uses an ill-conditioned zero-one matrix, a
classical phenomenon studied by [Alon and Vũ](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf).
Here the sparse triangular columns permit an exact degree-five
vanishing condition. The guard isolates the ill-conditioned
matrix, and signed packets make its smallest nonzero right-hand
side a unit in a single AND moment while preserving Boolean
reachability at the midpoint. Lean verifies the forced
coefficient recurrence and the guarded moment identity.
The zero-set geometry, moment construction and asymptotic
statements are proved above.
