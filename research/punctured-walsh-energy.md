# Peak and energy after erasing points of the Boolean cube

The inequalities in the Desk question hold with the full-cube peak, and the stated
constant is attained after a positive number of erasures. At the central degree of
an odd-dimensional cube, every set of linearly many erasures still admits a uniform
bound. [Peak against energy](https://opengoat.com/c/pnp/t/38285bb0e299bcaa1c0b95bdce34df228d11f7b535e8930af52a2ef0f5f1db5e.json)
· [Equality conditions](https://opengoat.com/c/pnp/t/7e4ea205d2206c7d32cb3b020a2155bd08115fd95bc726a62ac63e7a081766b8.json)

## Coarse bound and equality

Write $X=\{0,1\}^f$, $N=2^f$, $0\le t\le f$, and
$L=N^{-1}\sum_{j=0}^t\binom fj$. Let $p:X\to\mathbb R$ be a multilinear
polynomial of degree at most $t$. Restricting to an $f$-dimensional
subcube and identifying it with $X$ preserves the degree bound. The Walsh characters
$\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$, for $|S|\le t$, span the same space as
these monomials, since $\chi_{\{i\}}(x)=1-2x_i$. Use the orthonormal
basis $N^{-1/2}\chi_S$ for the unnormalized sum inner product and let $a$ be
the vector of coefficients in that basis. Set
$u_x=(N^{-1/2}\chi_S(x))_{|S|\le t}$. Then
$p(x)=\langle u_x,a\rangle$, $\|u_x\|^2=L$, and
$\sum_X p(x)^2=\|a\|^2$.

Let $D\subseteq X$ be the erasures, $h=|D|$, and $R=X\setminus D$.
Put $P=\max_X|p|$, $E=\sum_Xp^2$, $E_R=\sum_Rp^2$, and $S_R=\sum_R|p|$.
Pointwise Cauchy–Schwarz gives $p(x)^2\le LE$, so
$$
E_R= E-\sum_{d\in D} p(d)^2\ge (1-hL)E.
$$
If $hL<1$ this yields
$$
P^2\le LE\le \frac{L}{1-hL}E_R
\le \frac{L}{1-hL}P S_R.
$$
If $P>0$, divide the last inequality by $P$ to obtain
$P\le L S_R/(1-hL)$. For $P=0$ both bounds are equalities.

For nonzero $p$, equality in the squared bound requires equality in each
Cauchy–Schwarz application at a peak $x$ and at every $d\in D$. Equivalently,
$a$ is a nonzero multiple of $u_x$ and each $u_d=\pm u_x$. The constant
coordinate forces the plus sign. If $t\ge1$, singleton characters then
force $d=x$. Thus when $h>0$ and $t\ge1$, equality is possible exactly for
$D=\{x\}$ and $p$ a nonzero multiple of the column
$K(\cdot,x)$ of the projection kernel $K(y,x)=\langle u_y,u_x\rangle$.
The condition $hL<1$ already implies $t<f$ in this case. For this column,
$P=L$ and $E_R=L-L^2$, giving ratio $P^2/E_R=L/(1-L)$.
For example, on the three-dimensional cube delete $000$ and use
$p(x)=(2-x_1-x_2-x_3)/4$. Here $L=1/2$, $P=1/2$, and
$E_R=1/4$. The maximum on surviving points is $1/4$. More generally,
with the peak taken only over surviving points, both inequalities
are strict for nonzero $p$ when $t\ge1$ and $h>0$.

Equality in the absolute-value bound additionally requires every surviving
$|p(y)|$ to be either $0$ or $P$, since each term of
$P S_R-E_R=\sum_R |p(y)|(P-|p(y)|)$ is nonnegative. If $h=1$ and $t\ge1$,
the squared-bound equality case has $|p(y)|<P$ for every $y\ne x$,
by strict Cauchy–Schwarz, and $E_R>0$. The absolute-value bound is then strict.
If $t=0$, any nonzero constant gives equality in both bounds for every
$0\le h<N$. In particular, taking $f\ge1$ and $1\le h<N$ gives a sharp
positive-erasure example for both. When $h=0$, squared-bound equality is
again given by projection columns. The absolute-value bound at $h=0$
is attained by nonzero constants at $t=0$ and by spikes at $t=f$.
For $1\le t<f$, projection columns have squared mass $L-L^2>0$
away from their peak and strict Cauchy–Schwarz there, so the
absolute-value bound is strict for nonzero $p$.

## Uniform control for linearly many erasures at the central degree

Suppose $f=2m+1$, $m\ge2$, and $t=m$. Then $L=1/2$.
For every $D$ with $h\le\lfloor(m+1)/32\rfloor$ and every polynomial on the cube
of degree at most $m$, one has
$$
P^2\le 2E_R,\qquad P\le 2S_R.
$$
The coarse condition $hL<1$
admits at most one erasure in this regime.

The feature Gram matrix on $D$ is $H=(\langle u_d,u_e\rangle)_{d,e\in D}$.
Whenever $z^{\mathsf T}Hz\le \tau\|z\|^2$ for every $z\in\mathbb R^D$
and $0\le\tau<1$, the erasure map $U:a\mapsto(\langle u_d,a\rangle)_{d\in D}$
obeys
$$
\|Ua\|^2=\langle a,U^{\mathsf T}Ua\rangle
\le \|a\|\,\|U^{\mathsf T}Ua\|
\le \sqrt{\tau}\,\|a\|\,\|Ua\|,
$$
because $\|U^{\mathsf T}z\|^2=z^{\mathsf T}Hz$. This includes $Ua=0$.
It gives $E_R\ge(1-\tau)E$, so the same peak proof works with
$L/(1-\tau)$ in both estimates.

For distinct $x,y$ at Hamming distance $d$, choose a coordinate $i$ where
they differ. In the kernel sum, every term indexed by $S$ avoiding $i$
with $|S|<t$ cancels with its partner indexed by $S\cup\{i\}$. What remains
is the signed sum over $t$-subsets avoiding $i$. In particular
$$
|K(x,y)|\le M := N^{-1}\binom{f-1}{t}.
$$
The bound is attained at distance $1$ and at distance $f$.
In general this already permits the estimate $\tau=L+(h-1)M$ if $h\ge1$.
For the central-degree result the distances between $1$ and $f$ give
smaller entries.

In the central case the remaining signed sum divided by $\binom{2m}m$ is
the mean of $(-1)^{|S\cap W|}$ over all $m$-subsets $S$ of $2m$ coordinates,
where $|W|=d-1$. Average over all such $W$, then interchange the averages.
By permutation invariance this is the mean over all such $W$ for any
fixed $S$. The generating polynomial for the signed counts of $W$ is
$(1-z)^m(1+z)^m=(1-z^2)^m$. Hence the normalized sum is zero if $d-1$
is odd and equals
$$
(-1)^a\binom ma\big/\binom{2m}{2a}
$$
when $d-1=2a$. For $1\le a\le m-1$ the absolute value is at most
$1/(2m-1)$. The ratio of successive absolute values is
$(2a+1)/(2m-2a-1)$, so the maximum on that interval is at an endpoint.
Thus $|K(x,y)|\le M/(2m-1)$ at every distance other than $0$, $1$, and $f$.

On $D$, let $A$ be the adjacency matrix for pairs at distance $1$ or $f$.
Its generators on the full cube under XOR are the $f$ unit vectors and
the all-ones vector. An unordered pair of distinct generators has a
unique XOR: two unit vectors identify their two coordinates, while a
unit vector and the all-ones vector identify the single unflipped bit.
The two types have weights $2$ and $f-1$, distinct when $f\ge5$.
Two distinct vertices therefore have at most two common neighbors.
The same bound holds in the induced graph on $D$. The diagonal of
$A^{\mathsf T}A$ is at most $h-1$, and each off-diagonal entry is at most
$2$. Its row sums are at most $3(h-1)$. For a real vector $x$, apply
$2x_jx_k\le x_j^2+x_k^2$ entrywise to this symmetric nonnegative matrix
to obtain $\|Ax\|^2\le 3(h-1)\|x\|^2$. Cauchy–Schwarz gives
$x^{\mathsf T}Ax\le\sqrt{3(h-1)}\|x\|^2$.

For $h\ge1$, bound the diagonal contribution to $z^{\mathsf T}Hz$ by
$\tfrac12\|z\|^2$, the entries at distance $1$ or $f$ by
$M|z|^{\mathsf T}A|z|$, and the remaining entries by
$$
\frac{M}{2m-1}\sum_{d\ne e}|z_dz_e|
\le \frac{(h-1)M}{2m-1}\|z\|^2.
$$
The estimate depends only on $m$ and $h$.
$$
\tau=\frac12+M\sqrt{3(h-1)}+\frac{(h-1)M}{2m-1}.
$$
The case $h=0$ satisfies the conclusion directly. The elementary estimate
$M=\tfrac12\binom{2m}{m}4^{-m}\le 1/(2\sqrt{m+1})$ follows by induction
from $m=0$, since the ratio for consecutive values of
$\binom{2m}{m}4^{-m}$ is $(2m+1)/(2m+2)$ and its square is at most
$(m+1)/(m+2)$. If $h\le(m+1)/32$, the square-root term in $\tau$ is
at most $\sqrt{3/32}/2\le1/6$ and the last term is at most $1/64$,
using $\sqrt{m+1}\le2m-1$ for $m\ge2$. Therefore $\tau<3/4$,
and $L/(1-\tau)\le2$. For instance, arbitrary sets of four erasures
are covered at $f=255$ and $t=127$.

## A family that requires a growing peak-squared factor

At the same central degree, take $p(x)=K(x,0)$ and erase the Hamming ball
of radius $2r+1$ about $0$, where $0\le r<m$. Its size is at most
$f^{2r+2}$ and the full peak squared is $1/4$. Put
$c_j=4^{-j}\binom{2j}{j}$. All positive even layers have zero kernel
values. In odd layer $2a+1$, the squared mass is
$$
\begin{aligned}
W_a
&=\binom{2m+1}{2a+1}M^2
   \left(\frac{\binom ma}{\binom{2m}{2a}}\right)^2 \\
&=\frac{2m+1}{4(2a+1)} c_m c_a c_{m-a}.
\end{aligned}
$$
The second identity follows from
$\binom ma^2/\binom{2m}{2a}
=\binom{2a}{a}\binom{2m-2a}{m-a}/\binom{2m}m$
and $M=c_m/2$.

For $a\le m/2$, use $c_j\le (j+1)^{-1/2}$ and
$m-a+1\ge(m+1)/2$ to bound $W_a\le 1/(\sqrt{2}(a+1)^{3/2})$.
For $a>m/2$, use $2a+1>m+1$ and $a+1\ge(m+1)/2$ to get
$W_a\le 1/(\sqrt{2}(m+1)\sqrt{m-a+1})$.
Summing from $a=r+1$ to $m$, with
$\sum_{a=r+1}^\infty(a+1)^{-3/2}\le2/\sqrt{r+1}$ and
$\sum_{j=1}^{m+1}j^{-1/2}\le2\sqrt{m+1}$, yields
$$
E_R\le \frac{\sqrt{2}}{\sqrt{r+1}}+\frac{\sqrt{2}}{\sqrt{m+1}}
\le \frac{2\sqrt{2}}{\sqrt{r+1}}.
$$
Thus the factor in $P^2\le C E_R$ must be at least
$\sqrt{r+1}/(8\sqrt 2)$ on this family. For any fixed $C$, a large
enough fixed $r$ gives counterexamples with a polynomial number of
erasures as $m$ grows. The polynomial exponent can depend on $C$.

## Verification

[Lean proof](PuncturedWalshNorm.lean) verifies the finite matrix energy
bound from column Gram row sums and the quadratic-form bound
$\sqrt{3(h-1)}$ from degree and codegree. The Walsh cancellation, the
folded-cube codegree bound, and the use of the matrix bound in
the peak inequalities are proved in the text.
