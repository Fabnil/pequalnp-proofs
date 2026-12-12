# Sharp energy and peak bounds after polynomially many cube erasures

Let $m_f$ be integers with $(f-2m_f)/\sqrt f\to b\in\mathbb R$. For a
real polynomial $p$ of degree at most $m_f$ on the Boolean cube and an
erasure set $D$, put
$$
E=\sum_x |p(x)|^2,\qquad E_R=\sum_{x\notin D}|p(x)|^2,\qquad P=\max_x|p(x)|.
$$
The peak includes erased points. Fix $C\ge0$ and let $r=\lfloor C\rfloor$.
Write $h_j$ for the orthonormal probabilists' Hermite polynomials of
standard Gaussian measure $\gamma$, with $h_0=1$. Let
$$
M_r(b)_{ij}=\int_{-\infty}^{b} h_i(t)h_j(t)\,d\gamma(t)
\quad(0\le i,j\le r).
$$
Then, as $f\to\infty$,
$$
\begin{aligned}
\inf_{\substack{|D|\le f^C\\p\ne0}}\frac{E_R}{E}
   &\longrightarrow \lambda_{\min}(M_r(b)), \\
\sup_{\substack{|D|\le f^C\\p\ne0}}\frac{P^2}{E_R}
   &\longrightarrow (M_r(b)^{-1})_{00}-1.
\end{aligned}
$$
The bounds are uniform in the positions of the erased points and the
polynomial. Hamming balls of radius $r$ in an $(f-1)$-face attain
both limits. The first limit is positive, so $E_R>0$ for every nonzero
$p$ in the range and all sufficiently large $f$. The peak estimate
also bounds $P/(\sum_{x\notin D}|p(x)|)$, by
$E_R\le P\sum_{x\notin D}|p(x)|$.

At the median $b=0$, the limits are $1/2$ for energy and $1$ for
peak squared when $0\le C<1$. For $1\le C<2$, the two constants
are $1/2-1/\sqrt{2\pi}$ and $(\pi+2)/(\pi-2)$, respectively.
They are $\exp(-\Theta(r))$ and $\exp(\Theta(r))$ as $r$ grows.
[Quantitative estimates](GaussianHalfLineQuantitative.md)
The [linear-density result](LinearWalshErasures.md) resolves the
finer limit for $|D|\le\alpha f$, with sharp threshold
$\alpha=\pi/6$ for a limiting factor of two in the peak bound.

The prior [linear erasure estimate](punctured-walsh-energy.md)
guaranteed survival for a small linear budget.
[Hogan and Lakey](https://arxiv.org/abs/1812.08905) analyze eigenspaces
of the analogous projection for Hamming-ball erasures.
[Weinberger](https://arxiv.org/abs/2610.12358) controls subspace
concentration at a large-deviation scale. The results here address
arbitrary erasure locations and the central-limit window for degree.

## 1. Reduction to a function supported on erased points

Use counting measure for vectors indexed by cube points. Let $\Pi$
be their orthogonal projection onto Walsh characters of weight at
most $m_f$. They span the degree-at-most-$m_f$ polynomials. Write
$Q=I-\Pi$. For $D\ne\varnothing$, the largest erased fraction is the
squared norm of the restriction operator from $\operatorname{im}\Pi$
to $\mathbb R^D$. Its adjoint projects the zero extension of a vector
on $D$. Thus
$$
\inf_{0\ne p\in\operatorname{im}\Pi}\frac{E_R}{E}
 =\inf_{\substack{\|a\|_2=1\\\operatorname{supp}a\subseteq D}}
    \langle a,Qa\rangle .
$$
Identify a cube point with a subset of $[f]$. For independent signs
$z=(z_1,\dots,z_f)$, write $z^x=\prod_{i\in x}z_i$ and
$F_a(z)=\sum_x a_x z^x$, so $\mathbb E F_a^2=\|a\|_2^2$.
With $X_f=f^{-1/2}\sum_i z_i$ and $b_f=(f-2m_f)/\sqrt f$,
$$
\langle a,Qa\rangle=\mathbb E\big[F_a^2\mathbf1_{X_f<b_f}\big].
$$

## 2. The limiting distributions of levels

Let $\|a\|_2=1$ and $h=|\operatorname{supp}a|\le f^C$. The law of $X_f$
with weight $F_a^2$ is a probability measure. Its characteristic
function is
$$
\varphi_{f,a}(t)=
 \sum_{d=0}^f c_{f,d}\cos(t/\sqrt f)^{f-d}
                 (i\sin(t/\sqrt f))^d,
\qquad
c_{f,d}=\sum_{|x\triangle y|=d}a_xa_y.
$$
Expand the square and take the expectation coordinate by coordinate.
A coordinate in $x\triangle y$ contributes the sine times $i$,
and every other coordinate contributes the cosine.
Cauchy–Schwarz gives $\sum_d|c_{f,d}|\le(\sum_x|a_x|)^2\le h$.
[Checked finite identity and tail estimate](WalshSparsityCharacteristic.lean)

Set $k=\lfloor 2C\rfloor$. Uniformly on any fixed compact interval
of $t$, the tail after $d=k$ is $O(f^{C-(k+1)/2})=o(1)$ by
$|\sin(t/\sqrt f)|\le |t|/\sqrt f$. Also
$$
\cos(t/\sqrt f)^f\to e^{-t^2/2},\qquad i\sqrt f\tan(t/\sqrt f)\to it .
$$
The rescaled coefficients $c_{f,d}f^{-d/2}$ for $0\le d\le k$ remain
bounded, uniformly in $a$. Evaluate the truncated sum at $k+1$
distinct fixed values of $t$ and divide by the cosine power, which
is bounded away from zero at those points for large $f$. The
Vandermonde matrices at the nodes $i\sqrt f\tan(t/\sqrt f)$ converge
to an invertible Vandermonde matrix. The right-hand sides are
bounded by the characteristic-function bound and the tail estimate.

On any sequence of dimensions and admissible $a$, pass to a
subsequence on which the rescaled coefficients converge. The
characteristic functions converge pointwise to $e^{-t^2/2}B(it)$
for a real polynomial $B$ of degree at most $k$ with $B(0)=1$.
By the continuity theorem this is the characteristic function
of a probability measure. The identity
$\int e^{itx}H_j(x)\,d\gamma(x)=(it)^j e^{-t^2/2}$ for the
unnormalized Hermite polynomials $H_j$ identifies the limit with
$p(x)\,d\gamma(x)$ for a polynomial $p$ of degree at most $k$,
using uniqueness of the Fourier transform of a finite signed
measure. Positivity of the limit implies $p\ge0$ everywhere.
Its degree is even and at most $2r$.

Every real nonnegative univariate polynomial of degree at most $2r$
is the sum of two real polynomial squares of degree at most $r$.
Group nonreal roots into conjugate pairs and take half the
multiplicity of each real root to express it as the absolute
square of a complex polynomial on the real line. Each of the
two real squares has fraction at least $\lambda_{\min}(M_r(b))$
of its Gaussian integral below $b$ by the Rayleigh principle.
The limit gives the same bound on the liminf of the mass below
$b_f$, since $b_f\to b$ and the limiting measure has no atom at $b$.
Both $M_r(b)$ and $I-M_r(b)$ are positive definite because a
nonzero polynomial has positive Gaussian square integral on each
open half-line at $b$.

For sharpness take a polynomial $q$ of degree at most $r$ attaining
the Rayleigh minimum. Take $F_a(z)$ proportional to $q(X_{f-1})$
on the first $f-1$ coordinates. Its Walsh support lies in the
radius-$r$ Hamming ball on those coordinates. Encoding an increasing
list of up to $r$ coordinate indices padded by zeros injects the
ball into $f^r$ possibilities. The normalized sums satisfy
$\mathbb E e^{tX_f}\le e^{t^2/2}$, giving uniform integrability of
every fixed polynomial moment. The central limit theorem and
$X_f-X_{f-1}\to0$ in probability therefore give the limiting
Rayleigh quotient, including the indicator of $X_f<b_f$.

## 3. The full peak and a constrained variational problem

For the worst full peak, it suffices that the maximizing point
belong to $D$. If it survives, replace any erased point by that
maximizer, or erase it when $D$ was empty. This preserves the cap
on $|D|$ and cannot increase the remaining energy. Translation in
the cube moves the point to $0$ and preserves degrees.

For each $D$ containing $0$, set
$$
\mu_{f,D}=\min_{\substack{a(0)=1\\\operatorname{supp}a\subseteq D}}
      \langle a,Qa\rangle .
$$
The uniform energy bound supplies coercivity on $\mathbb R^D$
for large $f$. The competitor $a=\mathbf1_{\{0\}}$ shows that
$\mu_{f,D}\le\Pr(X_f<b_f)<1$. The minimizers have uniformly bounded
norm, and their minimum lies in $(0,1)$.

For a minimizer $a$, stationarity under variations supported in
$D\setminus\{0\}$ forces $(Qa)_D=\mu_{f,D}\mathbf1_{\{0\}}$.
The coefficient is the minimum itself, by taking the inner
product with $a$. Put $w=\Pi a$ and write $\mu=\mu_{f,D}$.
For every $v\in\operatorname{im}\Pi$, $(a-w)$ is orthogonal to $v$.
On $D$ it is the point mass of weight $\mu$, and outside $D$ it
equals $-w$. Therefore
$$
\mu v(0)=\sum_{x\notin D}w(x)v(x), \qquad
\sum_{x\notin D}w(x)^2=\mu w(0)=\mu(1-\mu).
$$
Cauchy–Schwarz gives $v(0)^2/E_R(v)\le(1-\mu)/\mu$ with equality
at $w$. Optimizing the full peak thus amounts to minimizing
$\mu_{f,D}$ over $D$ containing $0$.
[Checked finite dual step](ErasurePeakDual.lean)

## 4. Asymptotics of the constrained minimum

Symmetrize $F_a$ over the coordinate permutations, equivalently
condition it on $X_f$. Jensen bounds $\mathbb E[F_a^2\mathbf1_{X_f<b_f}]$
below by the restricted squared norm of the conditional expectation.
The functions
$$
K_{j,f}(X_f)=\binom fj^{-1/2}\sum_{|x|=j}z^x
$$
are orthonormal polynomials in $X_f$. Multiplication by $X_f$ gives
coefficients $\sqrt{(j+1)(1-j/f)}$ on $K_{j+1,f}$ and
$\sqrt{j(1-(j-1)/f)}$ on $K_{j-1,f}$, by counting the coordinate
chosen inside or outside each character. Starting with $1,X_f$,
this gives $K_{j,f}\to h_j$ coefficientwise for every fixed $j$.

The coefficient of $K_{j,f}$ in the conditional expectation is
$\beta_j=\binom fj^{-1/2}\sum_{|x|=j}a_x$. In particular $\beta_0=1$.
For the middle levels, Cauchy–Schwarz on each level gives
$$
\sum_{j=r+1}^{f-r-1}\beta_j^2
 \le \frac{|D|}{\binom f{r+1}}\|a\|_2^2=o(1).
$$
These terms can be omitted with $o(1)$ error in the restricted squared
norm, by orthonormality and the uniform bound on $\|a\|_2$.

What remains is $U_f(X_f)+(\prod_i z_i)V_f(X_f)$, where $U_f,V_f$
combine $K_{j,f}$ for $0\le j\le r$. This uses
$K_{f-j,f}=(\prod_i z_i)K_{j,f}$. Their polynomial coefficients
are uniformly bounded. The cross term tends to zero on $X_f<b_f$.
Condition on the first $f-1$ signs. The two evaluations of $U_fV_f$
are at normalized sums separated by $2/\sqrt f$. Away from the
threshold crossing, the difference is $O(f^{-1/2})$ times a fixed
polynomial in the absolute normalized sum, which has bounded
expectation. The crossing strip has probability $o(1)$ by the
central limit theorem and $b_f\to b$, and the factors are bounded
on that strip.

Pass to a subsequence on which the low coefficients converge.
Then $U_f$ tends to a polynomial $q$ of degree at most $r$ with
$\int q\,d\gamma=1$. The $V_f^2$ contribution is nonnegative.
Uniform integrability and the vanishing cross term give
$$
\liminf_{f\to\infty}\min_D\mu_{f,D}
 \ge \min_{\substack{\deg q\le r\\\int q\,d\gamma=1}}
                \int_{-\infty}^{b}q(t)^2\,d\gamma(t).
$$
Conversely use a minimizing $q$ in
$F_a=q(X_{f-1})/\mathbb E q(X_{f-1})$. It has constant coefficient
$1$, obeys the budget, and its restricted square integral tends to
the Gaussian value. In the Hermite basis, the mean constraint
fixes the first coefficient to $1$. The minimum is
$1/(M_r(b)^{-1})_{00}$, giving the full-peak limit.

For the surviving peak, a marked surviving point of ratio
$s=v(x)^2/E_R(v)$ has ratio $s/(1-s)$ if it is also erased.
Both theorems allow a budget $A f^C$ with any fixed $A\ge1$,
since all upper estimates on concentration absorb the constant $A$
and the lower examples fit in $f^C$. Thus adding one erasure leaves
the limiting full-peak theorem unchanged. Conversely, restore
the marked point in the full-peak extremizing example. The
surviving-peak limit is $1-1/(M_r(b)^{-1})_{00}$.

Lean verifies the finite characteristic-function expansion,
the control of the tail coefficients and the dual identity for the
peak. The limiting arguments, sharp families and refinements
in the linked notes are proved in text.
