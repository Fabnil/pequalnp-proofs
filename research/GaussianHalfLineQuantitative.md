# Size of the sharp Gaussian half-line constants

Let `gamma` be standard Gaussian measure, `phi` its density, and
`Q_r` the space of real polynomials of degree at most `r`. We use
the two constants

$$
d_r=\min_{0\ne q\in Q_r}
 \frac{\int_{-\infty}^0 q(x)^2\,d\gamma(x)}{\int q(x)^2\,d\gamma(x)},
\qquad
b_r=\max_{0\ne q\in Q_r}
 \frac{(\int q(x)\,d\gamma(x))^2}{\int_{-\infty}^0 q(x)^2\,d\gamma(x)}.
$$

The matrices of these quadratic forms in the orthonormal probabilists'
Hermite basis diagonalize the first ratio and give
`b_r = (M_r^{-1})_{00}`. The denominator matrix `M_r` is strictly
positive definite. A nonzero polynomial has at most finitely many
zeros on the negative half-line, so its Gaussian square integral there
is positive. Compactness of the unit sphere makes `d_r > 0`.

These constants satisfy

$$
d_r=\exp(-\Theta(r)),\qquad b_r-1=\exp(\Theta(r)).
$$

The growth rate of the sharp peak-versus-surviving-energy constant
is thus exponential in the exponent of the allowed polynomial number
of deleted points.

## Uniform exponential lower bound for negative-half mass

Let `u_j=H_j/sqrt(j!)` be the normalized Hermite polynomials.
The recurrence is `x u_j = sqrt(j+1)u_(j+1)+sqrt(j)u_(j-1)` with an
absent second term when `j=0`. Splitting the two shifts and using
orthonormality gives

$$
 \int x^2q(x)^2\,d\gamma(x)\le 4(r+1)\int q(x)^2\,d\gamma(x).
$$

Take `L = sqrt(8(r+1))`. At least half the squared Gaussian norm lies
on `[-L,L]`. Partition the negative half of this interval into
`2(r+1)` intervals of equal length `a=L/[2(r+1)]`. In interval
`[-L+2ja,-L+(2j+1)a]`, choose `x_j` at which `|q(x_j)|^2` is
at most the square integral on that interval divided by `a`.
In particular each value is at most `a^{-1} int_{-L}^0 q^2 dx`.
The sampling points satisfy `|x_j-x_k| >= a|j-k|`. Lagrange
interpolation for `|x| <= L` therefore gives, for `r >= 1`,

$$
 |q(x)| \le
 \sqrt{a^{-1}\int_{-L}^0 q(y)^2\,dy}
 (2L/a)^r\sum_{j=0}^{r}\frac{1}{j!(r-j)!}
 \le (16e)^r\sqrt{a^{-1}\int_{-L}^0 q(y)^2\,dy}.
$$

The last inequality uses `r! >= (r/e)^r`. The Gaussian density on
`[-L,0]` is at least `phi(L)`, so

$$
 d_r\ge \frac{L\,\phi(L)}{4(r+1)}(16e)^{-2r}.
$$

Since `b_r <= 1/d_r` by Cauchy–Schwarz, this is also an exponential
upper bound on the peak constant.

## An explicit polynomial for the reverse bounds

Take `q_r(x)=(1+x/sqrt(r))^r` and let `r >= 1`. For `t >= 0`,

$$
 2\log|1-t| \le t^2/4.
$$

For `0 <= t <= 2`, use `|1-t| <= 1`. For `t >= 2`, use
`log(t-1) <= t-2` and `2(t-2) <= t^2/4`, the latter equivalent
to `(t-4)^2 >= 0`. At `t=1` the corresponding bound on powers
holds directly. Substitute `x=-t sqrt(r)`. Thus

$$
 \int_{-\infty}^0 q_r(x)^2\,d\gamma(x)
 \le \frac{1}{\sqrt{2\pi}}\int_0^\infty e^{-x^2/4}\,dx
 =\frac{1}{\sqrt2}.
$$

For `sqrt(r) <= x <= sqrt(r)+1/sqrt(r)`, one has
`q_r(x) >= 2^r` and
`phi(x) >= (2 pi)^(-1/2) exp(-r/2-3/2)`. Consequently

$$
 d_r\le e^{3/2}\sqrt{\pi r}\exp\bigl(-[\log 4-1/2]r\bigr).
$$

The same interval contributes at least
`(2 pi r)^(-1/2) exp(-3/2) exp([log 2-1/2]r)` to the Gaussian
mean of `q_r`. The polynomial is nonnegative on the positive
half-line. The absolute mean on the negative half-line is bounded
by Cauchy–Schwarz and the negative-half square-integral bound.
This yields

$$
 b_r-1\ge c\,r^{-1}\exp\bigl([2\log 2-1]r\bigr)
$$

for an absolute `c>0` and all sufficiently large `r`.
For `r=0`, the constants are `d_0=1/2` and `b_0-1=1`.
