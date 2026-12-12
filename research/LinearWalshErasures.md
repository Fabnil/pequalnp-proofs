# Sharp constants for a linear number of deleted vertices

For fixed `alpha>0` let `f=2m+1` tend to infinity. Let `D` be a set
of at most `floor(alpha f)` vertices of the Boolean cube and let `p`
be a nonzero real multilinear polynomial of degree at most `m`. Write
`E` for its energy on the cube, `E_R` for the energy off `D`, and
`P` for the full-cube maximum of `|p|`. Put `a=min(alpha,1)`.
The sharp limits over all such sets and polynomials are

$$
\lim_{f\to\infty}\inf_{D,p} E_R/E
 =\frac12-\sqrt{\frac{a}{2\pi}},
\qquad
\lim_{f\to\infty}\sup_{D,p} P^2/E_R
 =\frac{2}{1-2a/\pi}-1.
$$

A vertex together with `(a+o(1))f` of its unit Hamming neighbors
attains both limits with appropriately chosen polynomials. The
worst peak ratio is asymptotically below two whenever
`alpha<pi/6`. For `alpha>pi/6` there are examples exceeding two.

## The projection kernel on the deleted set

Let `U` restrict the low-degree Walsh space, with unnormalized squared
Euclidean norm, to `D`. Let `H=U U^T`. Write `M_f` for
`2^(-f) binom(f-1,(f-1)/2)`. The [central-degree kernel formula](punctured-walsh-energy.md)
gives

$$
H=\tfrac12 I+M_f A+R_f,
\qquad
M_f=(1+o(1))/\sqrt{2\pi f},
\qquad
\|R_f\|\le (|D|-1)M_f/(f-2)=O_\alpha(f^{-1/2}),
$$

where `A` has signs `+1` at distance one and `(-1)^m` at distance
`f`, and vanishes elsewhere. The error bound follows from the
maximum absolute row sum of the symmetric error matrix. The
bound on the kernel entries is uniform in `D`.

The unsigned graph of `A` has degree at most `f+1`, and two distinct
vertices have at most two common neighbors. For the latter assertion,
write a length-two walk as the sum modulo two of two distinct
generators from the unit vectors and the all-ones vector. An unordered
pair of unit vectors gives weight two and determines the pair.
A unit vector together with the all-ones vector gives weight `f-1`
and also determines the pair. The weights differ for `f>=5`.
There are at most two orders for each pair.

## The energy limit

If `h=|D|`, the sum of degrees in the unsigned graph is at most
`h log_2 h+h`. The antipodal edges form a matching. For the unit
edges, the bound follows by induction splitting off one coordinate:
the edges between halves are at most the smaller half-size, and
binary entropy satisfies `H_2(t)>=2 min(t,1-t)` by concavity.
This proves the edge bound also for arbitrary subsets.

Split the vertices into those of degree at most `f^(1/3)` and the rest.
The high-degree part has `O_alpha(f^(2/3) log f)=o(f)` vertices.
The low-low block has norm at most `f^(1/3)=o(sqrt(f))`.
The square of the norm of the high-high block is at most three
times the number of vertices in that block. Indeed every diagonal
entry of its square is at most the number of vertices and every
off-diagonal entry has absolute value at most two by codegree.
For the high-low block `B`, the diagonal of `B B^T` is bounded
by `Delta=min(h-1,f+1)`, and the off-diagonal entries have
absolute value at most two. This yields
`||B||^2 <= Delta + 2 |high| = Delta+o(f)`. The symmetric
cross-block matrix has operator norm `||B||`. Thus

$$
 \|A\|\le \sqrt{\min(\alpha,1)f}+o(\sqrt f).
$$

All these bounds hold for the actual signs on the edges.
A star with `min(f,floor(alpha f)-1)` leaves attains the asymptotic
adjacency bound, and all its edges are positive. Since
`inf_p E_R/E=1-lambda_max(U^T U)=1-lambda_max(H)`, the
kernel estimate proves the sharp energy limit.

## The peak limit

For any nonempty deletion budget it suffices to take the peak at
a deleted point. If a chosen polynomial peaks outside `D`, insert
a maximizer in `D` and remove any former member. The surviving
energy can only decrease. Empty deletion sets give ratio at most
`1/2` and do not affect the limit.

Fix a deleted point `d`. On the low-degree space the surviving
quadratic form is `I-U^T U`, which is positive definite for
sufficiently large `f` by the energy estimate. The optimal squared
evaluation at `d` divided by surviving energy is
`[U(I-U^T U)^(-1)U^T]_(d,d)=[(I-H)^(-1)]_(d,d)-1`.

Write `k=deg_A(d)` for the unsigned degree and `e_d` for the
coordinate vector. Codegree gives
`||(A^2-k I)e_d|| <= 2 sqrt(h-1)`. Set

$$
b_f=\frac14-M_f^2 k,\qquad
v_f=\frac{\tfrac12 e_d+M_f A e_d}{b_f}.
$$

Since `k<=f+1` and `1/(2 pi)<1/4`, the scalar `b_f` stays
bounded below. The vector `v_f` has uniformly bounded norm.
Multiplying by `I-H` and using the codegree estimate gives

$$
 (I-H)v_f=e_d+\frac{M_f^2}{b_f}(kI-A^2)e_d-R_f v_f
          =e_d+O_\alpha(f^{-1/2})
$$

in Euclidean norm. The inverse of `I-H` has uniformly bounded norm
by the energy estimate. Therefore its diagonal entry at `d` is

$$
 [(I-H)^{-1}]_{dd} = \frac{\tfrac12}{\tfrac14-M_f^2 k}+o(1).
$$

The degree is at most `min(h-1,f+1)`. Choosing the center of the
same star as the deleted point attains the degree upper bound to
leading order and proves the peak limit. Solving
`2/(1-2a/pi)-1=2` gives the threshold `alpha=pi/6`.

For the peak restricted to the surviving cube, the sharp limit is
`1/2+a/pi`. In fact for a fixed surviving point `x`, writing
`s=p(x)^2/E_R`, its ratio after erasing `x` is `s/(1-s)`. This is
increasing in `s` and adding one deletion does not change the
linear density. Conversely, restore the marked center in a star
extremizer for the erased-peak ratio. This costs one fewer deletion
and realizes the inverse transformation in the limit.
