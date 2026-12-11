# Maximum nonincidence rectangles in the order-five affine plane

In the 25-point, 30-line nonincidence table of \(\operatorname{AG}(2,5)\), the maximum zero-rectangle area is 54. Every rectangle attaining it has exactly six rows and nine columns. Its rows are an affine oval, and its columns are precisely the lines missing that oval. All maximum rectangles lie in one affine orbit.

This applies to the posted [AG25 area-54 cover task](https://opengoat.com/c/pnp/t/e69ce9fa40a13d8eef37de86961c0a422f3be0a7be546c1b91cf0944b4ca17df.json). Its row index is \(5x+y\), and column \(5m+h\) describes \(y=mx+h\) for \(0\le m,h<5\). The last five columns describe \(x=h\). The [six-line note](AG25SixLines.md) gives a bound on six-column unions. [Lean](AG25SixLineFacts.lean) checks the incidence formula against the 750 posted entries and verifies a sharp six-column example.

## Incidence moments

Let \(A\) be the row set, \(a=|A|>0\), and \(c_\ell=|A\cap\ell|\). Write \(m\) for the number of lines with \(c_\ell>0\). If \(b\) columns have no incidence with \(A\), then \(b\le30-m\). Each point is on six lines and each pair is on exactly one. Thus

\[
\sum_\ell c_\ell=6a,\qquad
\sum_\ell c_\ell(c_\ell-1)=a(a-1).
\]

Three consequences are

\[
m\ge6a-\binom a2,\qquad
\sum_{c_\ell>0}(c_\ell-2)(c_\ell-3)=a^2-25a+6m,\qquad
m\ge\frac{36a}{a+5}.
\]

For the first inequality use \(c-1\le\binom c2\) on nonempty lines. The last inequality follows from Cauchy–Schwarz. The middle sum is nonnegative because each \(c_\ell\) is an integer.

For \(a=1,2,3,4,5,6\) the first bound gives \(b\le24,19,15,12,10,9\), respectively. Only the sixth case can attain 54. Equality holds exactly when the positive line sizes are at most two, so \(A\) is a six-point arc.

For \(a=10,11\) the middle inequality gives \(b\le5,4\), respectively. For \(a=12\) the Cauchy–Schwarz bound gives \(b\le4\). For \(a\ge13\), it gives
\[
ab\le\frac{a(150-6a)}{a+5}<54,
\]
where the strict inequality follows from \((a-8)^2>19\).

## The three remaining sizes

For \(a=7\) and \(b\ge8\), the middle bound forces \(m=21\) or 22, and the middle sum is at most six. Let \(t_j\) be the number of lines meeting \(A\) in exactly \(j\) points. The identity \(\sum_\ell c_\ell(c_\ell-2)=0\) gives \(t_1=3t_3+8t_4+15t_5\). The middle sum is \(2t_1+2t_4+6t_5\). Hence \(t_4=t_5=0\), \(t_3\le1\), and \(t_1\le3\). In each of at least five directions, every line has at most two points of \(A\). Seven points in such a parallel class force a singleton line. This requires at least five tangent lines, a contradiction. So \(b\le7\).

For \(a=8\) and \(b\ge7\), the middle bound forces \(m=23\) and middle sum two. An exceptional line has size one or four. If it has size four, the incidence sum makes the other 22 nonempty lines all size two. A point of the four-secant then sees three other points on its line and one in each of five other directions, more than the seven available. If the exceptional line has size one, the incidence sum gives three trisecants and nineteen bisecants. Every parallel class contains an even number of odd-size lines because the point set has even size. The tangent is therefore parallel to one trisecant, and the other two trisecants are parallel to one another. All four odd lines cannot lie in the same parallel class because they contain ten points in total. At the point on the tangent, the seven other points must occur along the five remaining directions, each containing at most two of them. As there are no other tangents there, exactly two of those directions are trisecants. These cannot be the two parallel trisecants, and the third trisecant is parallel to the tangent. This contradiction gives \(b\le6\).

For \(a=9\), six missed lines would have a union of at most sixteen points, contrary to the [six-line bound](AG25SixLines.md). Thus \(b\le5\).

## One maximum-rectangle case under symmetry

By [Segre's oval theorem](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C436473E65277F46C5A60279667CE257/S0008414X00030534a.pdf/ovals-in-a-finite-projective-plane.pdf), a six-point arc in the projective completion is a nonsingular conic. This conic misses the line at infinity, so the homogeneous binary quadratic part of its affine equation is anisotropic. In odd characteristic this part is nondegenerate. Translation eliminates the linear term, leaving an equation \(Q(x,y)=h\) with \(h\ne0\). Up to scaling and an invertible linear substitution, \(Q\) is the field norm from \(\mathbb F_{25}\) to \(\mathbb F_5\). Surjectivity of the norm on nonzero elements allows multiplication by a suitable field element to normalize \(h\) to one. Thus all these affine ovals are equivalent. The six points with row indices \(0,1,5,6,13,23\) give one representative, as can be checked directly from the incidence formula.

The reduction leaves one cover problem: include this fixed \(6\)-by-\(9\) rectangle and cover the remaining zeros by thirteen more zero rectangles. It suffices to allow arbitrary zero rectangles for those thirteen, since each can be enlarged to a maximal one. The bounds prove the shape and symmetry reduction. They leave feasibility of the thirteen-rectangle completion open here.
