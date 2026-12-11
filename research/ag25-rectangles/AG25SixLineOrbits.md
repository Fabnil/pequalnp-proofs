# Six affine lines and their three extremal configurations

Any \(q+1\) distinct lines in \(\operatorname{AG}(2,q)\), \(q\) odd, cover at least
\[
\binom{q+1}{2}+\left\lceil \frac q3\right\rceil
\]
points. In particular six lines in \(\operatorname{AG}(2,5)\) cover at least seventeen points, even with repeated directions. At equality there are exactly three affine orbits of six-line sets.

## The projective count

Add the line at infinity \(\ell_\infty\) to the \(q+1\) selected lines and dualize to a set \(S\) of \(q+2\) points in \(\operatorname{PG}(2,q)\). For a dual line \(\ell\) let \(r_\ell=|\ell\cap S|\) and let
\[
I(S)=\sum_{\ell:\,r_\ell\ge3}\binom{r_\ell-1}{2}.
\]
The number of dual lines meeting \(S\) is
\[
(q+2)(q+1)-\binom{q+2}{2}+I(S)=\binom{q+2}{2}+I(S).
\]
This follows by counting incidences and pairs of points in \(S\), since \(r-\binom r2+\binom{r-1}{2}=1\) for \(r>0\). Subtracting the \(q+1\) primal points on \(\ell_\infty\), the affine union size is \(\binom{q+1}{2}+I(S)\). Repeated directions contribute to \(I(S)\) through dual lines containing the point representing \(\ell_\infty\).

There are at most two points of \(S\) at which all \(q+1\) lines are bisecants. Every point outside all lines with \(r_\ell\ge3\) is of this type, since the other \(q+1\) points must occur one on each line through it. If there were three such points, take them as the three coordinate points. Write the remaining \(q-1\) points as \([x:y:z]\), with all three coordinates nonzero. For each coordinate point the ratios parametrizing its remaining \(q-1\) lines, respectively \(z/y,\ x/z,\ y/x\), range over all of \(\mathbb F_q^\times\). Each list has product \(-1\), but the three ratios multiply to \(1\) at each \([x:y:z]\). This is impossible in odd characteristic. This is the Bichara–Korchmáros internal-nucleus lemma. [Ball and Csajbók, Lemma 2](https://arxiv.org/abs/1711.10876)

Hence at least \(q\) points of \(S\) occur on a line with \(r_\ell\ge3\). For \(r\ge3\), \(r\le3\binom{r-1}{2}\), so \(q\le 3 I(S)\). For \(q=5\) the lower bound on the union is \(15+2=17\).

The asymptotic improvement of Ball and Csajbók applies even when there is no internal nucleus. If \(a_j\) denotes the number of lines with \(r_\ell=j\), then \(a_1=\sum_{j\ge3}j(j-2)a_j\), by counting lines through each point of \(S\). Therefore the number of odd secants is at most \(4I(S)\). Their \(2q-O(1)\) bound for odd secants yields an affine union of at least \(\binom{q+1}{2}+q/2-O(1)\). The dual configuration formed by a conic and an external point has \(I(S)=(q-1)/2\), so the estimate is sharp up to an additive constant. [Ball and Csajbók, Theorem 1](https://arxiv.org/abs/1711.10876) · [Blokhuis and Mazzocca, Proposition 8](https://arxiv.org/abs/0911.4370)

## Equality for \(q=5\)

When the union has seventeen points, \(I(S)=2\), so the only lines containing at least three points of \(S\) are exactly two trisecants. Suppose these trisecants were disjoint on \(S\). Their intersection \(O\) lies outside \(S\), and the seventh point \(N\) lies on neither trisecant. Projection through \(N\) gives a bijection between the five points other than \(O\) on the first line and the five other than \(O\) on the second. Each side contains three points of \(S\), so at least one point of \(S\) projects to another. This would give a third trisecant through \(N\).

Thus the two trisecants meet at \(E\in S\). Removing \(E\) leaves a six-point set with no collinear triple, hence a nonsingular conic by Segre's oval theorem. The two conic points outside the trisecants have tangents through \(E\), so \(E\) is external. Conversely a conic plus an external point has two trisecants when \(q=5\) and gives \(I(S)=2\). [Segre, *Ovals in a Finite Projective Plane*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C436473E65277F46C5A60279667CE257/S0008414X00030534a.pdf/ovals-in-a-finite-projective-plane.pdf)

To recover an affine configuration we distinguish the point of \(S\) dual to \(\ell_\infty\). Up to projective transformations there is one unmarked conic–external-point configuration, since ordered pairs of distinct conic points are equivalent and the tangent pair determines \(E\). In a conic parametrization with the tangent points at \(0,\infty\), the stabilizer consists of \(t\mapsto at\) and \(t\mapsto a/t\), \(a\in\mathbb F_5^\times\). Its respective orbits on marked points are the two tangent points, the four other conic points, and \(E\). Those marks lie on zero, one, and two trisecants respectively. In the primal affine chart this counts unordered parallel pairs.

The affine group has order \(25(25-1)(25-5)=12000\), and the three stabilizers of a mark have orders \(4,2,8\). The three affine orbit sizes are consequently \(3000,6000,1500\). The table uses the Desk order \(5m+b\) for \(y=mx+b\) and \(25+c\) for \(x=c\).

| Parallel pairs | Orbit size | Example columns |
| ---: | ---: | --- |
| 0 | 3000 | \(0,5,10,16,21,26\) |
| 1 | 6000 | \(0,1,5,10,21,29\) |
| 2 | 1500 | \(0,1,5,6,13,23\) |

An independent enumeration of all \(\binom{30}{6}=593775\) six-column unions from the Desk masks reproduced the minimum and the three counts. The projective argument and the orbit classification are textual proofs.
