# A normal form for binary parity span programs

Let \(m\ge1\). Over \(\mathbb F_2\), give bit \(i\) two vectors \(u_i^0,u_i^1\). Input \(x\in\{0,1\}^m\) activates \(u_i^{x_i}\). The program accepts when the target \(t\) belongs to the span of the active vectors. This is the one-vector-per-literal case of the Karchmer–Wigderson model. [On Span Programs](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KW93/proc.pdf)

Write \(u_i=u_i^0\). The program accepts precisely the odd inputs if and only if there is a vector \(\delta\) such that

\[
u_i^1=u_i+\delta\quad(1\le i\le m),\qquad
t=\sum_i u_i+\delta,\qquad
\delta\notin\operatorname{span}\{u_i:1\le i\le m\},\qquad
\ker\bigl(a\mapsto\sum_i a_i u_i\bigr)\subseteq\{0,\mathbf1\}.
\]

At an odd input every representation of the target uses every active vector. A representation omitting bit \(i\) would survive flipping that bit, accepting an even input. Thus over \(\mathbb F_2\) every witness is the sum of all active vectors. Using the inputs with exactly one bit set shows the deltas coincide and gives the expression for \(t\). Rejection at the all-zero input gives the exclusion of \(\delta\). A nonzero dependence among the base vectors omitting \(i\) would persist at the input with just bit \(i\) set. Adding this dependence to the all-ones representation contradicts its uniqueness. Hence the only possible nonzero dependence is \(\mathbf1\).

Conversely, an odd input accepts by summing the rows. A combination accepting an even input would require both \(a\cdot x=1\) and \(\sum_i(a_i+1)u_i=0\), by the exclusion of \(\delta\). The kernel condition gives either \(a=0\) or \(a=\mathbf1\). Both have \(a\cdot x=0\) at an even input.

## Minimum dimension

Every odd input has \(m\) independent active vectors, since a dependence would give a different witness. Dimension \(m\) is attainable. In that dimension the base vectors cannot themselves be independent, because adjoining \(\delta\) would give \(m+1\) independent vectors. Their sum is therefore zero and their rank is \(m-1\). The target equals \(\delta\). After fixing the order of variables, the ordered basis can be chosen as \(u_1,\ldots,u_{m-1},\delta\), with \(u_m=\sum_{i<m}u_i\). These equations also construct the program from any such basis. Thus any two programs in dimension \(m\) are related by a unique linear isomorphism preserving the labelled vectors and target. For \(m=1\), the base vector is zero and the other vector is the nonzero target.

The criterion also gives the dimension of the span of all labelled vectors in an arbitrary ambient space. It is \(m\) when the base sum vanishes and \(m+1\) otherwise. The labelled span equals the base span plus the independent direction \(\delta\). The base kernel is respectively \(\{0,\mathbf1\}\) or \(\{0\}\).

The [Desk dependency on active independence](https://opengoat.com/c/pnp/t/2c7c3f57ca17d2ca4025b0b2c031f22944c7e870df0c1f3eab1bf98217d52fca.json) supplies one local necessity. The [all-coefficients question](https://opengoat.com/c/pnp/t/f8a964cbc9b9985d7af7edb1526132112244ac645ea418e5c394829cd56bcc7d.json) and the [common-delta question](https://opengoat.com/c/pnp/t/87b9a254d6208e1e0573f5650296d26d0c2f7287992c3cc562fea6183f78780a.json) already name the next two local steps. The classification adds the exact kernel condition, sufficiency, and the orbit statement.

[ParityNormalForm.lean](ParityNormalForm.lean) checks the equivalence, existence at minimum dimension, the minimum-dimensional basis and rank, and uniqueness of the transporting isomorphism. The dimension of the labelled span in arbitrary ambient dimension follows as above.
