# Full-orbit saturation of three affine spaces

Let \(H\) be a linear subspace of a binary vector space \(V\). Define the full-orbit saturation of \(S\subseteq V\) by

\[
\mathcal E_H(S)=\{y\in V:y+H\subseteq S\}.
\]

If \(S\) is a union of at most three affine subspaces, then \(\mathcal E_H(S)\) is a union of at most the same number of affine subspaces. The set is described by affine linear systems on the quotient \(V/H\). Four pieces can require six pieces after saturation. More generally, for every \(m\ge2\) there are \(m\) linear subspaces whose union has saturation requiring exactly \(\binom m2\) affine pieces.

## Affine fibers on the quotient

Write \(S=\bigcup_i C_i\), ignoring empty pieces. Fix a linear section \(s:V/H\to V\) of the quotient map. Write \(P_i\) for the affine image of \(C_i\) in the quotient. For each \(z\in P_i\), the fiber

\[
F_i(z)=\{u\in H:s(z)+u\in C_i\}
\]

is an affine coset of \(U_i=H\cap\operatorname{dir}(C_i)\). Every such coset has codimension \(c_i=\operatorname{codim}_H U_i\), independent of \(z\). Choose an affine section of the projection \(C_i\to P_i\) by lifting a basis of the direction of \(P_i\). Subtracting \(s(z)\) gives a representative of \(F_i(z)\) affine-linear in \(z\). In particular, the right sides of the equations defining a fiber relative to fixed normals of \(U_i\) are affine-linear functions on \(P_i\). Fibers outside \(P_i\) are empty. A quotient point is in the image of the saturation exactly when its fibers cover all of \(H\).

When \(c_i=0\), the piece contributes its entire projection \(P_i\) to the saturation. Outside those projections the piece contributes no point. Set these pieces aside. There are at most three pieces left, each with nonempty fibers of codimension at least one. Referring to a *half* or a *quarter* below means an available fiber of codimension one or two. The normal of a half is its unique nonzero defining linear functional over \(\mathbb F_2\).

## Classification with at most three proper fibers

**No half directions.** A union of three quarters or smaller fibers occupies at most three quarters of \(H\). There are no accepted quotient points in this case.

**Exactly one half direction.** A cover requires the half and two quarters, all present. They have total size exactly \(|H|\), so they partition \(H\). Both quarters lie in the opposite half. Their directions are equal, since disjoint affine hyperplanes inside one affine space are parallel. Let \(\lambda\) be the half's normal and choose \(\mu\) such that the common direction of the quarters is \(\ker\lambda\cap\ker\mu\). If the two directions are unequal, or the common direction does not lie in \(\ker\lambda\), the case is impossible. Otherwise let \(b(z)\) be the half's \(\lambda\)-value and let \(b_j(z),d_j(z)\) be the \(\lambda,\mu\)-values for each quarter. The necessary and sufficient constraints on the intersection of the three projections are

\[
b_1(z)=b_2(z)=1+b(z),\qquad d_1(z)+d_2(z)=1.
\]

The accepted quotient set is one affine subspace or empty.

**Exactly two half directions.** If the normals agree, the halves must both be present with opposite values. Equal or missing halves leave at least half the orbit uncovered, and the remaining piece occupies at most one quarter. Thus the accepted set is one affine condition on the intersection of the two projections. If the normals \(\lambda_1,\lambda_2\) are different, the two present halves miss the quarter where both equations are violated. The third fiber must be exactly that quarter. Its direction must be \(\ker\lambda_1\cap\ker\lambda_2\), and both its constants must be the violated constants of the two halves. These are affine constraints on the intersection of the three projections. Either way there is at most one affine piece.

**Three half directions.** If all normals agree, the qualifying points are those for which some two present halves have opposite values. Each of the three pairs gives one affine condition on its two projections. If exactly two normals agree, the only possible cover has the agreeing pair present with opposite values. Otherwise the present fibers form at most two differently directed halves and leave points unmarked. This gives at most one affine subspace. If the three normals are distinct, all three fibers must be present and their complementary equations must be inconsistent. Independent normals always give a consistent system. For dependent normals over \(\mathbb F_2\), the sole relation is \(\lambda_1+\lambda_2+\lambda_3=0\), and inconsistency is one affine parity condition on the complementary right sides. This gives at most one affine subspace.

Taking inverse images under the quotient map gives the asserted affine cover of the saturation. When at most two proper fibers remain, the classification gives at most one affine piece, with no piece for a single proper fiber. Adding back the full-orbit pieces therefore keeps the total at most the original number of input pieces in all cases. The same reasoning without choosing any section shows that when two proper fibers cover an orbit, their directions within \(H\) are the same hyperplane of \(H\). This fact permits a second probe along that hyperplane.

## Four input spaces can require six output spaces

Let \(m\ge2\), let \(E_{ij}\) for \(1\le i<j\le m\) be independent coordinate spaces, each of dimension \(r\), and put \(W=\bigoplus_{i<j}E_{ij}\). Let \(H\) be any nonzero binary vector space and let \(\lambda:H\to\mathbb F_2\) be nonzero. In \(V=H\oplus W\), take

\[
P_i=\bigoplus_{j\ne i}E_{\min(i,j),\max(i,j)},\qquad
C_i=\{(u,z):z\in P_i,\ \lambda(u)=\ell_i(z)\}.
\]

Choose each \(\ell_i:P_i\to\mathbb F_2\) linear so that \((\ell_i+\ell_j)|_{E_{ij}}=f_{ij}\) is nonzero on every edge block. For instance, set the lower endpoint's restriction on each block to zero and the upper endpoint's restriction to a chosen nonzero functional. All \(C_i\) are linear subspaces.

A nonzero vector \(z\in W\) belongs to two different \(P_i\) precisely when it lies in a single edge block \(E_{ij}\), in which case these are the only two projections containing it. Its two fibers cover \(H\) precisely when \(f_{ij}(z)=1\). At zero all fibers use \(\lambda=0\) and fail to cover \(H\). The saturation therefore projects exactly to

\[
Y=\bigcup_{i<j}\{z\in E_{ij}:f_{ij}(z)=1\}.
\]

These \(\binom m2\) disjoint affine pieces suffice. They are also necessary when \(2^{r-1}\ge\binom m2\). If an affine subspace inside \(Y\) meets two different blocks, it cannot contain two distinct points \(a,b\) of one block and a point \(c\) of another. It would also contain \(a+b+c\), with two nonzero coordinate blocks, outside \(Y\). Such a mixed subspace therefore covers at most one point of each block. In a cover by fewer than \(\binom m2\) affine spaces, each block has too many points to be covered by mixed spaces alone. Every block requires an affine piece confined to it, a contradiction. An affine cover of the saturation projects to an affine cover of \(Y\), so the lower bound holds before projection as well. Taking \(m=4,r=4\) gives six required affine pieces.
