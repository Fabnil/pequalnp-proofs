# One affine dependence in each of two free trees permits degree four

The [sharp degree bound on the full phase cube](ForcedFiberSelectors.md) uses independent reference bits within each free tree. Even a product of two affine promises, with one dependence per tree and no equations between trees, can give a forced bit of degree four with two free trees.

## Six clauses and six queried pairs

Use free roots $g,h$ with leaves $G_x,G_y,G_s$ and $H_u,H_v,H_t$. Make three equal copies of each root for three disjoint queried pairs, one per leaf. The queried phase coordinates are $x,y,s,u,v,t$, and their promise is

$$
s=x\oplus y,\qquad t=u\oplus v .
$$

The four parameter bits $x,y,u,v$ remain independent. In a lift, each leaf is its root XOR its named phase bit. The raw 2-CNF is the root-copy equalities together with

$$
(g\lor\neg G_s)\land(g\lor h)\land(g\lor\neg H_u)\land
(G_y\lor H_v)\land(\neg G_s\lor H_t)\land(h\lor H_v).
$$

The two stars already give only two free choices of root after the phases are fixed. The signed quotient and removal of unused vertices cannot increase that count. The formula and output coordinate $g$ are fixed for all inputs, and the affine promise is given by two explicit equations.

## Full image and a forced quartic output

At $g=0$ the first three clauses require $x=y$, $h=1$, and $u=1$. The only additional constraint is $y\lor\neg v$. Thus $g=0$ is feasible exactly when $x=y$, $u=1$, and $v$ implies $y$.

At $g=1$, the last clause forces $h=1$ if $v=0$. The other active requirements are $H_v=1$ when $y=1$ and $H_t=1$ when $x=y$. At $v=0$ they are consistent exactly when $x\ne y$ or $u=0$. At $v=1$ they require $h=0$ when $y=1$ and $h=u$ when $x=y$. They are inconsistent exactly when $y=1$, $x=y$, and $u=1$. In both cases feasibility is complementary to the $g=0$ condition. This proves full image on the promise and shows that all lifts agree on $g$.

Over $\mathbb F_2$, on the four independent coordinates this bit is

$$
g=1+(1+x+y)u(1+v+yv).
$$

The squarefree coefficient on $xyuv$ is one. Equivalently the bit is zero at exactly three of the sixteen points. This degree is intrinsic to the affine promise because any two affine parameterizations differ by an affine bijection. [Lean checks lift feasibility and the multilinear expansion](AffineForcedQuartic.lean)

## Quadratic bound with one free choice

Suppose the phases form an arbitrary affine space and the projected raw 2-CNF has only one free root $g$. Every globally forced raw bit has degree at most two on the affine space. For a retained coordinate in the free tree, forcedness is equivalent to forcedness of its root, whose value differs from the coordinate by an affine offset. We prove the root and the erased-port cases separately.

Fix all but any three independent affine input coordinates. Each raw literal is an affine function of those three coordinates plus either zero or $g$. A clause involving $g$ rules out one root value at every point of an affine plane, possibly the entire cube. More precisely the active set is defined by one affine equation, and on that set the excluded value is affine. For one $g$ literal the equation says that the other literal is false. For two $g$ literals the equation says that their two affine offsets agree. Each nonempty set excluding a particular root value is therefore a whole affine plane or larger, or one of two parallel lines on which opposite values are excluded.

The two root-value classes cover the cube, and each point is excluded from the opposite root value by some clause. If the two classes have odd size, neither can be a singleton because every nonempty exclusion has at least two points. Let $S$ be the three-point class and let $H$ be its affine plane, with fourth point $z$. A clause excluding the $S$ value at $z$ cannot do so on a plane or larger. The only affine plane disjoint from $S$ is the complement of $H$, which omits $z$. Hence it excludes that value on a line through $z$, and excludes the other value on a parallel line contained in $S$. The common nonzero direction lies in the direction space of $H$. Its translate from $z$ gives another point of $H$, hence a point of $S$, contradicting that the first line avoids $S$. Both root-value classes have even size, so this three-coordinate restriction has no cubic coefficient. Fixing the other coordinates arbitrarily then rules out every monomial of degree at least three.

For an erased tree with one used port, keep that port $q$ and project away every other erased port by 2-CNF elimination. Any raw output in the erased tree differs from $q$ by an affine offset. Fix all but three independent affine parameters as above. Let $B$ be the clauses independent of $q$. For each sign $s$ of $q$, the other clauses amount to affine requirements from the anchored literals and a list of requirements of the form $g=\alpha(p)$ from the free tree, where $p$ is the parameter triple and $\alpha$ is affine. Let $T_s$ be the affine space satisfying the anchored requirements and equality of all the prescribed values of $g$. If there are prescribed values, on $T_s$ they agree with a single affine function $\alpha_s$. A point in $T_s$ permits $q=s$ precisely when $B$ permits $g=\alpha_s$ there, or when $B$ has some root value there if the list is empty.

Write $S_s$ for the forced value classes of $q$. Assume both sizes are odd, and rename signs so $S_1$ has more points. Since $S_1\subseteq T_1$ and $|S_1|>4$, $T_1$ is the whole cube. Its list of requirements for $g$ is nonempty. An empty list would make $q=1$ feasible everywhere because $B$ always has some root value. If $S_0$ is a singleton, a clause of $B$ must reject $g=\alpha_1$ there and nowhere else. A nonempty violation set after affine substitution has at least two points, since a binary clause supplies at most two equations. This excludes a singleton class.

Thus $S_0$ has three points. If $T_0$ is also the whole cube, both lists must be nonempty and $\alpha_0,\alpha_1$ must differ everywhere. Otherwise at a point of equality, one feasible sign makes both signs feasible. Then $B$ forces its root on the whole cube and $q$ is that root plus an affine function, up to the choice of names. The root case excludes an odd-sized class. If $T_0$ is proper it is the plane spanned by $S_0$. An empty $g$ list for $q=0$ would make that entire plane feasible, so the list is nonempty. Let $z$ be the fourth point of $T_0$. On $T_0$, the functions $\alpha_0,\alpha_1$ differ everywhere, since a feasible sign at an equality point would give both signs. At $z$ a clause of $B$ rejects $g=\alpha_0$.

If the functions agree outside $T_0$, then the violation of that clause under $\alpha_0$ lies in $T_0$ because $q=1$ is feasible outside. It avoids $S_0$, so it is a singleton, which is impossible. If the functions differ outside $T_0$, they are opposite everywhere. With the reference orientation shifted by $\alpha_0$ the two prescribed values are then zero and one. The rejecting clause cannot exclude the first value on an affine plane through $z$ disjoint from $S_0$. It must exclude it on a line, with a parallel opposite-exclusion line contained in $S_0$ because $\alpha_1$ is feasible at all other points. The same translation contradiction as in the root case applies. Thus the erased output also has even classes on every triple restriction.

With no free roots, an erased forced port has two disjoint affine feasibility sets covering the parameter space, since fixing its value leaves only affine requirements on the public coordinates. They are complementary affine hyperplanes or one sign is constant. Anchored variables already have affine values. Thus the first failure of the $r+1$ bound on affine promises occurs at two retained free roots. The example shows why a parameter counting only equations *between* trees is insufficient for the full-cube degree proof.

## Global bound with internal restrictions and coupling

First project the promised reference domain to the retained and anchored coordinates. An erased one-port tree can realize any value of its used port at every choice of its references. Thus the feasible choices of a used port and the retained raw values depend only on the projected references. A forced output in an erased tree can add an affine offset in the omitted references when recovering its coordinate. These offsets preserve the bounds below.

Let $W$ be the affine space of projected references and let $V_i$ be the coordinate space of tree $i$, including the anchor. Write $D$ for the direction space of $W$. Let $U_i=D\cap V_i$, $U=\bigoplus_i U_i$, and $\delta=\dim D-\dim U$. Call a free tree restricted if $U_i$ is a proper subspace of $V_i$, and let $e$ be the number of such trees. Then every globally forced output has degree at most

$$
r+e+1+\delta.
$$

Choose independent coordinates on $D$ from bases of the $U_i$ and a basis of a complement of dimension $\delta$. Fix the complement coordinates. The remaining phase parameters vary in an affine product over the trees. Within this product, fix all tree parameters except one. In the frozen trees each raw coordinate is a fixed signed copy of its root, or a constant at the anchor. Substitute these copies and project away the unused roots by 2-CNF elimination. If the forced output lies outside the varying tree, keep its root or used port as one private bit. The one-root proof bounds the degree in the varying free parameters by two. The corresponding anchor restriction has no free root and gives degree at most one. Restricting multilinear coefficients as in [ProductCubeDegree.lean](ProductCubeDegree.lean) therefore bounds all monomials by two per free tree and one from the anchor.

For two unrestricted free trees the two-tree obstruction of [ForcedFiberSelectors.md](ForcedFiberSelectors.md) still applies inside this product. After fixing the other trees and all but two coordinates in each of the two trees, the six public raw values give precisely the same two independent antipodal choices as on the full cube. The anchor obstruction also applies with any unrestricted free tree. On a line in the anchor's allowed affine space, each anchored coordinate is a signed copy of the varying bit or constant. The same four-coordinate 2-CNF projection is available. Thus a monomial with a quadratic factor from an unrestricted tree cannot have another quadratic factor from an unrestricted tree or any anchored factor. Taken together, the unrestricted trees and anchor contribute at most $r-e+1$ factors. The restricted trees contribute at most $2e$. Allowing the previously fixed $\delta$ coordinates adds at most $\delta$ factors, by the same argument of restricting coefficient polynomials.

In particular any product of affine promises has a linear forced-degree bound. With no anchored phases the per-tree bound alone gives $2r$ on such products. The quartic example attains this last bound at $r=2$. The previous $r+1$ theorem is recovered when all reference directions are independent.
