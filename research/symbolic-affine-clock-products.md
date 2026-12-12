# Symbolic ordered products with bounded local polar rank

Fix a rank bound \(r\) and a number \(d\) of affine profile bits. Let a Boolean parameter \(a\) control the binary clock labels
\[
D(a)+L(u),\qquad Q(a,u)=c(a)+C(a)\cdot u+Q_0(u),
\]
where \(C,D\) are affine, \(c\) is quadratic, and the fixed \(Q_0\) has bounded polar rank. Letters are nondecreasing, have rank at most \(r\), and may otherwise be any prescribed maps evaluable with explicit images in polynomial time. For **any fixed binary interval** in the \(u\)-cube, one can partition the parameters into a polynomial list of systems of affine equations and at most one quadratic equation, such that on each system the complete interval product is fixed. In particular, decide whether any parameter has a prescribed endpoint or rank, and count all such parameters, in deterministic polynomial time.

The low polar rank lets us absorb \(Q_0\) into the affine profile. Its polar radical has bounded codimension. The difference \(Q_0(x+v)-Q_0(x)\) for a radical direction \(v\) is independent of \(x\), so its one remaining radical character can be represented by one additional linear form. The value of \(Q_0\) becomes a function of a fixed number of linear forms, with this function included in the letter table. Thus assume \(Q_0=0\) after this enlargement.

## Full blocks and translation of images

Write \(G=\mathbb F_2^{d+1}\) for the profile and scalar-bit label space, with the enlarged dimension understood. For fixed \(a\), the label at address \(u\) is
\[
z_0(a)+\sum_i u_i\eta_i(a),\qquad z_0=(D,c),\qquad \eta_i=(L_i,C_i),
\]
where \(L_i\) is the constant profile column. Let \(F_j(z)\) be the product over the full bottom-\(j\)-bit cube starting with offset label \(z\), with \(F_0(z)\) the single letter labeled \(z\). In increasing order,
\[
F_{j+1}(z)=F_j(z+\eta_j)\circ F_j(z).
\]
Every coordinate rank in this array is nonincreasing. There are at most \((r-1)|G|\) steps at which any coordinate rank decreases.

Use the sorted image \(I_j(z)\) and the map \(K_j(z)\) from an input state to its ordinal in that image. Orderedness ensures that whenever the second factor is injective on the first factor's image, it preserves their increasing ordinals. If the array has no rank drop at step \(j\), then
\[
K_{j+1}(z)=K_j(z),\qquad I_{j+1}(z)=I_j(z+\eta_j).
\]
For the image identity, both old ranks are equal because the new rank of each of the two coordinates \(z,z+\eta_j\) is bounded by both old ranks.

After the last drop anchor \(l\), let \(\xi_j=\sum_{i=l}^{j-1}\eta_i\), as long as all steps in that range are stable. We then have \(K_j(z)=K_l(z)\) and \(I_j(z)=I_l(z+\xi_j)\). Reindexing the injectivity condition for the next step by \(y=z+\eta_j\) shows that it is stable exactly when
\[
\xi_j+\eta_j\in S_l,qquad
S_l=\{v:\text{for every }y,\ K_l(y)\text{ is injective on }I_l(y+v)\}.
\]
Indeed injectivity on all coordinates gives all inequalities \(|I_l(y+v)|\le |I_l(y)|\), and their sums agree, so ranks are preserved. Since all profile bits of \(\xi_j+\eta_j\) are fixed, membership in \(S_l\) imposes either no condition, an affine equality on one scalar bit, or infeasibility.

Enumerate the constantly many drop steps by position. In a stable range enforce the above membership at each step. At each predicted drop guess the two scalar values of \(\xi_j\) and \(\eta_j\), compose the concrete array, and verify that at least one coordinate drops. This builds the next anchor. It gives a disjoint parameter partition by drop history and the guessed data. There is no exponential-size state table: store each \(F_j(z)\) by a table on the initial letter's image, since it always first applies \(F_0(z)\). Rank and composition can be evaluated from its at most \(r\) image points and its factored input map.

## A clipped interval needs only constantly many grouped pieces

A fixed binary interval has a dyadic decomposition with two monotone sides: an aligned suffix of one half of its smallest containing dyadic block, followed by an aligned prefix of the other half. The exponents of its constituent pieces are increasing on the suffix side and decreasing on the prefix side. An interval equal to one dyadic block is direct.

Inside one monotone side, take two adjacent pieces of sizes \(2^j,2^k\). The seam between them is the binary carry at coordinate \(\max(j,k)\). This holds on the suffix side because the later, larger piece starts when its size bit first becomes one; on the prefix side it holds because the earlier, larger piece ends immediately before its size bit becomes one. The last label of the earlier piece and the first label of the later piece differ by the prefix sum of \(\eta_i\) through this carry coordinate.

Fix a drop-history branch. Isolate any piece whose exponent is a drop step. Group each remaining consecutive run of pieces on one monotone side whose exponents lie in one stable epoch. If the epoch starts at \(l\), the earlier piece with start label \(z\) and size exponent \(j\) has image \(I_l(z+\xi_j)\); the next piece with start label \(z'\) has kernel map \(K_l(z')\). Their descriptor indices differ by
\[
(z+\xi_j)+z'=\sum_{i=l}^{\max(j,k)}\eta_i\in S_l.
\]
Here we canceled the \(l\) lowest label-coordinate changes from the earlier piece's final address. Therefore each seam in the group preserves rank and ordinal, and the whole group is determined by the kernel map of its first piece and the image of its last piece. The two monotone sides have only a constant number of such groups and isolated drop pieces.

Enumerate the label values needed for their two endpoint descriptors. All profile constraints are affine. Each required scalar value is \(c(a)\) plus a fixed affine expression in \(a\), so all these equations have one common quadratic part. The group product is fixed on that refined branch. Gaussian elimination and the quadratic character sum give its exact parameter count. The number of branches is polynomial for fixed \(d,r\) and bounded local polar rank.

This controls parameter synthesis, not merely evaluation at a supplied parameter. A hardness construction for fixed profile and fixed rank based on such synthesis must use unbounded pure local polar rank or a different source of dependence.
