# A partition theorem for one quadratic channel

Let \(X\in\mathbb F_2^n\) be a parameter, and give the clock \(k\) low address bits \(u_0,\ldots,u_{k-1}\), in increasing bit weight. The clock traverses all \(2^k\) values in numerical order. Let \(G=\mathbb F_2^b\times\mathbb F_2\). On a single finite chain, for each \(g\in G\) fix a total nondecreasing map \(F_g\), independent of \(X\) and \(u\). Assume the maps and their ordered image lists are given or can be computed in time polynomial in the explicit description length. The chain may have exponentially many points if its numerical addresses have polynomial length and binary search on it is efficient.

The letter address is
\[
  s(X)+\sum_{j=0}^{k-1}u_j\delta_j(X),\qquad
  s(X)=(L(X),q(X)),\qquad \delta_j(X)=(\lambda_j,a_j(X)).
\]
Here \(L\) and the \(a_j\) are affine functions of \(X\), \(q\) is one quadratic function of \(X\), and the \(\lambda_j\) are fixed vectors. Thus the first \(b\) channels are jointly affine, and the last channel is jointly quadratic with no pure quadratic term in the low clock bits. Mixed rank is unrestricted. Put
\[
  B=\sum_{g\in G}(\operatorname{rank}(F_g)-1).
\]
There is a disjoint partition of parameter space into at most
\[
  2|G|\sum_{d=0}^{\min(k,B)}\binom{k}{d}4^d
\]
nonempty cells, each an affine space intersected with one level set of the same \(q\). The exact block product is constant as a function on the chain on each cell. The partition and the products can be listed by a deterministic algorithm with running time this bound times a polynomial in the explicit description length, including \(|G|\) and the image data. In particular, for constant \(B\) the existence or exact count of parameters realizing a given final-state test is computable in polynomial time. The test may depend on the whole block product, or on a fixed starting state and the resulting endpoint.

## Fold from the least significant bit

For a fixed \(X\), let \(P_i(g)\) be the low \(i\)-bit product with arbitrary base label \(g\). Then \(P_0(g)=F_g\), and processing low addresses in order gives
\[
 P_{i+1}(g)=P_i(g+\delta_i)\circ P_i(g).
\]
Each rank is nonincreasing in \(i\). Call a step a drop if at least one rank decreases. There are at most \(B\) drops.

At a step with no drop, the kernel of each \(P_i(g)\) is unchanged, and its image changes to the image of \(P_i(g+\delta_i)\). Equality of ranks makes the second map injective on the first image. The two ranks before the step coincide because the opposite index \(g+\delta_i\) obeys the same inequality in reverse. Hence the new image exhausts the old second image. [Lean](RankStableFold.lean) checks both identities for a family indexed by any involution.

At the beginning of a consecutive non-drop segment, store the kernels \(K_g\) and images \(I_g\). After steps with cumulative label shift \(\gamma\), the kernel at \(g\) is \(K_g\) and the image there is \(I_{g+\gamma}\). The next step \(\delta\) preserves all ranks precisely when every \(K_{g+\delta}\) separates all points of \(I_{g+\gamma}\). Changing variable to \(h=g+\delta\) gives
\[
  \forall h\in G,\quad K_h\text{ separates }I_{h+\gamma+\delta}.
\]
The condition depends only on the new shift. At each step its first \(b\) coordinates are known. The remaining coordinate is an affine form in \(X\). Its allowed values are empty, a singleton, or both values, so the survival test is infeasibility, a single affine equation, or no constraint. Two undetermined coordinates can instead have a three-element allowed set.

The image and kernel determine a nondecreasing finite-chain map uniquely. Match the convex kernel classes and the image points in increasing order. Store classes by their interval boundaries, found by binary search for each listed image point. At a drop, compose the resulting representations by applying the outer map to each output of the inner map, merging adjacent classes if their outputs coincide. This takes polynomial time even on an exponentially long chain.

## List the cells

Guess the set of drop indices. At each of its \(d\) indices guess the scalar part of the shift immediately before it and the scalar part of \(\delta_i\) at the drop. Check survival on the preceding segment, constrain the guesses by their affine formulas, reconstruct the maps immediately before the drop, and carry out that step. Reject if there is no drop. Restart the next segment with shift zero. Check all survival tests of the final segment and fix its final scalar shift with one more guess. This determines the final product family. Choose \(s(X)\in G\), imposing affine equations for \(L(X)\) and the equation for \(q(X)\); the desired product is \(P_k(s(X))\). The guesses are unique for each parameter, so the nonempty cells are disjoint. Eliminate the affine equations and use one quadratic character sum to count each cell.

The theorem also covers a pure low quadratic of bounded polar rank. A rank-\(r\) polynomial of this kind is a function of at most \(r+1\) fixed linear forms. Choose a complement to the radical of the polar form. On the radical, the zero-normalized restriction is linear, and cross polar terms with the complement vanish. Adjoin the complement coordinate forms and this residual linear form to the fixed affine profile. The bound uses the ranks of the augmented letter table.

## A width, profile, and clock tradeoff

Set \(n=3p\) and let \(C(X)\) be the parity of the products of \(p\) disjoint input triples. If a fixed starting state and fixed set of endpoints compute \(C\) on every parameter, the cell bound implies
\[
  b+2+(B+1)\log_2(4k+4) \ge \tfrac p8\log_2(32/11).
\]
In particular, a constant number of affine channels and a polynomial number of clock bits require \(\Omega(p/\log(p+2))\) physical states. This applies to the canonical suffix-safe label at a fixed probe when its suffix is such a block and the forbidden endpoint set is fixed.

For any binary degree-at-most-two polynomial \(R\), taking three Cauchy–Schwarz differences bounds the absolute correlation of \((-1)^C\) with \((-1)^R\) by \((11/32)^{p/8}\). In the third difference the quadratic disappears. The third difference of one triple monomial is the determinant of the three shift vectors on that triple. It equals one with probability \((7\cdot6\cdot4)/8^3=21/64\). Thus its sign average is \(11/32\), and the \(p\) disjoint triples multiply.

For a cell \(A\cap\{q=\epsilon\}\) expand the indicator of \(A\) as an average of signed linear characters of its annihilator. Multiply by \((1+(-1)^{q+\epsilon})/2\). The correlation bound applies to each summand since their phases have degree at most two. On a cell where \(C\) is constant, absolute correlation with the indicator equals the cell's density, so a monochromatic partition has at least \((32/11)^{p/8}\) cells. Insert the upper bound on the number of cells and \(\sum_{d\le\min(k,B)}\binom{k}{d}4^d\le(4k+4)^{B+1}\). On a chain of width \(m\), use \(B\le 2^{b+1}(m-1)\).

The correlation estimate uses the standard Gowers third-difference bound. The application to the partition induced by the clock fold gives the bound on this model. [Bogdanov and Viola, *Pseudorandom bits for polynomials*](https://eccc.weizmann.ac.il/report/2007/081/)

Lean checks the image and kernel identities and uniqueness of a nondecreasing finite-chain map from its image and kernel. The enumeration, running time, and width bound are proved in text. [Axiom audit](rank-stable-fold-audit.log)

A separate [hierarchy argument](quadratic-forced-rank-hierarchy.md) covers the full clock with a forced bounded-rank alternative, including arbitrary pure clock quadratics.
