# Quadratic addresses for separated affine unions

Fix \(k\ge2\), let \(h=\lceil\log_2 k\rceil\), and set \(g_*=3h+1\). A public trial \(T=A_1\cup\cdots\cup A_k\subseteq\mathbb F_2^q\) is separated when its nonempty affine components have directions \(U_i\) satisfying

\[
\dim U_i-\dim(U_i\cap U_j)\ge g_*\qquad(i\ne j).
\]

For every such trial there is a uniformly indexed word of unit signed letters and zeros that tests \(S=T\) against an arbitrary hidden union \(S\) of at most \(k\) affine subspaces. Every prefix stays at height zero or one, the terminal height is \([S=T]\), and every letter is zero when \(T\nsubseteq S\). The address width is \(O_k((q+1)^2)\), with \(O_k(q+1)\) raw membership calls per letter and deterministic polynomial work for fixed \(k\). The tested support need not be separated. Serial aggregation then decides whether this arbitrary \(S\) is a separated \(k\)-union and satisfies a public predicate on its explicit description. Under the promise that \(S\) is empty or such a separated union, this gives ordinary prefix existence and parallel canonical-cover readout.

## A gate forces distinct actual components

Fix a public \(\epsilon\)-biased list in every affine coordinate dimension, with \(\epsilon=2^{-(2h+k+1)}\). For fixed \(k\) such a list is deterministically constructible in polynomial time and has size at most \(B_k(d+1)\) in dimension \(d\), for a constant \(B_k\). It hits every nonempty affine subspace of codimension at most \(2h+k\). Indeed, the indicator of the subspace is \(2^{-j}\) times a signed sum of the \(2^j\) characters of its defining row span when its codimension is \(j\). Its average on the list is at least \(2^{-j}(1-(2^j-1)\epsilon)>0\). [Small-bias construction](https://epubs.siam.org/doi/10.1137/0222053) · [Linear dependence on dimension](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.21/LIPIcs.CCC.2026.21.html)

First check \(T\subseteq S\) by testing the list on every \(A_i\). If a point of \(A_i\) lies outside \(S\), choose a violated affine equation from each actual component of \(S\). All points of \(A_i\) satisfying the same violations give a nonempty affine subspace of codimension at most \(k\) still outside \(S\). The test therefore is exact, including when \(S\) is empty.

For each ordered pair \(i\ne j\), form the explicit affine space \(P_{ij}=U_i+A_j\). For every point of its same bias list lying outside the known \(T\), require the raw response to be zero. These are a further \(k(k-1)B_k(q+1)\) possible reads. All these tests pass on equality \(S=T\).

To prove the implication of this second gate, write \(S\) as the union of at most \(k\) actual affine spaces. An actual component is heavy for \(A_i\) if their intersection has size at least \(2^{-h}|A_i|\). Each \(A_i\) has a heavy actual component when \(T\subseteq S\), since fewer than or equal to \(k\) smaller intersections cannot cover it. Suppose one actual component \(C\) is heavy for distinct \(i,j\). Its direction contains \(U_i\cap\operatorname{dir} C\) and \(U_j\cap\operatorname{dir} C\), with codimensions at most \(h\) in \(U_i,U_j\). Their sum has codimension at most \(2h\) in \(U_i+U_j\), since the quotients of the two summands span the quotient of their sum. A point of \(C\cap A_j\) shows that \(C\cap P_{ij}\) is nonempty and its direction contains this sum. Thus \(C\cap P_{ij}\) occupies at least a \(2^{-2h}\) fraction of \(P_{ij}\).

Each trial \(A_t\) intersects \(P_{ij}\) in at most a \(2^{-g_*}\) fraction of it. For \(t\ne i\), the direction of \(P_{ij}\) contains \(U_i\), which has at least \(g_*\) independent directions modulo \(U_t\). For \(t=i\), use \(U_j\) in the same way. Therefore \(T\) occupies at most \(k2^{-g_*}\le 2^{-2h-1}\) of \(P_{ij}\). Some \(y\in C\cap P_{ij}\) lies outside \(T\). Inside \(P_{ij}\), impose membership in \(C\cap P_{ij}\) and one violated defining equation per trial arm, choosing the violations at \(y\). The result is a nonempty affine subspace of codimension at most \(2h+k\), all of whose points lie in \(S\setminus T\). The second gate queries a point in this subspace and rejects. This argument uses the codimension of the unknown actual component's intersection as well as the equations excluding the trial arms.

Consequently no actual component can be heavy for two trial arms on the true-gate branch. There are \(k\) trial arms, each requiring a heavy actual component, and at most \(k\) actual components. They are matched in a bijection, say \(C_i\) to \(A_i\). Every unmatched intersection with \(A_i\) has size at most \(2^{-h-1}|A_i|\) by dyadic cardinality. The \(k-1\) such intersections occupy strictly less than half of \(A_i\). If \(C_i\) did not contain all of \(A_i\), its intersection would occupy at most half. That would contradict \(T\subseteq S\). Thus \(A_i\subseteq C_i\) for all \(i\).

Pairwise separation alone does not give this matching. Take distinct independent coordinate subspaces of dimension \(g_*\) as the trial arms and take the whole ambient cube as \(S\). Its single actual component captures every arm. The mixed-flat tests reject this example because every point of \(P_{ij}\setminus T\) is marked and the queried outsiders include at least one such point. Even when a single actual component captures only proper thick slices, the proof above hits the intersection of that component and the excluded-trial region.

## Full-orbit predicates isolate the matched components

Choose an \(h\)-dimensional subspace \(D_i\le U_i\) satisfying \(D_i\cap U_j=0\) for every \(j\ne i\). This is uniform. Given the current span \(W\) of dimension \(t<h\) with those disjointness properties, avoid the \(k-1\) subspaces

\[
(U_i\cap U_j)+W\subseteq U_i\qquad(j\ne i).
\]

They include \(W\) and each has codimension at least \(g_*-t\). Their total fraction is at most \((k-1)2^{-g_*+t}<1\). Adding a point outside their union increases the dimension and preserves all disjointness constraints. Find the lexicographically least such point by bit-prefix search. The feasibility check at a prefix is inclusion–exclusion over the \(k-1\) known subspaces restricted to the prefix slice, with each intersection cardinality computed by Gaussian elimination. This runs in polynomial time for fixed \(k\).

For every \(j\ne i\) and every nonzero \(s\in D_i\), compute one public \(b_{ijs}\in A_j\) with \(b_{ijs}+s\notin T\). Such a point exists. The affine space \(A_j+s\) is disjoint from \(A_j\), since \(s\notin U_j\), and each other trial arm occupies at most a \(2^{-g_*}\) fraction of it by the separation gap for \(U_j\). Use the same inclusion–exclusion search to find the point. Add the negative gate tests \(S(b_{ijs}+s)=0\), at most \(k(k-1)(2^h-1)\) calls. They pass on equality. Since \(b_{ijs}\) belongs to \(A_j\subseteq C_j\), any forbidden positive shift direction must be absent from \(\operatorname{dir}C_j\). Therefore \(D_i\cap\operatorname{dir} C_j=0\) for all \(j\ne i\). On the other hand, \(A_i\subseteq C_i\) gives \(D_i\le\operatorname{dir}C_i\).

On the true-gate branch, the local predicate

\[
M_i(y)=\bigwedge_{s\in D_i} S(y+s)
\]

is exactly membership in \(C_i\). If \(y\in C_i\), all shifts remain there. Otherwise its whole \(D_i\)-coset avoids \(C_i\). Each other component meets that coset at most once, because the difference of two points of such an intersection would lie in \(D_i\cap\operatorname{dir}C_j\). There are \(k-1\) other components and \(2^h\ge k\) points, so at least one point is unmarked. This proves both directions without knowing the actual components. The pigeonhole step is checked in Lean. [Orbit isolation](FullOrbitIsolation.lean) · [Axiom audit](full-orbit-isolation-audit.log)

The same argument on equality proves that a separated representation of \(T\) is unique up to permutation among all presentations by at most \(k\) affine spaces. The gates pass on equality, and evaluating each full orbit on the trial's own representation gives its own arm. Applied to a second presentation, the same orbit is its matched arm, so the two presentations coincide up to their indices.

## Uniform word and readout

On each addressed letter first compute the complete local gate. If it fails emit zero. Otherwise for each \(i\) use an ordinary affine flag word on \(M_i\), with upward-closed filter that a trial flat is not contained in \(A_i\). This word has total \([C_i\supsetneq A_i]\). To see that this is a genuine expansion, the same full-orbit predicate evaluated on \(T\) equals \(A_i\). If every \(C_i=A_i\), their unions are equal. If any \(C_i\supsetneq A_i\), the two orbit predicates differ and \(S\ne T\). Complement each expansion word by prepending one positive letter followed by its pointwise negative, and take the reverse-negated tiling product of all \(k\) complemented words. It tests equality and has band one, by the unit-band product lemma. [Affine indexed flags](affine-flag-address.md) · [Lean signed tiling](ReversedSignedTile.lean)

The complete-flag count bounds the unpadded affine flag length by \(2^{q+1}2^q\prod_{t=1}^q(2^t-1)\). Its logarithm is at most \(q(q+1)/2+2q+1\le(q+1)^2\) for all integer \(q\ge0\). Pad every affine flag word to \(2^{(q+1)^2}\) letters and each complemented word to \(2^{(q+1)^2+1}\) letters. Then the full equality tile has fixed power-of-two length with \(k((q+1)^2+1)\) address bits, independent of the trial. For every indexed letter at most one letter from each affine expansion word is needed, even when a product reflects the inner index. Each affine flag letter needs at most \(q+1\) calls to \(M_i\), and each call expands to \(2^h\) raw reads of \(S\). Counting the gates, a sufficient read budget is

\[
k^2 B_k(q+1)+k(k-1)(2^h-1)+k2^h(q+1).
\]

All negative gates and incidence tests are driven by the public trial. Their index and arithmetic algorithms have deterministic polynomial running time for fixed \(k\), regardless of the hidden oracle's representation. [Affine flag address bound](affine-flag-address.md)

Encode each affine arm by its padded \(q\)-row RREF direction matrix and canonical \(q\)-bit offset, with zero pivot coordinates in the offset. Sort the \(k\) codes. Prepend the exact union cardinality in \(q+1\) bits, computable by inclusion–exclusion over the explicit arms. Pad the outer space to every bit string of length \(q+1+kq(q+1)\). Reject invalid encodings, repeated codes and failures of the direction gaps. Concatenate all trial tiles in lexicographic order of these codes. Optionally gate each trial by any polynomial-time property of its known explicit cover and the public row address. Uniqueness implies that at most one tile has total one. Before that tile every block boundary is at zero, and subsequent trials cannot be strict subsets of \(S\) due to the cardinality order. These later tiles are identically idle. If there is no match, all block boundaries are zero. Thus the concatenation has global band one even on unseparated supports. Its index width is \(q+1+kq(q+1)+k((q+1)^2+1)\).

For verifier \(V(x,y)\) with \(n\) data bits, row addresses add the \(n\)-bit value of \(x\) and any query parameter. If every nonempty \(S_x\) is separated with \(k\) arms, the property that the trial meets a fixed bit prefix is computed by intersecting the explicit arms with the prefix slice. This is a property of the full trial. It does not require the sliced hidden support to retain \(k\) components or the direction gaps. The ordinary mirrored guard block and final shift give a single four-state rank-three graph forcing each prefix bit, hence the \(qg+2\)-gate witness readout from a \(g\)-gate cut. For cover recovery, use each bit of the sorted trial code as its own public property and reserve zero for the empty-support code, with a separate presence bit. All code probes are then parallel. [Forcing and witness circuit](affine-flag-address.md)

## Varying numbers of separated arms

The same bounds hold when the number of separated arms can vary from zero to \(k\) between data rows. Keep the threshold \(g_*\) fixed for all smaller counts. The exact \(j\)-arm matcher applies against every support of at most \(j\) affine arms because its gap condition only decreases for \(j\le k\). The zero-arm word is idle for existence or code readout. For the one-arm case one can use the affine flag directly for prefix existence. To allow arbitrary filters on the exact cover at that base, enumerate affine trials in increasing cardinality, gate on trial containment by its affine basis, and use the complement of the affine expansion flag. This tests equality with the trial on the affine-or-empty promise and gives the same serial aggregation.

At step \(j\), form the unfiltered exact \(j\)-arm word and its filtered version. Use the complement of the unfiltered word as a tiling guard for the filtered answer recursively built for at most \(j-1\) separated arms. If the guard has total one, the promise implies the hidden support belongs to the smaller class and the recursive word has its controlled band. If the guard has total zero, each tile lies within the unit band independently of the recursive word's heights. The recursive letters are still legal signs on all oracles because their decoder only applies explicit trial checks and finite membership queries. Take band-one OR with the filtered exact \(j\)-arm word. Uniqueness for exact separated covers rules out representing a \(j\)-arm support with fewer arms. There are only \(k\) stages, with the address widths and raw-call bounds adding over a fixed number of products. A count field and idle padding give one canonical code format. [Lean off-promise masking](GuardedSignedWord.lean)

## A matching-order lower bound on an ordinary prefix probe

Even this separated family needs quadratic address width at linear locality in the raw-membership exact-signed-total model. Let \(r\ge1\) and let \(W_1,\ldots,W_k\le\mathbb F_2^r\) be arbitrary independent linear supports, including zero subspaces. Put

\[
S=\bigcup_{i=1}^k \{c_i\}\times W_i\times E_i\subseteq \mathbb F_2^q,
\qquad q=r+k g_*+\lceil\log_2 k\rceil,
\]

where \(c_i\) are distinct public tags and \(E_i\) are the disjoint \(g_*\)-dimensional private coordinate spaces in the final \(kg_*\) coordinates. Any read of \(S\) takes at most one read of a \(W_i\). The private coordinates give the required pairwise gaps even when the \(W_i\) are equal or zero. Order the first coordinate of the middle block first in the public witness encoding. The bit for existence of a witness beginning with one is

\[
1-\prod_{i=1}^k [W_i\subseteq H],\qquad H=\{z\in\mathbb F_2^r:z_1=0\}.
\]

Normalize any raw membership monomial in row \(i\) to the containment indicator of the linear span of its queried points. The resulting tuple containment basis has unique coefficients, by successively evaluating on support tuples in a linear extension of inclusion. Grouping coefficients cannot increase their absolute mass. For \([W\subseteq H]\) the coefficient of the whole space \(F=\mathbb F_2^r\) in this basis is, by linear-subspace Möbius inversion,

\[
\sum_{U\subseteq H}\mu(U,F)
=-\sum_{a=0}^{r-1}{r-1\brack a}_2(-1)^a2^{a(a+1)/2}
=(-1)^r\prod_{j=1}^{r-1}(2^j-1).
\]

The first equality groups by the codimension \(a\) of \(U\) in \(H\), using \(\mu(U,F)=(-1)^{\mathrm{codim}_F U}2^{\binom{\mathrm{codim}_F U}{2}}\). The last equality follows by expanding \(\prod_{j=1}^{r-1}(1-2^j)\) using the binary binomial identity, which follows by induction on \(r-1\) with the Gaussian binomial recurrence. The magnitude is at least \(2^{\binom r2-2}\), since the factors from \(j=2\) onward have product at least \(1-\sum_{j\ge2}2^{-j}=1/2\), and the first factor is \(1/2\). For the displayed existence bit the coefficient on the tuple of full spaces has magnitude at least \(2^{k\binom r2-2k}\).

If every letter reads at most \(d\) raw membership bits adaptively, its integer decision-tree polynomial has total coefficient mass at most \(3^d\), by the recursion \(p=p_0+X(p_1-p_0)\). Its degree is at most \(d\), and any monomial normalizing to the tuple of full spaces uses at least \(r\) reads in each row. Thus any input-independent indexed word of \(L\) such letters with the exact prefix bit as total must satisfy

\[
d\ge kr,\qquad \log_2 L\ge k\binom r2-2k-d\log_2 3.
\]

This lower bound already ignores the band's prefix restrictions. It is a bound on the raw-oracle signed-total compiler for the bit, while the forced-cut consequence above concerns the full circuit model. [Coefficient mass argument](affine-union-mass-obstruction.md)
