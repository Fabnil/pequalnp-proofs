# Witness enumerators for scans of affine observations

A deterministic scan reads \(m\) symbols in order and applies the supplied transition \(\delta_j(a,y_j)\) at step \(j\), with a specified start state and set of accepting states. Let \(w\ge1\) bound the layer widths. The symbols are \(y=Ax+Cz+b\) over a finite field \(\mathbb F_q\). The raw support bits \(x\) and optional auxiliary witness bits \(z\) are binary. The scan may consult dense affine observations. We construct a division-free arithmetic circuit for
\[
    G(X)=\sum_{(x,z):\,\mathrm{accept}(Ax+Cz+b)} \prod_{i:x_i=1} X_i
\]
over any counting field, including when its characteristic differs from that of \(\mathbb F_q\). For an auxiliary witness there is a separate efficient test of uniqueness.

## The certificate and size bound

Use \(L=n+|z|+m+1\) leaves, one for each column in \((A\,|\,C\,|\,-I\,|\,b)\). The last leaf always has symbol 1, the observation leaves use \(\mathbb F_q\), and the other leaves have binary alphabets. A complete assignment is valid when its column-weighted sum is zero and the scan accepts. Its observation word is uniquely determined by the raw and auxiliary bits.

Supply a rooted binary tree partitioning these leaves. For a subtree \(t\), let \(E_t\) be the span of its columns and \(E_{\bar t}\) the span of the columns outside it. Set \(B_t=E_t\cap E_{\bar t}\) and \(\lambda=\max_t\dim B_t\). Also let \(a_t\) be the number of contiguous runs of observation positions whose leaves are in \(t\), in the original scan order, and set \(k=\max_t a_t\). Both certificate quantities can be computed from the input by elimination and a traversal of the tree.

For children \(u,v\) of \(t\) define
\[
D_t=\{(\sigma,\tau)\in B_u\oplus B_v:\ \sigma+\tau\in B_t\},
\qquad
\eta_t=\dim D_t .
\]
There is a circuit of size
\[
O\left(L+w+
  \sum_{\text{internal }t} q^{\eta_t}\,w^{a_u+a_v+a_t}\right)
\ \le\ O\left((L+w)q^{2\lambda}w^{3k}\right).
\]
Construction time is polynomial in the displayed input (including matrices and transition tables) and in the upper bound. The local exponent is precisely the dimension of the space of triples of partial syndromes from the three parts around the node with zero sum. Explicitly,
\[
\eta_t=\dim E_u+\dim E_v+\dim E_{\bar t}-\dim(E_u+E_v+E_{\bar t}).
\]
The correspondence sends \((\sigma,\tau)\) to \((\sigma,\tau,-\sigma-\tau)\). Every triple in the indicated subspaces with zero sum belongs to these boundary spaces. Dropping the automaton recovers the usual tree realization of a linear code. The additional state coordinates here implement the ordered scan on the same certificate tree, including when its order and the matrix decomposition differ. [Kashyap, *On Minimal Tree Realizations of Linear Codes*, Section II.D](https://arxiv.org/pdf/0711.1383#page=6)

## Weighted gluing

Store a table at \(t\) indexed by a partial syndrome in \(B_t\) and the start and end states of every observation run in \(t\). Its entry sums the monomial weights of local symbol assignments with that syndrome whose observation letters carry the specified start state to the specified end state in each run. An \(x_i\) leaf contributes weight \(X_i\) for symbol 1 and weight 1 for symbol 0. Other leaves contribute weight 1. At an observation leaf the entries are constants, obtained from the transition table. A globally valid assignment has each partial sum in its boundary space, since the partial sum is the negative sum of the complementary columns.

At a merge, enumerate the pairs of partial syndromes in \(D_t\). For each pair, enumerate states at the distinct boundary positions of the children's runs, identifying the end of a run with the beginning of an adjacent run. The parent records precisely the surviving boundaries. Indeed a run through observation positions \(j,\ldots,\ell\) has boundary positions \(j-1,\ell\). There are \(a_u+a_v-a_t\) newly merged endpoints and hence \(a_u+a_v+a_t\) distinct state positions. Multiply the two selected child entries and add the term to the parent entry determined by the resulting syndrome and surviving boundaries.

The product accounts for all combined assignments because each raw symbol lies in exactly one child. For any local assignment whose sum belongs to \(B_t\), both child sums already belong to their respective boundary spaces. For instance \(\sigma\in E_u\) and \(\sigma=(\sigma+\tau)-\tau\in E_{\bar t}+E_v=E_{\bar u}\). For given parent start states and observation letters the deterministic scan has unique intermediate states. Consequently the sum over identified boundaries introduces no multiplicity. At the root take syndrome zero, the prescribed starting state and any accepting final state. This closes the induction and proves the bound. The degenerate scan of length zero has no boundary states and the acceptance check reduces to whether its start state is accepting.

The dependence on partial syndrome is intrinsic to a general linear interface. When both leaf alphabets are the whole field and there is no monitoring constraint, the cut matrix for a zero total sum has rank exactly \(q^{\dim B_t}\) over any counting field. Its nonempty row types are the pairwise disjoint indicator rows of the complementary syndromes. Representatives of every shared syndrome occur on both sides and give a permutation submatrix.

## Checking the auxiliary witness hypothesis

Suppose the application requires at most one accepted \(z\) for each \(x\) of Hamming weight at most \(d\). Test this by passing the same \(x\) to two copies of the system, giving independent witnesses \(z,z'\), and checking for a pair of accepted words with \(z\ne z'\). In the certificate tree double the witness and observation leaves, replacing each by a sibling pair, and keep the input and bias leaves single. A single input column is placed diagonally in \(\mathbb F_q^{2m}\), and every duplicated column is placed in its own block. For a copy of an old subtree the new boundary space lies inside \(B_t\oplus B_t\), so the dimension is at most \(2\lambda\). Each additional one-leaf cut has dimension at most one.

Use two scans and two copies of the state coordinates at old tree nodes. Equivalently read observation words consecutively, restart at the intervening boundary if the first word accepts, and fall into an extra dead state otherwise. On every old subtree this gives at most \(2k\) runs and at the new leaves at most one. For a sibling pair of auxiliary bits, set a local Boolean flag indicating their inequality. Carry its OR across the tree. In the existence test use the Boolean semiring and retain a weight counter at each entry for \(0,\ldots,d\). Each input contributes its Hamming weight once, and convolutions at joins discard weights above \(d\). The root asks for both acceptances and flag 1. This computes exactly whether an ambiguity exists in time polynomial in the input and
\[
L(d+1)^2 q^{2\max(2\lambda,1)}(w+1)^{6k},
\]
with \(k\) replaced by \(\max(k,1)\) for the empty scan. In particular this is polynomial in the original parameter regime \(q^\lambda w^k\le \operatorname{poly}(L+\text{input size})\). Computing the witness count in a small characteristic is unsuitable for this test, because nonzero counts can cancel. The Boolean existence computation retains every accepted pair.

If uniqueness holds on the weight-\(d\) slice, the homogeneous component \([G]_d\) counts each accepted support on that slice once. Computation of this component multiplies the circuit bound by \(O((d+1)^2)\), via the degree counter with addition and truncated convolution over the counting field. No assumption about the behavior above that weight enters this extraction. If the supports on the slice are precisely the permutation matrices or directed Hamiltonian cycles, this produces the respective witness polynomial. Thus in characteristic different from two for matching, or every characteristic for Hamiltonian cycle, the arithmetic lower bound forces
\[
\log(L+w+d+2)+O(\lambda\log q+k\log w)\ \ge\ c(\log n_0)^{4/3}
\]
for target order \(n_0\) and sufficiently large \(n_0\), with the appropriate fixed counting characteristic. The selector must be given in the stated form. The field-universal small decision lifts and nonadaptive witness recovery routines supply no certificate of this form or bound on its parameters. [Arithmetic lower bound, Theorem 1.1](https://hexagonmath.org/pdf/2611.00954v1#page=2) · [Universal witness support and square probes](universal-witness-support-and-square-probes.md)

### Bounded ambiguity in every characteristic

The hypothesis can be relaxed to at most \(K\) accepted witnesses per raw support on the weight-\(d\) slice. Write \(M_x\) for that number and \(E_j(X)=\sum_x\binom{M_x}{j}X^x\). For \(j\ge1\), make \(j\) copies of the system with the same input \(x\), using the same leaf replacement as for the pair test. Require the \(j\) witnesses to be lexicographically increasing in the fixed coordinate order of \(z\). For each consecutive pair enumerate its first differing coordinate. At each witness leaf block this gives only local constraints. All coordinates before that first difference must agree and at the difference the preceding witness has bit zero and the following witness bit one. The later bits are unconstrained. Every increasing tuple has a unique sequence of first difference coordinates. Summing over their at most \((|z|+1)^{j-1}\) choices counts each \(j\)-element subset once. All operations are division-free.

The old boundaries have syndrome dimension at most \(j\lambda\), and cuts within the new leaf blocks have dimension at most \(j\). The concatenated scan, with restart gated by acceptance, has width \(w+1\) and at most \(j\max(k,1)\) runs on a subtree. At a witness leaf block enumerate \(2^j\) Boolean tuples, covered by the same exponential bound. Consequently \(E_j\) can be built with
\[
O\!\left(j(L+w)(|z|+1)^{j-1}
 q^{2j\max(\lambda,1)}(w+1)^{3j\max(k,1)}\right)
\]
gates. Truncate at degree \(d\) if desired. The \(K\)-ambiguity promise is independently checkable by a Boolean existence version of \(E_{K+1}\) on the slice. For \(0\le M_x\le K\), the coefficient of \(X^x\) in
\[
\sum_{j=1}^K(-1)^{j+1}E_j(X)
\]
is \(1_{M_x>0}\), by the binomial theorem over the integers and hence in every field. This yields a polynomial overhead for each fixed \(K\) in the same certificate regime. For a fixed number of witnesses, the arithmetic size lower bounds again apply on the slice. The cost grows exponentially with \(K\) in general.

## Dense observations and the need to track scan order

For \(m=n\) with no auxiliary bits and zero bias, group \(x_i,y_i\) together and use an interval tree on those groups. For any paired cut \(S\) the syndrome dimension is exactly
\[
\dim B_S=\operatorname{rank}A_{\bar S,S}+\operatorname{rank}A_{S,\bar S}.
\]
The span on each side contains all coordinate basis columns there. After removing their coordinates, what remains on the opposite side is exactly the corresponding cross-column space of \(A\). The two cross-column spaces then make the two independent coordinate parts of the shared syndrome. Internal paired cuts have \(a_t=1\), and single-leaf cuts inside pairs have syndrome dimension at most one. A dense perturbation \(A=I+P\) with \(\operatorname{rank}P=r\) therefore gives \(\lambda\le\max(2r,1)\). For \(P\) the all-ones matrix every raw observation can read nearly the entire input. The proof also applies when the off-diagonal blocks across the supplied interval cuts have small rank while no global low-rank perturbation is available.

The run condition is essential. For raw edge bits \(x_{ij}\), read every bit once in row-major order and once in column-major order. The observations are literal copies of the inputs. A width-three deterministic scan checks exactly one 1 in each row and column. Two states record zero versus one seen in the current row or column, with a third dead state. At a boundary the transition tests the count including the last bit and resets the count on success. This scan accepts precisely permutation supports, so its full generating polynomial is the permanent. Group each input leaf with its two observation copies. Their three columns form a rank-two circuit, and distinct groups have disjoint two-dimensional spans. This gives a tree with \(\lambda\le1\), irrespective of the number of variables. Thus cut rank alone, even with literal observations and a constant-width scan, cannot bound extraction size polynomially under the arithmetic result.

More strongly, any binary certificate tree for this two-pass presentation has \(4\lambda+2k\ge n_0/3\). Assign unit weight to the raw input leaves only. Some subtree contains between \(n_0^2/3\) and \(2n_0^2/3\) such leaves, by descending to the heavier child while over the upper threshold. At this cut each split three-leaf group contributes exactly one to the syndrome dimension. Let \(S\) be the corresponding subset of square grid positions indexed by \(i,j\). In the ideal observation membership word each occurrence of \(x_{ij}\) has bit \(1_S(i,j)\). The toggles in its two passes include all horizontal and vertical boundary edges of \(S\). If at least \(n_0/3\) rows contain both bits, each gives a horizontal toggle. Otherwise at least one row is wholly in \(S\) and one wholly outside \(S\), by the weight bounds. Every column then gives a vertical toggle. The actual word differs from the ideal word in at most two observation entries per split group, and changing an entry changes the number of toggles by at most two. The actual toggles are at most \(2k\), proving the tradeoff.

The cut certificate and pair check provide a tractable class with arbitrary auxiliary support multiplicities before checking, heterogeneous fields, dense linear observations, and an explicit obstruction to ignoring order. Its comparison with the previous row normalization concerns the given presentations and parameters. The dense affine example does not assert a semantic lower bound against alternative implementations of the same predicate. [Row conditioning](witness-boundary-normalization.md)

## Lean scope

Lean checks the weighted join identity for finite partial syndromes, the restriction to the common boundary space, the unambiguous projection identity and the bounded-ambiguity coefficient transform. The dynamic-programming invariant, complexity analysis, duplicated certificates and grid tradeoff are written proofs. [Lean](AffineScanWitness.lean) · [Audit](affine-scan-witness-audit.log)
