# Exact pruning by independent row masks

Let a deterministic tree query cells of an \(m\times B\) Boolean table, with at most \(d\) queries per path. Independently for each row, choose a uniform \(k\)-subset of its cells to leave live, and fix all other cells to zero. A tree is bad for the mask if some consistent path sees at least \(k\) distinct live cells.

**Tree bound.** For \(1\le k\le B\), the probability that a fixed tree is bad is at most
\[
2^{k-1}\binom{d}{k}\left(\frac{k}{B}\right)^k.
\tag{1}
\]
This bounds the existence of a bad path, before choosing the values in the live cells. A union bound multiplies (1) by \(T\) for a fixed catalog of \(T\) trees.

Remove repeated queries first, by replacing a node that repeats an ancestor query by the child corresponding to the earlier answer. This preserves the function and cannot increase depth. If a masked input follows a bad path, record the query positions of its first \(k\) live cells and the answers at the first \(k-1\) such positions. These records have at most \(\binom{d}{k}2^{k-1}\) possibilities. For a fixed record, simulate the original tree by using the recorded bits and filling every unrecorded answer with zero until the last recorded query position is reached. If the simulation halts early this record contributes nothing. Otherwise the \(k\) recorded cells are now a fixed set of distinct cells, independent of the mask. On a bad path with this record the simulation visits the same cells: every earlier query that is not live has answer zero, and every earlier live answer was recorded. The last live cell is reached without consulting its answer.

If \(r_i\) of those fixed cells lie in row \(i\), they are all live with probability
\[
\prod_i\frac{\binom{B-r_i}{k-r_i}}{\binom Bk}
\ \le\ \prod_i(k/B)^{r_i}
\ =\ (k/B)^k .
\]
A row with \(r_i>k\) makes the probability zero. For the other rows, the ratio is \((k)_{r_i}/(B)_{r_i}\), and each factor \((k-j)/(B-j)\) is at most \(k/B\). Summing over the records proves (1). The causal replay identity, finite counting and falling-factorial inequality are checked in [Lean](FixedCellContainment.lean). [Axiom audit](fixed-cell-containment-audit.log)

## Consequence for fixed-probe two-shift clocks

Consider the safe rank-at-least-two fixed-probe clock model of [the clock tradeoff](clock-monomial-support-tradeoff.md), with horizon \(T\) and at most \(d\) adaptive raw cell reads per address. Set
\[
\ell_k=16(2^{k-1}-1)^2,\qquad w_k=\left\lfloor m/\ell_k\right\rfloor,\qquad
H_j=\sum_{a=1}^{j}1/a.
\]
For every \(2\le k\le B\), at least one of the following inequalities holds:
\[
\begin{split}
 T2^{k-1}\binom dk(k/B)^k &\ge 1,\\
 (T+1)4^k(1+H_{2T+1})^2 &\ge 2^{w_k}.
\end{split}
\tag{2}
\]
If the first fails, choose one mask good for every letter tree. In each row order its \(k\) live cells as logical columns \(1,\ldots,k\). A row is zero exactly when its logical row is zero, and the restricted subcube contains every logical table. Every restricted letter has a decision tree of depth at most \(k-1\) after removing its fixed queries, so its multilinear expansion contains no monomial using all \(k\) logical columns. The clock clipping cover remains sound and complete on this subcube, uses at most \(T+1\) certificates with at most two comparisons per certificate, and comparison values bounded by \(2T+1\) after clipping offsets. Every nonconstant term in the tests is now visible to at least one of the \(k\) logical number-on-the-forehead players.

Use the \(w_k\) independent balanced Rao–Yehudayoff blocks on the logical table. The signed law has total mass \(2^{-w_k}\) on the no-empty tables, all with positive sign, and cylinder discrepancy at most \(4^{-w_k}\). Apply the phase Fourier expansion for bounded integer thresholds without any hidden terms. This bounds each certificate's signed correlation by \(4^k(1+H_{2T+1})^2 4^{-w_k}\). Since the certificates are sound and cover, their correlations sum to at least \(2^{-w_k}\). This proves the second alternative. In the suffix-only polarity both bounds use only the suffix length. [Sound clipping cover](ordered-rank-two-nof-clock.md#from-the-cover-to-the-two-clock-bounds) · [Threshold phase bound](mixed-threshold-support.md#correlation-with-a-fixed-hidden-support)

For example let \(B=m^\alpha\) for a fixed \(\alpha>0\), and suppose \(T\le(mB)^C\) for a fixed \(C>0\). Take \(k=\lfloor(\log_2m)/2-2\log_2\log_2 m\rfloor\). The second alternative fails for large \(m\), since \(w_k=\Omega((\log m)^4)\), while the logarithm of its left side is \(O_{\alpha,C}(\log m)\). Using \(\binom dk\le(\mathrm e d/k)^k\), the first alternative now implies
\[
 d\ \ge\ \frac{B}{2\mathrm e}\left(\frac{2}{T}\right)^{1/k}
\ \ge\ \left(\frac{2^{-2C(1+\alpha)}}{2\mathrm e}-o(1)\right)B.
\]
Thus some address needs a constant fraction of one full row's worth of reads, with the constant depending on the polynomial horizon exponent. The old counting argument gave only order \((\log m)^2\) here. Formula (2) uses a deterministic restriction on which every full tree prunes; it does not need a correlation estimate for approximated certificates.

## A threshold-gate consequence without clock geometry

Let a fixed bank consist of \(R\) decision trees with at most \(d\) raw reads per path, each leaf carrying a fixed real output. Consider a cover of the no-empty tables by \(s\) sound certificates, each a conjunction of at most \(J\) strict affine thresholds in the bank's outputs. If the scores are integer-valued and have absolute value at most \(W\), the same proof gives
\[
 R2^{k-1}\binom dk(k/B)^k\ge1
 \quad\text{or}\quad
 s4^k(1+H_W)^J\ge2^{w_k}.
\]
The exact restriction does not change the range bound \(W\). Without any magnitude or bit-length bound on the original coefficients or the leaf outputs, the second alternative can be replaced with
\[
 w_k\ \le\ \log_2 s+2k+O\!\left(J\bigl(k+\log(R+2)\bigr)\right).
\tag{3}
\]
On the selected good mask each gate has at most \(2^{k-1}\) reachable leaves, since every remaining path reads at most \(k-1\) live cells. Represent that gate as a linear combination of its Boolean leaf indicators; all of those indicators are visible to some player. The union has at most \(R2^{k-1}\) indicators. Integerize the sign with a unit-margin linear program on these features and the constant. Shift the score's offset down by less than the smallest strictly positive margin and scale. Retain a linearly independent basis of the constant and the features; this preserves the real score. The unit-margin constraints span the coefficient space, so the nonempty polyhedron has no lines and has a vertex. Cramer's rule on a full-rank set of tight constraints clears denominators, with integer weight magnitudes bounded by the Hadamard determinant estimate in dimension at most \(R2^{k-1}+1\). Equivalently one may minimize a bound on all weight magnitudes in the linear program and take a vertex on the bounded optimum face. Thus \(\log(1+H_W)=O(k+\log(R+2))\) for the new integer score range \(W\), proving (3). If the original bank is already binary-valued, one can integerize on the original \(R\) Boolean features even before choosing the mask. [The sign-preserving linear program](mixed-threshold-support.md#from-block-discrepancy-to-support-on-all-column-sets)

For \(B=m^\alpha\), polynomial \(R,s\), and \(J\le m^\gamma\) with a fixed \(0\le\gamma<1\), this implies \(d=\Omega(B)\). Take \(k=\lfloor(1-\gamma)(\log_2 m)/4\rfloor\), giving \(w_k=\Omega(m^{(1+\gamma)/2})\) while the right side of (3) is \(O(m^\gamma\log m)\). Then the first alternative forces \(d/B\ge (2/R)^{1/k}/(2\mathrm e)=\Omega(1)\). In particular it gives a width requirement for an OR of conjunctions of threshold gates on the outputs of a common bank of AND gates with literals, since a width-\(d\) AND is a \(d\)-read tree. Gate weights are arbitrary reals, and literal signs are unrestricted. A bank with width \(B\) suffices by taking one indicator for each empty row and comparing their sum to one. At \(J=m\) a different construction uses a conjunction of \(m\) individual row thresholds and needs only raw literal gates.

The same lower bound holds if a deterministic algorithm is allowed at most \(J\le m^\gamma\) adaptive affine threshold queries on the same polynomial-size bank. Each accepting transcript defines a sound certificate with at most \(J\) strict comparisons, after changing a negative reply to the complementary strict threshold on the finite raw cube. There are at most \(2^J\) accepting transcripts. Substitute \(\log_2 s\le J\) in (3). Arbitrary Boolean postprocessing of \(J\) fixed threshold gates is a special case.

It also suffices for the top computation to be an arbitrary Boolean function of polynomially many fixed threshold gates such that each accepted output has a positive certificate of length at most \(J\) on the reachable threshold-output vectors. Each such partial assignment again gives a sound conjunction on raw inputs. Over \(p\) threshold outputs there are at most \((2p+1)^J\) possible certificates, which gives \(\log_2 s=O(J\log m)\) when \(p\) is polynomial and leaves the argument unchanged.

Beame and Huynh use restrictions to make bottom terms visible to some number-on-the-forehead player in their lower bound for simulating a different explicit function by MAJ–SYM–AND circuits. Here the row-wise restriction preserves an exact smaller copy of the no-empty predicate and prunes arbitrary adaptive query trees on all inputs, yielding the stated width lower bound even with unrestricted threshold weights. [Beame and Huynh, §6](https://homes.cs.washington.edu/~beame/papers/multiac0j.pdf#page=23)

## A limitation of the original global column-support count

For any depth-\(d\) decision tree, the number of distinct column sets of size \(k\) used by its canonical monomials is at most \(2^d\binom dk\): each monomial belongs to a leaf expansion and can use only columns queried on that path. The exponential base of this count cannot be improved in the range relevant to square tables by counting column sets alone. Let one control column have \(a\) address cells in distinct rows. For each of the \(2^a\) addresses choose a different \((k-1)\)-set of other columns. After reading the address cells, output the AND of one payload cell in each chosen column. This uses depth \(a+k-1\). In the multilinear expansion the nonzero terms containing precisely those payload cells come from the indicator of their particular control address multiplied by the payload conjunction. At least one nonzero term of the indicator uses a control cell whenever \(a\ge1\). Thus the tree realizes \(2^a\) distinct column sets of size \(k\). Choose \(a=\lfloor\log_2\binom{B-1}{k-1}\rfloor\) and rotate the control column. At most \(2B\) such trees cover every \(k\)-set, assigning distinct addresses in at most two trees per control column. Consequently even the requirement that all \(k\)-sets have a hidden term can be met with depth \(O(k\log B)\) and polynomially many trees. This construction concerns monomial support only, not sound certificates. The independent-row mask breaks the address buffer used in the example.
