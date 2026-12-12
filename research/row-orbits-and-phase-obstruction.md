# Parity obstructions for symmetric cross-row scores

Let \(X\) be an \(m\times B\) Boolean table, put \(Q=2^{B-1}\), and write \(U\) for the event that all rows are nonzero. Let \(d<B\). A certificate in this note is any function of one or more real degree-at-most-\(d\) scores whose accepted inputs belong to \(U\). The number of tests and the coefficient magnitudes need no bound in the exact symmetry statement.

## Which symmetric scores a histogram determines

For a column set \(S\subseteq[B]\), define the row moment sum \(M_S(X)=\sum_i\prod_{j\in S}X_{ij}\). Every real degree-at-most-\(d\) polynomial invariant under all row permutations depends only on \((M_S)_{|S|\le d}\). This includes polynomials with monomials using several rows.

To prove it, average each monomial over the row permutations. If its distinct row requirements are \(S_1,\ldots,S_h\), the numerator of the average is proportional to
\[
 F_X(S_1,\ldots,S_h)=
 \sum_{i_1,\ldots,i_h\ \mathrm{distinct}}
 \prod_{a=1}^h\prod_{j\in S_a}X_{i_a,j} .
\]
The proportionality factor is \((m-h)!\) for the unnormalized average. It counts permutations realizing each tuple of distinct images of the original rows. Take \(F_X(\varnothing)=1\) for the empty list. After multiplying \(F_X(S_1,\ldots,S_{h-1})\) by \(M_{S_h}(X)\), subtract the cases where the last image equals one of the earlier images. The earlier images are distinct, so these cases are disjoint. A collision with image \(a\) gives \(F_X\) for the shorter list with requirement \(S_a\) replaced by \(S_a\cup S_h\). The union is valid because the entries are Boolean. This recurrence proves the claim by induction, since every requirement encountered has size at most the original total degree \(\sum_a|S_a|\le d\). The same argument holds for scores invariant under row permutations within each block of a public partition, using one list of moments per block. For a subgroup, it suffices that its action is transitive on ordered tuples of up to \(d\) distinct rows of each block; for several blocks the conclusion uses independent such actions on the blocks.

## A balanced profile swap

Suppose a table in \(U\) contains every odd row pattern. Remove one copy of each of those \(Q\) odd patterns and insert one copy of each of the \(Q\) even patterns. The resulting histogram contains a zero. For any \(S\) of size less than \(B\) choose an unqueried coordinate. Flipping it pairs the odd and even patterns while preserving \(\prod_{j\in S}x_j\). Therefore every low moment \(M_S\) stays unchanged. All symmetric scores are identical on a negative table with the swapped histogram, so a sound certificate must reject the original table.

On independent rows uniform over the \(2Q-1\) nonzero patterns, the density of any such certificate is at most
\[
 \min\{1,\ Q(1-(2Q-1)^{-1})^m\}.
\]
For a partition into symmetry blocks \(I_1,\ldots,I_a\), containing all odd patterns in even one block suffices for the swap. Missing-pattern events are independent across the blocks under this product law, so the upper bound becomes
\[
 \prod_{b=1}^a\min\{1,\ Q(1-(2Q-1)^{-1})^{|I_b|}\}.
\]
In particular the symmetric model has an exponential density bound on the scale \(m/2^B\), once \(m/2^B\) is larger than \(B\). All claims hold on any one permitted block even if the outside rows have arbitrary values and arbitrary interactions with it. One fixes those outside rows before applying the moment calculation to the symmetric block.

The set of rows on which a score is symmetric may be different for each score and each certificate. If each of \(J\) scores is invariant under permutations of some set of size at least \(m-r\), their common symmetric subset has size at least \(m-Jr\). Use the one-block bound on that subset when it is nonempty. Thus a small exceptional row set per score costs its cardinality in the exponent. Invariance under swaps along the edges of a graph gives full symmetry within each connected component, since the edge transpositions generate those component permutation groups.

## A margin version under approximate symmetry

Suppose every test in a sound conjunction compares a score \(p_j\) to zero with the positive label on the positive side. A constant shift makes this convention cover fixed nonstrict comparisons as well. Assume that exchanging any two rows in a set \(I\) changes score \(p_j\) by at most \(\varepsilon_j\) on every table. If a positive table contains every odd pattern in \(I\), select exactly one row of each such pattern, forming a size-\(Q\) subset \(R\). Fix the rows outside \(R\). Compare all permutations of the odd histogram in \(R\) to all permutations of the even histogram in \(R\). Their average scores are equal by the exact moment argument applied to the symmetrized restricted polynomial. Every permutation of \(R\) costs at most \(Q-1\) transpositions. Thus, for every replacement table \(Y\) with the even histogram in \(R\),
\[
 p_j(Y)\ge p_j(X)-2(Q-1)\varepsilon_j.
\]
If the input has strict margin larger than \(2(Q-1)\varepsilon_j\) simultaneously for each comparison, then so does the negative replacement, contradicting soundness. For a single comparison one can choose an even replacement attaining at least its average, cutting the loss in half. Hence the missing-pattern bound holds for the accepted tables above the stated margins. If the swap bound holds on graph edges only, within a connected component at distance at most \(D\) a transposition is a product of at most \(2D-1\) edge transpositions. Multiply the margin losses by that factor.

## A limit of independent-row phase tests

Write \(\chi(x)=(-1)^{\sum_j x_j}\), \(Z(X)=\sum_i[ x_i=0 ]\), and \(H(X)=(-1)^{Z(X)}\). On the row cube \([x=0]=2^{-B}\sum_{S\subseteq[B]}(-1)^{\sum_{j\in S}x_j}\). In particular
\[
 P(X)=\pi\sum_i\bigl([x_i=0]-2^{-B}\chi(x_i)\bigr)
\]
is a real polynomial of degree \(B-1\). For any law under which the rows are independently sampled, with arbitrary and possibly distinct individual laws, put \(\theta=\pi/2^B\). Then
\[
 \left|\mathbb E[H(X)e^{-\mathrm i P(X)}]\right|
 =\prod_i\bigl|\cos\theta+\mathrm i\sin\theta\,\mathbb E\chi(x_i)\bigr|
 \ge(\cos\theta)^m
 =\exp(-O(m/4^B)).
\]
The last estimate follows from \(1-\cos\theta\le\theta^2/2\) and \(\theta\le\pi/4\) for \(B\ge2\). Consequently the signed XOR of row emptiness under independent row sampling cannot have correlations bounded by \(e^{-\Omega(m/2^B)}\) against all global degree-\((B-1)\) phases. This statement bounds the method of taking correlations against phases regardless of the equality or sign event eventually represented. It supplies no example of a sound certificate with that density.

## A limit of diagonal parity perturbations

Another degree-preserving change on a block of \(Q\) rows uses each odd row pattern exactly once and adds the same Boolean vector \(v\) to all those rows. If \(v\) is even the block is nonempty, and if \(v\) is odd the block contains a zero. Every original bit is a literal in the coordinates of \(v\), so degree stays the same. Across \(g\) such blocks this reduces soundness to an AND of \(g\) even-parity conditions.

This reduced problem admits a relatively dense sound degree-\((B-1)\) threshold under independent uniform even \(v\)'s. Fix one even pattern \(w\). The row penalty
\[
 h(v)=[v\text{ is odd}]+Q[v=w]
\]
has equal total on even and odd inputs, so its top monomial vanishes. It is positive on all odd \(v\) and on the single even \(w\). The strict threshold \(1/2-\sum_{a=1}^g h(v_a)>0\) accepts precisely when all shifts are even and distinct from \(w\). Its density is \((1-1/Q)^g\). Thus a density bound which uses only this parity reduction and degree cannot exceed \(\Theta(m/4^B)\) in the exponent, since each block costs \(Q\) rows. The construction is a threshold on the shift variables. It need not arise as the restriction of a score sound on the full raw-table cube.

More generally, suppose one block has distinct base rows \(W\subseteq\{0,1\}^B\) and common shift \(v\). If \(W\) includes both parity types, the empty shifts \(v\in W\) have an exact nonnegative degree-\((B-1)\) zero-test. Put a positive weight \(1/|W_{\rm even}|\) on each even pattern in \(W\), weight \(1/|W_{\rm odd}|\) on each odd pattern in \(W\), and zero elsewhere. Again equal parity totals remove the top term. A sum of these block penalties certifies exactly when every block stays nonempty.

## Finite result suitable for checking in Lean

Take finite row and column types \(I,J\) with decidable equality. For a table \(X:I\to J\to\mathrm{Bool}\) and a finite column set \(A\), define \(M_A(X)\) as the sum over \(i\in I\) of the zero/one products of the cells in \(A\). For a finite cell set \(S\subseteq I\times J\) with \(|S|\le d\), the precise central statement is
\[
 \bigl(\forall A\subseteq J,\ |A|\le d\Rightarrow M_A(X)=M_A(Y)\bigr)
 \quad\Longrightarrow\quad
 \sum_{\pi\in\operatorname{Equiv.Perm}(I)}\prod_{(i,j)\in S}[X_{\pi(i),j}=1]
 =\sum_{\pi\in\operatorname{Equiv.Perm}(I)}\prod_{(i,j)\in S}[Y_{\pi(i),j}=1].
\]
All sums can be natural numbers. The collision recurrence for distinct row indices and the factorial multiplicity of extending an injection to a permutation suffice. Separately, parity flips on unqueried coordinates give the matching moments for the two complete row histograms. The statements in this note use written proofs.
