# Width versus locality for compiling sparse sets into affine dimension

Let \(X\subseteq [N]\), with \(|X|\le s\le N\), be available only through point queries. An indexed compiler gives a predicate on \(r\) output bits. Each indexed output-membership computation is a fixed adaptive decision tree of depth at most \(d\) in the raw membership bits. Suppose the output is always a nonempty affine subspace of dimension exactly \(|X|\). Then

\[
d\ge s,\qquad r\ge s,\qquad 2^r\,2^s\binom ds\ge \binom Ns.
\]

For \(s\le d\le N\), this implies \(r\ge s(\log_2(N/d)-1)\). This bound applies to arbitrary local compilers. There need be no injective subset encoding or feature map in their implementation.

## Proof by coefficients on the sparse cube

Let \(g_z(x)\) be the multilinear polynomial for output membership at address \(z\), where \(x_i=[i\in X]\). On the inputs of weight at most \(s\), the sum satisfies

\[
\sum_z g_z(x)=2^{|X|}=\prod_{i=1}^N(1+x_i).
\]

For any monomial support \(I\) with \(|I|\le s\), its multilinear coefficient in a polynomial is determined by the evaluations on inputs with supports contained in \(I\). This follows by subtracting the coefficients for the proper subsets from the value at \(I\), starting at the empty set. Consequently the coefficient of every degree-\(s\) monomial in \(\sum_z g_z\) is one. In particular some membership polynomial has degree at least \(s\), which gives \(d\ge s\). The output for any \(s\)-element input gives \(r\ge s\).

In a depth-\(d\) decision tree, eliminate repeated reads on a path. Its accepting leaves give disjoint query transcripts, and one leaf contributes the product of the corresponding Boolean literals. An accepting leaf with \(p\) positive answers has at most \(d-p\) negative answers. Its product contributes at most \(\binom{d-p}{s-p}\) degree-\(s\) monomials, each of magnitude one. For \(p>s\) it contributes none. There are at most \(\binom dp\) leaves with \(p\) positive answers, because padding their answer strings to length \(d\) with zeros preserves distinctness of the prefix-free leaf codes. Thus the absolute coefficient mass at degree \(s\) in one membership polynomial is at most

\[
\sum_{p=0}^s\binom dp\binom{d-p}{s-p}
=\binom ds\sum_{p=0}^s\binom sp
=2^s\binom ds.
\]

Summing the mass bound over the \(2^r\) output addresses gives the claim. The ratio \(\binom Ns/\binom ds\) is at least \((N/d)^s\) for \(s\le d\le N\), by comparing each factor \((N-j)/(d-j)\). The proof uses only the exact cardinality law \(|A_X|=2^{|X|}\), so the same obstruction applies if one drops the affine condition but keeps that law.

## An upper bound by bucket counts

Write \(N=2^q\). The sparse syndrome construction uses width \(sq+1\) and depth \(s\). For a larger budget \(d\), let \(b\) be the largest power of two at most \(\min(N,d/s)\) and partition the input cube into buckets of size \(b\) by a coordinate prefix. Replace the marked points in bucket \(u\), whose count is \(c_u\), by virtual witnesses \((u,j)\) with \(0\le j<c_u\). The virtual universe uses \(q-\log_2 b+\lceil\log_2 s\rceil\) bits and contains exactly \(|X|\) marked points. Compile it by the sparse syndrome construction. To test one syndrome, recover its at most \(s\) proposed virtual witnesses and read each distinct proposed bucket only once. All decisions about the queried addresses precede the raw answers. The total depth is at most \(sb\le d\). The resulting affine output has dimension \(|X|\) and width at most

\[
s\bigl(q-\log_2 b+\lceil\log_2 s\rceil\bigr)+1.
\]

Using the better of this width and \(sq+1\), the leading threshold at fixed \(s\) is \(s(q-\log_2 d)\) up to an additive constant depending on \(s\). Reading all \(N\) bits also permits a width-\(s\) coordinate subspace, which is exactly optimal for that read budget. When \(\log s,\log d=o(q)\), the leading width is \((1+o(1))sq\). Running time for the bucket computation is polynomial in the displayed query budget and the encoding sizes. [Sparse syndrome decoder](sparse-witness-affine-span.md)

## Odd-slice version

For an affine output required to be empty when \(X\) is empty and otherwise have dimension \(|X|-1\), its cardinality on the sparse inputs is the restriction of

\[
\frac{\prod_i(1+x_i)-\prod_i(1-x_i)}{2}.
\]

Every odd-degree multilinear coefficient through degree \(s\) is one. Let \(t\) be the largest odd integer at most \(s\). The same proof gives \(d\ge t\) and \(2^r2^t\binom dt\ge\binom Nt\). The syndrome upper bound uses exactly \(tq\) bits and depth \(t\). Fix the parity moment to one in the decoder and omit it from the submitted syndrome. Every odd subset of at most \(s\) points has size at most \(t\); the moments through \(2t-1\) suffice to decode. On any hidden set of size at most \(s\), independence of the augmented features still holds since \(s\le2t\). Projection from the parity-one affine slice preserves its dimension. For even \(s\), both the upper and the leading lower bound now use \(s-1\) rather than \(s\).

The coefficient estimates and the bucket tradeoff are text proofs. The sparse decoder's Vandermonde and binary moment argument have a separate Lean check. [Lean source](SparsePowerMoments.lean) · [Axiom audit](sparse-power-moments-audit.log)

## Worst-case affine dimension without the count law

Even if the compiler is only required to preserve nonemptiness, a local compiler cannot force all outputs to have low affine dimension. Suppose for every \(|X|\le s\) its output \(A_X\) is affine or empty, and is empty exactly when \(X\) is empty. Suppose each output membership makes at most \(d\) raw point queries. There is a raw set \(I\) of size \(M\ge N/(4d+1)\) and distinct output points \(y_i\), \(i\in I\), for which every \(X\subseteq I\) of size at most \(s\) satisfies

\[
y_i\in A_X\quad\Longleftrightarrow\quad i\in X.
\]

In particular some output has affine dimension at least \(\min(s,M)-1\), while the ambient width obeys

\[
2^{r+1}\ge \sum_{j=0}^{\lfloor(s+1)/2\rfloor}\binom Mj.
\]

For the proof, for each \(i\in[N]\) choose \(y_i\in A_{\{i\}}\). Consider its rejecting transcript on the empty input and its accepting transcript on the singleton. Both must query \(i\), since otherwise that transcript would survive changing the input by \(i\). Put a directed conflict from \(i\) to every other query occurring in either transcript. The outdegree is at most \(2d\), so each induced undirected conflict graph has average degree at most \(4d\). Repeatedly pick a vertex of degree at most \(4d\) and remove it and its neighbors. The selected independent set has the claimed size. For every selected \(i\), changing other selected bits leaves the relevant empty or singleton transcript unchanged. This proves the equivalence and also distinctness of the selected output points.

Every subset of at most \(s+1\) selected output points is affinely independent. Otherwise one of its points is in the affine span of the others. Use just those others as the marked source input to obtain an affine output containing them while excluding the first point, an impossibility. Taking the marked input of size \(\min(s,M)\) gives the dimension lower bound. The augmented vectors \((1,y_i)\) are linearly independent on every subset of at most \(s+1\) indices. Hence their binary subset sums through size \(\lfloor(s+1)/2\rfloor\) are distinct, giving the width bound.

If every output is instead a linear subspace, with \(A_X=\{0\}\) exactly when \(X=\varnothing\), choose nonzero \(y_i\) from singleton outputs and apply the same proof with linear spans. Then some output has linear dimension at least \(\min(s,M)\), and the width lower bound uses \(2^r\) on the left. For polynomial \(s,d\) and \(N=2^q\), the sparse syndrome compiler attains the resulting worst-case dimension even when no preservation of exact rank was required.
