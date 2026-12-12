# Succinct bucket families and dense second-level search

Consider the version of bucket-seed selection where the input specifies a polynomial-time partition evaluator and a polynomial number of ordered buckets. The promise is that a \(1-\delta\) fraction of seeds are good. A seed is good when each nonempty row has at most \(c\) marks in its first occupied bucket. Validity of a fixed seed is a \(\Pi_2\) predicate. A failure names a row, a bucket, and \(c+1\) marks in it, and checks universally that every earlier column is unmarked.

This version captures dense \(\Pi_2\) search. Start with a raw-local relation
\[
R(s)=[\forall u\ \exists z\ V(A,s,u,z)]
\]
whose good \(s\)'s have density at least \(1-\delta\). Rows of the new table have indices \((x,u)\), with \(x\) the same width \(a\) as \(s\). Each row marks a sentinel column \((i,x_i)\) for every \(i=1,\ldots,a\), \(c+1\) fixed dummy columns, and witness columns \(z\) with \(V(A,x,u,z)\). Use disjoint tags for the three kinds of columns and pad with unmarked columns.

The seed is \((s,\sigma)\). Put sentinel column \((i,b)\) in bucket \(i\) if \(b\ne s_i\), and otherwise in the last bucket. Put the \(c+1\) dummy columns in the last bucket. Place the witness columns in the standard \(\sigma\)-priority buckets, after the \(a\) possible mismatch buckets and before the last bucket. There are \(a+q+2\) buckets when the witness column has \(q\) bits. The evaluator for the partition performs a bit comparison or a finite-field priority computation. The raw row evaluator performs at most one invocation of \(V\).

For any row with \(x\ne s\), the first mismatch bucket has exactly one mark. When \(x=s\), all its sentinel marks are in the last bucket. A row with no marked witness then has a first occupied bucket with at least \(c+1\) marks, so it rules out every \(\sigma\) at that \(s\). If \(R(s)\) holds, all of its witness supports are nonempty. The simultaneous sampling argument supplies a good \(\sigma\) with probability at least \(1-\epsilon\) across its rows \(u\). Those rows have their first occupied bucket in the witness zone, with the cap satisfied. Thus
\[
\{s:\exists \sigma\ (s,\sigma)\text{ good}\}=\{s:R(s)\},
\qquad
\Pr_{s,\sigma}[(s,\sigma)\text{ good}]\ge(1-\delta)(1-\epsilon).
\]
Dropping the density promise gives the same reduction for total \(\Pi_2\) search, with the guarantee of at least one valid output. A deterministic \(\mathsf{FP}^{\Sigma_2}\) algorithm for dense \(\Pi_2\) search would also choose the common seed for the fixed priority-family mixed-cut construction. The reverse reduction above concerns the richer problem with a supplied partition family.

## Raw width in certificate search

The fragile-input estimate for a width-\(d\) CNF needs \(d\rho\) small. Keep the independent mark distribution, group conditioning and \(K\) heavy tuples of the [certificate argument](ordered-seed-selection.md#a-limit-on-existential-certificate-search). An accepting table is fragile if blanking any one selected tuple falsifies its CNF. Fix one falsified clause for each tuple on this input. It has at most \(d\) outward dependencies, where a dependency from \(i\) to \(j\) means the clause for \(i\) uses a free variable of \(j\).

Choose a uniform subset \(S\) of size \(m=\lfloor K/(2d+1)\rfloor\) independently of the remaining marks. For each selected tuple, conditioned on its being selected, the union bound gives probability at most \(d(m-1)/(K-1)\le1/2\) that another selected tuple is one of its dependencies. The expected count of selected tuples without such a dependency is at least \(m/2\). Since the count is at most \(m\), it is at least \(m/4\) with probability at least \(1/3\).

For fixed \(S\), condition on all bits outside its free variables. For each \(i\in S\), choose the first clause avoiding all other selected free variables that is false when \(i\) is blanked. If it exists, its satisfaction needs a positive marked bit among at most \(d\) free variables of \(i\). These requirements are independent across tuples. Every dependency-free tuple witnessed by a fragile input has such a clause, which is satisfied because the input satisfies the CNF. With \(j=\lceil m/4\rceil\), fragility therefore has probability at most
\[
3\binom mj(d\rho)^j,
\qquad
\rho=\frac{16(c+1)J}{B}.
\]
The heavy-row lower-tail error is added as before. The bound is exponential in \(M/(td)\) whenever \(d\rho\) is below a sufficiently small constant, rather than requiring \(d^2\rho\) to be small. The deletion pushforward and round argument then use this stronger error bound.

On the other side, fixed-seed goodness can be checked by a universal test reading at most \(B\) raw bits. One universal choice names a row, a bucket and \(c+1\) purported marked cells in it. Reject that seed if the chosen cells are distinct marks and there is no mark in any earlier bucket. The dyadic priority family uses at most \(B/2+c+1\) reads in such a test when \(B\) is a power of two. Thus a single total \(\Sigma_2\) eligibility certificate becomes possible at linear row width. When there are many more rows than columns, the lower bound excludes widths below a constant times \(B/((c+1)J)\), provided \(M/(td)\) dominates the certificate length. The resulting threshold is near linear in the column count under polynomial caps and bucket counts.

## A fixed partition for sparse rows and affine fragments

Suppose each row either contains at most \(c\) marks or contains an affine coset of codimension at most \(k\) in its marked set over \(\mathbb F_2^q\). The coset and its equations need not be supplied. The rows may mix the two cases.

There is a fixed deterministic hitting set \(H\) for all such cosets of size \(2^{O(k)}\operatorname{poly}(q)\). In a binary field \(F\) of size greater than \(2^k(q-1)\), use
\[
H=\left\{(\operatorname{Tr}(b\alpha^i))_{0\le i<q}:\alpha,b\in F\right\}.
\]
Take the least suitable extension degree that is a power of two, using the explicit quadratic tower in the priority construction. For a nonempty parity on coordinates, averaging over \(b\) cancels unless the nonzero polynomial \(\sum_{i\in I}\alpha^i\) vanishes. The bias is at most \((q-1)/|F|<2^{-k}\). The indicator of a codimension-\(d\) affine coset is the average of its \(2^d\) defining parity characters, with signs for the offset. Its expectation on \(H\), counted with multiplicity, is at least \(2^{-d}(1-(2^d-1)(q-1)/|F|)>0\) for \(d\le k\). Deduplicate the listed points for the partition.

Put each member of \(H\) in its own early bucket, and all other columns in one last bucket. A row hitting \(H\) has a singleton first occupied bucket. A row missing \(H\) has at most \(c\) marks. The fixed partition is therefore good on the entire class. Equivalently a local verifier can replace every row hitting \(H\) by one dummy mark and preserve all other rows, using \(|H|+1\) raw reads for each transformed mark test. The guarded evaluator uses polynomially many such tests per slot. This gives one deterministic shared A2 graph with polynomial read width when \(k=O(\log q)\) and \(c=\operatorname{poly}(q)\). The at-most-one-mark hard family remains a subfamily of the promise.

For the stable-row eraser model there is also a necessary local width of \(2^k\) for \(k\le q\). Restrict each of the \(2^k\) coordinate cosets to be wholly marked or wholly unmarked, independently. Every nonempty support is then permitted. The signed-total invariant of the A2 maps gives a polynomial equal to a nonzero multiple of the all-zero indicator on these independent flag bits: on nonempty rows the two below-top rails stay distinct and their high trajectory supplies a fixed signed sum, while on the empty row the eraser has a strictly smaller signed sum. A local column read is just one flag read. The resulting polynomial has degree at most the local width, and the all-zero indicator on \(2^k\) independent bits has degree \(2^k\). The same argument restricts to any \(c\le 2^q\) possible singleton locations in the sparse case and yields width at least \(c\).
