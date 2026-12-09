# Membership-query stability at fixed affine cardinality

Let \(X\subseteq[N]\) be a raw Boolean oracle. A fixed transformation defines an output support \(A_X\subseteq\mathbb F_2^p\) by a deterministic point evaluator that can ask at most \(d\) adaptive reads of \(X\) for each output point. There is no bound on \(p\) in the main estimate. The transformation and any interpretation of its output can do arbitrary computation. We charge any source preprocessing to the raw read bound or account for it separately. The result concerns answers that are functions of the semantic output support.

Fix a baseline input \(X\), let \(A=A_X\) be a union of \(k_0\) nonempty affine spaces, and consider alternatives \(X\triangle B\) for pairwise disjoint nonempty blocks \(B\subseteq[N]\). Suppose each alternative output is a union of at most \(k\) affine spaces. Then

\[
\#\{B:A\not\subseteq A_{X\triangle B}\}\ \le\ k_0\,2^k d .
\tag{1}
\]

In particular, if all alternative outputs have cardinality at most \(|A|\), (1) bounds the number of blocks producing any different output. For a one-affine-space output it is \(2d\). The bound also holds if a fixed public union of \(h\) affine holes is removed from every output, with \(2^{k+h}\) in place of \(2^k\) and \(k_0\) counting the baseline affine carriers before puncturing.

## Proof by counting deleted points

For each of the \(k_0\) affine pieces \(C\) of \(A\), charge an alternative only if it deletes at least one point of \(C\). A point of \(C\) outside the alternative's \(k\) components has a simultaneous certificate of exclusion: one affine defining equation of each component fails there. Holding all these failures fixes a nonempty affine slice of \(C\) of codimension at most \(k\), all of whose points are deleted. Thus each charged alternative deletes at least \(2^{-k}|C|\) points of \(C\). In the punctured case also hold one failed equation per hole, since a deleted point was originally outside the holes. This gives at least \(2^{-(k+h)}|C|\) deleted points measured in the entire carrier.

For any output point \(y\in C\), a different value of its output membership requires some query on its baseline path to lie in \(B\). Otherwise the whole adaptive computation is identical through every probe. Since the blocks are disjoint and the baseline path has at most \(d\) probes, each \(y\) can be deleted by at most \(d\) of them. Counting deletion incidences on \(C\) from both ends gives at most \(2^k d\) charged alternatives. Sum across the baseline pieces. Equal cardinalities make every change a deletion somewhere. With unequal cardinalities the same conclusion holds for all changes weakly decreasing cardinality. [Lean incidence bound](AffineDeletionCounting.lean) · [Lean affine gap](AffineGapFlat.lean)

This argument also gives a fractional certificate for the whole output on any fixed-cardinality promise. Give each raw index weight \(2^k\sum_C\Pr_{y\in C}[i\text{ is probed on the baseline path at }y]\), with uniform \(y\) in each piece. The total weight is at most \(k_0 2^k d\). Every alternative with different output has disagreement coordinates of total weight at least one, by the same deleted fraction and the requirement that a baseline query intersects them. This remains valid for arbitrary disagreement sets, not just one-bit neighbors.

## Adaptive fixed-rank questions cannot see every singleton

Consider a raw decision procedure that can ask semantic questions about one or more such affine outputs, adaptively interleaved with direct source probes. Compare its empty-source execution to valid singleton executions. At each target query along the baseline path, for each singleton still following that path require the same output cardinality as on the baseline, or only that the singleton's output cardinality be no greater. One can prescribe a different cardinality at every query. For a single nonempty affine space the hypothesis holds in particular when the target dimension is fixed at that query.

For any singleton whose answer differs from the empty answer, locate the first differing reply. A direct probe can see at most one singleton. A semantic reply can first differ only if its support changes on that singleton. Apply (1) with one-point blocks, only to the variants that reach this node. The number of distinguishable singleton indices is at most

\[
\#\{\text{direct probes on empty}\}+
    \sum_{\text{target queries on empty}} k_0\,2^k d .
\tag{2}
\]

The support dimensions and the time needed to extract a requested property do not enter this bound. An exact zero-versus-one decider therefore needs (2) at least \(N\). For a randomized algorithm whose empty rejection and each singleton acceptance give acceptance-probability gap at least \(\Delta\), fix a tape and apply (2). Each singleton contributes at least \(\Delta\) to the expected number of distinguishing tapes. Hence the expected empty-path cost in (2) is at least \(\Delta N\), provided the promised fixed cardinality condition holds on each tape for every source reaching its queried node. This permits adaptive questions and arbitrary posterior interpretations of their semantic answers.

The exact \(2d\) single-affine bound is attainable on the zero-or-singleton source promise for every fixed output dimension \(r\ge1\), with enough output space. Start with a baseline affine space split into two parallel hyperplanes of dimension \(r-1\). Partition the \(2d\) detectable source indices into two classes of \(d\) indices. For each index, delete the matching baseline half and replace it with its own disjoint coset of that common direction outside the baseline. The remaining baseline half and the replacement are parallel cosets, and their union is affine of the same dimension \(r\). A point in a baseline half needs at most \(d\) probes to decide its deletion. A point in a replacement coset needs one probe to decide its addition. On other singleton inputs the output is unchanged. For \(r=0\) the sharp value is \(d\), by the same one-point incidence count. In contrast a dimension **increase** is possible for every singleton using one raw probe per point: keep a fixed zero and insert the tagged singleton point if marked. Every resulting support is a point or a binary affine line.

## Lossless sparse encodings need linear locality

Suppose the transformation on all source sets of size at most \(s\), \(1\le s\le N\), is injective as a map to supports with at most \(k\) affine components. The decoder can use the whole output; its local ability to recover a source index from one output point is immaterial. There is no fixed-cardinality assumption. Pick a legal source set \(X_0\) with maximal output cardinality. At least \(s\) one-bit changes of \(X_0\) remain legal: all \(s\) deletions if it has size \(s\), and all \(N\) one-bit changes otherwise. By injectivity and maximality, every such change deletes an output point. Apply (1) to show

\[
d\ \ge\ \frac{s}{k2^k}.
\]

For a single affine space, this is \(s/2\). Thus the linear local-read bound of the sparse syndrome construction is optimal in order among lossless affine support encodings, even if the output arity is arbitrarily large. For the specific syndrome representation of all subsets, the syndrome of \(s\) marked points needs all \(s\) originals queried affirmatively: removing any unqueried point changes membership in that syndrome subspace. [Sparse syndrome construction](sparse-witness-affine-span.md)

For a randomized codec, suppose a full-support decoder succeeds on each sparse input with probability at least \(1-\epsilon\) and can make at most \(e\) more source reads. Fix a random tape. In the Hamming ball of source inputs of size at most \(s\), keep edges whose two endpoints both decode correctly. Orient each edge from the endpoint with greater output cardinality, breaking ties publicly. Distinct supports along a retained outgoing edge force a deletion, so there are at most \(k2^k d\) of those edges per vertex. If an outgoing edge preserves the support, the common decoder must query the changed bit on its baseline path, so at most \(e\) such edges leave a vertex. The average retained edge count is at least \(1-2\epsilon\) times the original count. The ratio of edges to vertices of the full ball is its average Hamming weight, at least \(s/2\). Pair levels \(i\) and \(s-i\) and note the binomial coefficient on the larger level is at least the smaller, since their sum is at most \(N\). Therefore

\[
k2^k d+e\ \ge\ (1-2\epsilon)s/2.
\]

This uses a fixed decoder of the semantic support with no additional source description.

## Total-input deterministic decision trees

Suppose the transformation is defined on the entire source cube and has the same output cardinality everywhere. Set \(B=k2^k d\). Equation (1) bounds block sensitivity of every Boolean property of the support by \(B\). There is also a direct certificate for the entire output. Fix \(X\). A minimal block \(J\) whose flip changes the semantic support has \(|J|\le d\). Indeed choose a point deleted at \(X\triangle J\). Flipping back any one index of \(J\) restores the baseline support by block minimality, so the point evaluator's path at \(X\triangle J\) must query every index of \(J\). Take a maximal family of disjoint such blocks at \(X\). Their union has at most \(Bd\) indices and certifies the whole output, because a completion that changes it would contain one more minimal sensitive block disjoint from that union.

In particular an arbitrary Boolean semantic property has deterministic decision-tree complexity \(O(B^2d)\), independent of the output arity. One can use the certificate and block-sensitivity query strategy: repeatedly try a positive certificate compatible with all observed bits. If none exists answer zero. If the input matches that certificate answer one. On a negative input, the queried bits that disagree with the certificate form a sensitive block, because setting them to the certificate values forces positivity. Those blocks are disjoint in the successive rounds. Hence after more than \(B\) failed trials that have not already excluded all positive completions the input must be positive. This argument bounds queries, not the time to construct the decision tree. Closure of the entire Boolean cube under block flips is used here. [Decision-tree measures and certificate strategy](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf)
