# Opposite probes and the number of rounds for ordered cuts

An ordered four-state word consists of nondecreasing maps on \(0<1<2<3\). The horizon \(L\) is binary, a circuit evaluates the table at any position \(t<L\), and a cut takes a layer address of \(\lceil\log_2(L+1)\rceil\) bits and a two-bit state. Its accepted set contains the start 0, avoids terminal state 3, and propagates along every edge. The word is safe when the trajectory from 0 ends below 3. At most two nonidentity tables and the identity are used in each word. The trajectory from 3 may end at any state.

For independent challenge bits \(v_{xuz}\), put
\[
E_x(v)=[\exists u\ \forall z\ v_{xuz}=0].
\]
Each block \(x\) has \(m=2^n\) rows of width \(4m^2\). There are at least \(n\) independent blocks, with polynomial-length block addresses. In the oracle model, preprocessing reads these bits or makes ordinary \(\mathsf{NP}\) queries relative to them. Each transition evaluator is polynomial time with access to the raw bits, and each ordinary \(\mathsf{NP}\) verifier has the same access. The \(G\) safe graph descriptions are established before any cut-label answers and shared by all block queries on that assignment. A graph's transition depends only on its clock and the raw oracle, and its identity and horizon are the same for every decoder. A decoder for a block \(x\) uses at most \(Q\) label queries per round over \(R\) rounds, and may do polynomial-time raw and relative \(\mathsf{NP}\) work between rounds. Within a round its label addresses are chosen before receiving any answers in that round. Correctness is required for every choice of one coherent cut per graph.

**Results.** A construction that makes two probes in one graph equal to \(E_x(v)\) and its complement for every coherent cut cannot be a deterministic polynomial-time oracle reduction, even when the graph and probe order depend on raw or relative \(\mathsf{NP}\) preprocessing. More generally, to compute all the independent block answers in the round model above, with polynomial time, address lengths and query bounds in \(n\), one needs
\[
G R=\Omega(n/\log(n+2)).
\]
In particular a constant number of shared graphs and constant rounds cannot suffice. This includes truth-table access to polynomially many addresses whose clocks may depend on the raw data. The proof uses a single cut consistently at every repeat of a query. It does not require a prescribed end state for the trajectory from 3.

## The monotone suffix boundary

Write \(F_{t,L}\) for the product of the letters at positions \(t,\ldots,L-1\). The backward cut
\[
C(t,q)=[F_{t,L}(q)\ne3]
\]
is always coherent on a safe word. Since the initial trajectory is safe, starting at 0 at any intermediate layer is safe by monotonicity. If \(F_{s,L}(p)=3\), then for \(t\ge s\) the path from \(p\) reaches some \(q\le3\) at layer \(t\) with \(F_{t,L}(q)=3\). Thus \(F_{t,L}(3)=3\).

In a safe word there is consequently a threshold \(h\in[0,L]\), the first layer with \(F_{h,L}(3)=3\). At \(t<h\), all the backward labels equal one. At \(t\ge h\), the suffix has both a safe image from 0 and the forbidden image from 3, so its rank is at least two. Existence follows because the empty suffix has \(F_{L,L}(3)=3\). This boundary has one value for a whole graph, independent of a read address.

If two probes have opposite labels in every cut, one is rejected by the backward cut. Hence the later probe lies at or after \(h\). Evaluating its suffix gives its label, and the other label is the complement. Even the premise merely saying that the labels differ in every cut forces the two labels individually. If two cuts gave different orientations, their pointwise Boolean union would accept at both probes. The union is a coherent cut. Lean verifies this argument for any bounded partial order with monotone letters. [Paired probes and the suffix threshold](OrderedComplementaryProbes.lean)

## Evaluating the part at or after the threshold

The computational subroutine uses one oracle \(\mathcal A\) for succinct oriented alternation. Each input to \(\mathcal A\) describes a word over \(\{-1,0,1\}\), and the condition is that, with zeros erased, it is alternating and begins with \(+1\), or is empty. The word is still binary-addressed. In the relative version the evaluator circuit can use the raw bits. Reverse the signs to test the other orientation.

For prefix sums \(D_i\) of the signed word, including the full word, put
\[
E=\sum_i D_i(D_i-1).
\]
Every summand is nonnegative on integer heights. Its zero set is \(\{0,1\}\). The given orientation is exactly the condition \(E=0\). Thus \(\mathcal A\) is in \(\mathsf C_{=}\mathsf P\), since signed counts, products, and sums over binary addresses are GapP functions. It is also in \(\Pi_2^{\mathsf P}\). A violation is a first nonzero letter of the wrong sign or a pair of equal nonzero letters with only zeros between. These each have an existential index choice followed by a universal check. Ordinary \(\mathsf{NP}\) index searches reduce to the complement of \(\mathcal A\). Place an initial plus and emit a second plus at every valid witness slot. This word alternates precisely if there is no witness. The same statements hold relative to the raw bit oracle. [Finite quadratic criterion](OrderedAlternationGap.lean)

The following procedure can be used for all queries to a graph. Except in the case with a static ordinal cut specified below, the chosen cut is the backward cut. To evaluate its labels at or after \(h\), the two endpoint trajectories of the queried suffix are known to be distinct, with high terminal value 3. The procedure need not find \(h\).

- In an anchored suffix, no rank-one letter can occur. An identity-only suffix just compares the state to 3, and one nonidentity letter type reduces to a power. If a rank-two letter occurs, find its first occurrence. Before the first rank-two letter the nonidentity word is a power of the other letter. Evaluate the queried state through this prefix and the rank-two letter. The image consists of two ordered points. The endpoint trajectories must occupy these two points, since they cannot merge. The low point eventually finishes safely and the high point eventually finishes at 3. The answer is therefore whether the queried state reaches the low point. The search is an existential index test. Powers need only be counted up to three, since each orbit of a nondecreasing map on four states stabilizes by then. The test also covers the suffix in which both nonidentity letter types have rank two.
- If both generators have rank three and a chronological mixed pair \(ab\) has rank two, find the first \(b\) that has an \(a\) somewhere before it. Its closest preceding \(a\) makes them adjacent after erasing identities. Before this first pair the nonidentity sequence has the form \(b^*a^*\), so the same truncated-count computation applies. After the pair use the two-point test above. If the pair is absent, the whole sequence is \(b^*a^*\). If both mixed orders lose rank, select one in a fixed order. To evaluate the complete trajectory, instead of just the safe bit, the first and last rank-two factors determine its entry and exit ordinals. The intervening product must preserve the order of the two tracks. [Lean transport through two rank-two factors](OrderedRankTwoReset.lean)
- Suppose both mixed pairs preserve rank three. In increasing ordinal coordinates on each generator's image, a mixed step preserves ordinals. Let \(\eta_a,\eta_b\) be the ordinal maps induced by restricting each letter to its own image. If a common \(b_0\in\{0,1\}\) satisfies \(\eta_a(b_0),\eta_b(b_0)\le b_0\), use the static ordinal cut for the whole graph: before any letter accept just 0, and thereafter accept the first \(b_0+1\) points of the image of the most recent nonidentity letter. Identities leave this set fixed. The first letter sends 0 to the minimum of its image. At the finish, 3 is either absent from the image or is its highest point, which the cut excludes. Thus this cut works in the original graph regardless of where its high trajectory ends. Reading it needs only the latest nonidentity letter in the prefix.
- Among the 12 monotone rank-three tables, the only pairs in the last case without a common \(b_0\) are \(\{0012,1233\}\) and \(\{0013,1233\}\). In each pair, repeating the same letter gives rank two. Find the earliest such repeat in the suffix by binary search for the first prefix that fails both alternation tests. The preceding nonidentity word alternates, so ordinal transport computes the state up to the first rank-two factor. Apply the two-point test there. If there is no repeat, transport the ordinal after the first nonidentity letter to the final image. An identity-only suffix just compares the state to 3. The 12-table exhaustion and the rank-two conditions are given in the preceding proof. [Alphabet classification](ordered-two-generator-barrier.md#the-other-pairs)

The choice of cut is fixed per whole graph. For the static ordinal case use a fixed order of candidate thresholds. If the actual tables are not declared, discover their occurrence by one existential index query per table, a constant number on four states. Search for the first and last relevant positions by binary search with interval-existence queries. In the suffix rank calculation disregard letters that do not occur there. When using the static ordinal case, use the full graph's alphabet as above. Decide the static case on the full graph first. All work and query counts are polynomial in the binary clock and description lengths.

It follows that the paired-label problem, with the opposite-label premise, is uniformly in \(\mathsf P^{\mathcal A}\) and therefore in \(\mathsf P^{\mathsf C_{=}\mathsf P\cap\Pi_2^{\mathsf P}}\). The later probe has the promised suffix rank, and the fixed static cut also supplies its forced value when applicable. No cutoff index is advice to the evaluator. If descriptions and probes are generated uniformly, the same upper bound applies to the resulting paired language. If only a nonuniform length-dependent description is available, it is part of the advice. For general labels in one safe graph the same algorithm, supplied with the single graph-wide \(h\), evaluates a coherent cut in \(\mathsf P^{\mathcal A}\); the cutoff merely determines when to switch from the constant label in the backward case. For a width-\(w\) chain with \(s\) distinct safe terminal images, the paired argument instead supplies rank at least \(s+1\) at the later probe. The prior rank recursion then gives a uniform \(\Delta_{w-s}^{\mathsf P}\) paired-label bound. [General rank recursion](ordered-rank-upper.md)

## Arbitrarily accurate rational labels at bounded degree

An indexed letter guarded by at most \(r\) adaptive reads of independent raw bits has indicators of exact polynomial degree at most \(r\). Expand the decision tree into products of queried bits and their complements. At a fixed \(\mathcal A\) query, the prefix penalty \(E\) above is then a nonnegative polynomial of degree at most \(2r\) and is integer-valued. The ratio
\[
\frac{1-\lambda E}{1+\lambda E}
\]
approximates the signed answer to arbitrary accuracy as \(\lambda\) grows, with denominator positive. Raw reads have linear exact representations. The same representation handles ordinary relative \(\mathsf{NP}\) after the reduction to alternation, or directly by counting accepting witnesses.

This approximation property composes through adaptive queries with additive degree. In a decision tree node let \(N/D\) approximate its signed answer. Let \(N_+/D_+\) and \(N_-/D_-\) approximate the signed output in its two children on their respective reached domains. Use
\[
\frac{(D+N)N_+ +(D-N)N_-}{(D+N)D_+ +(D-N)D_-}.
\]
On a parent input, divide by \(D>0\). The coefficient of the correct child is close to two, and the other coefficient is arbitrarily small. After choosing the child approximations, the correct child's denominator has positive minimum on its finite reached domain and the other polynomials are bounded on the finite parent domain. Thus taking the node approximation sufficiently accurate keeps the new denominator positive and the output as close to the desired sign as needed. In particular depth \(T\) gives degree at most \(d=2\max(1,r)T\) for both numerator and denominator. Coefficient size can grow. The argument concerns degree and does not require these coefficients to be efficiently evaluated. Reached domains may be promises, with arbitrary behavior elsewhere.

For one pair of opposite probes, apply this calculation to the preprocessing and the evaluator of the later probe. The labels are recovered without any guessed threshold. If the output is \(E_x(v)\), a uniformly valid rational approximation of error below one gives a strict sign polynomial of degree at most \(d\) by taking its numerator. The some-empty-row predicate has sign degree at least \(m\), which rules out polynomial \(r,T\) in \(n\). This proof allows choosing the graph and both addresses by ordinary relative \(\mathsf{NP}\) preprocessing. They must be supplied in the same graph without using earlier cut replies to find the two opposite probes. [Minsky–Papert lower bound and symmetrization](https://www.cs.columbia.edu/~rocco/Public/r-main.pdf#page=36)

## A bound for finitely many choices of rational labels

Let \(f\) take signs \(\pm1\) on a finite Boolean cube and have sign degree at least \(m\). Take \(k\) independent copies \(x_i\) of its input. Suppose there are \(J\) candidate label vectors. For each candidate \(j\) and coordinate \(i\), there are rational functions of numerator and denominator degree at most \(d\) approximating \(f(x_i)\) to arbitrary accuracy on the domain where candidate \(j\) is correct. Denominators are positive on that domain. The domains cover all assignments, with one common \(j\) for all \(k\) coordinates. This premise allows all rational functions to depend on all \(k\) blocks and permits arbitrary behavior off their domains. If \(J<2^k\), then
\[
4 d k J \ \ge\ m.
\]

Here is a proof. Replace each rational function \(N/D\) by
\[
B=\frac{2ND}{N^2+D^2+\delta}.
\]
It lies in \([-1,1]\) everywhere, has positive denominator everywhere, and has degree at most \(2d\) in its numerator and denominator. If \(N/D\) approximates the correct sign, the new ratio still approximates it arbitrarily well after choosing a sufficiently small positive \(\delta\) on the finite correct domain.

Write \(B_{ji}\) for these globally bounded predictions and put
\[
U(x,z)=\prod_{j=1}^J\left(\sum_{i=1}^k (B_{ji}(x)-z_i)^2\right)
\quad(z\in\{\pm1\}^k).
\]
At the target vector \(z_i=f(x_i)\) some factor is at most \(k\epsilon^2\) when the approximants have error \(\epsilon\), so \(U\le k\epsilon^2(4k)^{J-1}\). On the other hand, for each \(x\) there is a sign vector \(z\) different from the signs of every candidate. With any fixed convention at zero, each sum then contains a term at least one. Thus the average over all \(z\) of \(U(x,z)\) is at least \(2^{-k}\). These inequalities and the conclusion under equality of weighted moments are checked over finite sets in Lean. [Finite loss inequality](FiniteRationalCover.lean)

Multiply \(U\) by the product \(W(x)>0\) of the squares of all \(Jk\) denominators. Each summand after clearing denominators has degree at most \(4dkJ\) in the raw inputs. Indeed each row's sum uses one squared difference numerator and the squared denominators for its other coordinates, and the rows are multiplied. On the sign cube reduce the \(z\)-dependence to multilinear form.

A sign-degree lower bound \(m\) gives a probability measure \(\mu\) on a single block which annihilates \(f P\) for every polynomial \(P\) of degree below \(m\). This follows by separating zero from the convex hull of the vectors \(f(x)\) times the monomial evaluations. If zero were outside that hull, some linear combination of monomials would have strict correct sign. Use the product measure \(\mu^{\otimes k}\). If \(4dkJ<m\), each nonconstant monomial in \(z\) integrates to zero in \(W U(x,(f(x_i))_i)\). Fix the other blocks and apply the single-block moment condition to a coordinate appearing in the monomial. The same monomial integrates to zero with independent uniform \(z\). The two weighted moments are therefore equal.

The pointwise inequalities contradict equality of moments at sufficiently small \(\epsilon\), since both inequalities are multiplied by the same positive \(W\), with \(\mathbb E W>0\). Thus no bound on denominator size or on the rate of convergence of the approximations is needed. [Sign degree duality and the Minsky–Papert example](https://www.cs.columbia.edu/~rocco/Public/stoc03-ptfdb.pdf#page=26)

## Sorting the queries in each round

For the \(G\) shared graphs, choose one cut per graph by the algorithm above. In the static ordinal case the choice needs no threshold. In all other cases use the backward cut. Consider \(k\) chosen blocks jointly and restrict all other challenge bits as constants. Simulate their preprocessors and all \(R\) rounds. For each graph and round sort the probe addresses from those \(k\) decoders by time, breaking ties in a fixed order. At most \(kQ\) probes in this round belong to one graph. The threshold of that graph induces a prefix of the sorted list strictly before the threshold. Ties in the actual prefix are never split.

Guess the *length* of this prefix in each of the \(GR\) lists, without guessing any full binary time. This gives at most
\[
J=(kQ+1)^{GR}
\]
candidate strings. For a fixed candidate simulate each round as follows. In the backward-cut case answer one to the guessed early probes and run the anchored suffix algorithm on the rest. In the static ordinal case just run the fixed cut algorithm. Perform the ordinary postprocessing in each round. If a graph is queried again, use the same prescribed cut on inputs where the guesses are correct.

For each raw assignment at least one candidate is correct simultaneously for all simulated queries. To see this, take the lengths from the actual canonical transcripts. Inductively the candidate has the correct earlier answers and therefore makes the same requests at the next round. This includes the case where address order depends on data, ordinary \(\mathsf{NP}\) preprocessing, or earlier rounds of cut answers. The sorting is performed as part of each candidate simulation. Each list is fixed before its round's cut answers, which is exactly where the restriction on round structure is used. If a candidate is invalid on part of the domain, use any total polynomial-time implementation off its good domain. The oracle answers used for the actual simulation are counted only on the good domain. The simulation never computes the threshold.

After choosing a candidate, the entire joint simulation uses raw reads and \(\mathcal A\) queries. Let \(T\) bound its elementary decision-tree depth, including graph and address preparation, relative \(\mathsf{NP}\) tests, and evaluation of the suffix routines. Each guard and verifier has locality at most \(r\) in raw bit queries, bounded by its polynomial running time. The rational composition lemma supplies degree \(d=2\max(1,r)T\) for each output on the candidate's good domain. Domain membership can depend arbitrarily on the raw data. No test of domain membership is required. The label extraction guarantee applies because the actual candidate reads one coherent cut per graph throughout.

The rational-cover bound gives \(m\le 8 k J\max(1,r)T\) whenever \(J<2^k\). With \(m=2^n\) choose \(k=n\) independent blocks. If \(J\ge2^k\), it already satisfies the following necessary bound:
\[
(nQ+1)^{GR}\ \ge\ \frac{2^n}{8n\max(1,r)T}.
\]
The same bound holds when \(J<2^k\) by the cover argument. Taking logarithms gives \(GR=\Omega(n/\log(n+2))\) when the preparation, index and query parameters are polynomially bounded. This is a limit on deterministic reductions to coherent cut labels on shared four-state graphs, even when the compiler may choose a different pair of generators on each graph.

A fixed graph with two raw-independent probe addresses that separately force two independent some-empty-row answers admits a shorter contradiction. Freeze the table of the earlier probe to an input on which it is rejected, leaving the other table independent. The later suffix has rank at least two for every completion. The uniform decoder above now computes the remaining hard bit without guesses. If a raw-only polynomial-time preprocessor chooses the two addresses, fix its transcript on an all-marked input and freeze all touched rows. At most polynomially many rows are lost, so the unqueried rows still give an exponential sign-degree lower bound. Complementary probes give the earlier stronger version with ordinary relative \(\mathsf{NP}\) preprocessing and arbitrary address order.

## Why the shape of the advice matters

The proof uses the order structure of the graph's threshold. An argument using only that there are few bits of graph advice would fail. Here is an explicit comparison with probabilistic polynomials.

For a row of \(b=4m^2\) bits, sample subsets with densities \(2^{-j}\), through \(j=\lceil\log_2 b\rceil+1\). Use pairwise independent hashing and \(O(\log(km+2))\) independent trials, and share all trial seeds across rows and blocks. For a row of positive weight \(w\), some density has mean selected count \(\lambda\) in \([1/4,1/2]\). Pairwise independence gives probability of selecting exactly one marked position at least \(\lambda-\lambda^2\ge3/16\). Indeed \(Y-Y(Y-1)\le[Y=1]\) on nonnegative integers, where \(Y\) is the selected count. The polynomial \(Q_{\rm row}\) obtained by multiplying \(1-\sum_{z\in S}v_z\) over all selected subsets \(S\) is one on an empty row and is zero as soon as a trial isolates a mark. With positive probability a shared seed isolates a mark in every nonempty row of all \(k\) blocks, by a union bound. Then \(\sum_{\rm rows}Q_{\rm row}^2\) counts exactly the empty rows in each block. It gives both a sign polynomial and arbitrary-accuracy rational labels with degree \(O(\log^2(km+2))\), using a common seed of polylogarithmic length. For example an affine random binary matrix on column addresses with a shift and enough output bits gives all density levels by restricting its first \(j\) output bits. Use one such matrix and shift per trial. Thus a collection of low-degree predictors indexed by unrestricted short common advice can label all the independent blocks. The graph proof instead bounds the number of *rank patterns in the queried order*. [Tarui on probabilistic polynomials](https://doi.org/10.1016/0304-3975(93)90214-E)

The paired and round bounds refine the earlier two-generator obstruction by removing the global high-track promise from these shared-graph settings. One separately chosen graph per input still supports the unanchored \(\Sigma_2^{\mathsf P}\) construction using the pair \(\{0002,1233\}\). Concatenation fails because a positive block can merge the already existing negative paths with the safe path. With three generators the stable replay uses one probe per block on a single graph and survives all surrounding blocks. Succinct-word evaluation and its relation to leaf languages were already established. The additional argument uses the freedom of a coherent cut, two known opposite labels, or the ordering of a family of queries relative to a common boundary. The bound leaves open unrestricted adaptive access and nonrelativizing uses of structured verifiers for two-generator graphs. [Single-graph contrast and earlier obstruction](ordered-two-generator-barrier.md) · [Three-generator replay](ordered-rank-replays.md) · [Borchert–Lozano on succinct words](https://eccc.weizmann.ac.il/report/1996/006/)
