# Exponential read-once lower bounds for coherent cuts

For every \(n=2^{2d}\) with \(d\ge 1\), there is an explicit safe ordered graph with \(32n\) states and horizon \(16n2^n\). Its only maps are saturated unit shifts and the identity. Its start and taboo predicates each use a state interval and a parity check. The indexed letter has an \(O(n)\)-node ordered binary decision diagram (OBDD) that reads the low index field first and may read the remaining raw bits in any chosen order. One graph serves all \(n\)-bit inputs. Its probe uses the input bits literally, with all other address bits fixed.

Every coherent cut agrees at these probes with a fixed sparse quadratic function of the \(n\) raw bits. Set \(\gamma=8-5\sqrt2>0\) and \(r_0=\gamma n/512\). If a free binary decision diagram (FBDD) with \(S\) nodes agrees with any coherent cut on a uniform random probe with probability at least \(1/2+\varepsilon\), then
\[
(1+3n)S\ \ge\ 2\varepsilon\,2^{r_0/2}.
\]
If an oblivious streaming evaluator makes \(k\ge1\) passes in the same order, with width \(W\), then agreement at least \(1/2+\varepsilon\) requires
\[
W^{2k-1}\ \ge\ 2\varepsilon\,2^{r_0/2}.
\]
Both inequalities hold for mixtures with a common size or width bound and a seed independent of the input. Exact one-pass streaming further requires \(W\ge 2^{r_0}\). The bounds also hold on a four-state graph with a single start and a single forbidden state. Both graphs admit a polynomial-size coherent cut given by a branching program that reads any raw bit at most eight times, with a fixed query sequence. This yields exponential separation at constant agreement advantage and fixed pass count.

## A sparse quadratic with large rank across each balanced cut

Let \(L=2^d\) and use the vertex set \(V=(\mathbb Z/L\mathbb Z)^2\). For vertex \((a,b)\), the eight Margulis–Gabber–Galil neighbor slots are
\[
(a\pm 2b,b),\quad (a\pm(2b+1),b),\quad
(a,b\pm 2a),\quad (a,b\pm(2a+1)).
\]
The multigraph adjacency matrix \(A\) has row sum 8, counts neighbor slots with multiplicity, and has second eigenvalue at most \(5\sqrt2\). Let \(G=(V,E)\) be the simple graph that discards all loops and keeps one copy of each distinct unordered nonloop pair. Its maximum degree is at most eight. Spectral expansion is used on the multigraph before this simplification. [Hoory, Linial and Wigderson, Chapter 8, Construction 8.1 and Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69)

For a balanced partition \(U\sqcup W=V\), let \(h=1_U-\tfrac12\mathbf 1\). It is orthogonal to the constant vector and has squared Euclidean norm \(n/4\). The number of crossing edges counted with multiplicity is
\[
1_U^{\mathsf T}(8I-A)1_U=h^{\mathsf T}(8I-A)h\ \ge\ \gamma n/4.
\]
A nonloop pair shares exactly one coordinate if it is adjacent, so only the horizontal or only the vertical slots can realize it. Within either family the unshifted increments are even and the shifted increments are odd modulo the even integer \(L\). Any given neighbor occurs in at most two slots. It follows that the simple graph has at least \(\gamma n/8\) crossing edges. The degree and spectral bounds together give \(|E|=\Theta(n)\).

Here are two elementary lower bounds from this edge count. A bipartite graph with maximum degree \(\Delta\) and \(e\) edges has an induced matching of size at least \(\lceil e/(2\Delta^2)\rceil\). After choosing \(uv\), discard all edges incident to any neighbor of \(u\) or \(v\), including \(uv\) itself. There are at most \(2\Delta\) such vertices and at most \(2\Delta^2\) edges incident to them. This leaves no adjacency between the chosen and future endpoints. Each matching edge then contributes a diagonal one of an identity submatrix of the cross-adjacency matrix. A stronger numerical rank bound for this purpose is \(\operatorname{rank}_{\mathbb F_2}(M)\ge e/\Delta^2\) for the same cross-adjacency matrix \(M\). At least \(e/\Delta\) columns have a one. A basis of \(r\) rows covers all such columns, since any column zero on the basis is zero on every row. The basis covers at most \(r\Delta\) columns. With \(\Delta=8\), every balanced \(M\) thus has rank at least \(r_0\).

Define
\[
q(x)=\bigoplus_{\{u,v\}\in E} x_u x_v.
\]
For each partition above write \(x=(a,b)\) on \(U,W\). Then \(q(a,b)=q_U(a)+q_W(b)+a^{\mathsf T}M b\) over \(\mathbb F_2\). For real functions \(f(a),g(b)\) with \(|f|,|g|\le 1\), and independent uniform \(a,b\),
\[
\big|\mathbb E f(a)g(b)(-1)^{q(a,b)}\big|\le 2^{-\operatorname{rank}(M)/2}.
\tag{1}
\]
Absorb the local phases \((-1)^{q_U},(-1)^{q_W}\) into \(f,g\). For each \(a\) the expectation over \(b\) is the normalized Fourier coefficient \(\widehat g(M^{\mathsf T}a)\). The argument is uniform over an image of cardinality \(2^{\operatorname{rank}(M)}\). Parseval gives \(\mathbb E_a\widehat g(M^{\mathsf T}a)^2\le 2^{-\operatorname{rank}(M)}\), and Cauchy–Schwarz proves (1). Indicator functions give the usual rectangle discrepancy bound.

## Every cut has the same probe value

Write \(P=8n\), and reserve \(P\) slots for an undirected edge list. The slots can be addressed by a vertex and a three-bit neighbor number. A slot for \(u\) with neighbor \(v\) is active if \(u<v\) in a fixed vertex order and its neighbor number is the first one at \(u\) yielding \(v\). This enumerates each simple edge exactly once. For raw input \(x\), let a slot signal be \(x_u x_v\) when active and zero otherwise. Write \(s(x)\) for the integer sum of all slot signals, so \(q(x)=s(x)\bmod 2\). The range is \([0,|E|]\) with \(|E|\le4n<P\).

Use the full binary state chain \(0,\ldots,4P-1\). Each letter is \(D(a)=\max(0,a-1)\), \(U(a)=\min(4P-1,a+1)\), or identity. For every \(x\) in numerical order, put a block of \(2P\) letters in the graph. In the first half apply \(D\) for a signal of one, with identities in the other slots. In the second half apply \(U\) under the same condition. The two halves each follow increasing slot order. The block acts as \(a\mapsto\max(a,s(x))\) on the full state chain. Indeed after the two halves its value is \(\min(4P-1,\max(0,a-s(x))+s(x))\), and the inner value is already at most \(4P-1\). In particular every full block fixes \([P,2P]\). The product of all blocks is the clip \(a\mapsto\max(a,|E|)\), since \(x=1^n\) activates every edge. Its rank defect is exactly \(|E|\).

The starts at layer zero are \(P+j\) for odd \(0\le j\le P\). The forbidden states at the horizon are \(P+j\) for even \(0\le j\le P\). Every start ends at its own state, which proves safety. The probe for input \(x\) is the state \(P\) at layer \(2P\operatorname{ord}(x)+P\).

- If \(s(x)\) is odd, the start \(P+s(x)\) retains its value through all earlier blocks and reaches \(P\) at the probe. Forward closure forces the cut label one.
- If \(s(x)\) is even, the probe reaches \(P+s(x)\) by the end of its own block and stays there through all remaining blocks. This is a forbidden terminal state, so forward closure forces the probe label zero.

The cumulative signed height lies in \([-P,0]\) and returns to zero at every block boundary. The finite theorem proves probe forcing and the existence of a coherent cut under this height invariant. [Lean](OrderedParityForcedCount.lean) · [Axiom audit](ordered-expander-cut-audit.log)

The layer address consists of an extra terminal bit, then the \(n\) raw block bits, then the half-block bit and \(\log_2 P\) slot bits. The full address has \(n+O(\log n)\) layer bits and \(O(\log n)\) state bits. At the probe only the \(n\) raw bits vary. The top bit is used for the single final layer beyond the last letter.

The slot predicate and the two endpoints are computable from the low field with \(O(\log n)\) Boolean gates for the modular arithmetic and comparisons. Two ordinary multiplexers use \(O(n)\) gates to read the selected raw bits. An explicit gate-list description therefore has \(O(n\log n)\) bits, and the description is generated in polynomial time from \(1^n\). There is also an \(O(n)\)-node OBDD for the indexed letter: read the low field as a binary tree with \(2P\) leaves, accounting separately for the terminal guard if it is supplied. After any leaf, at most two raw tests are needed, in the order permitted by the chosen raw variable order. The diagram may skip irrelevant variables. A layered version has polynomial size and width \(O(n)\). A transition relation given both state addresses also has a polynomial-size OBDD by reading those \(O(\log n)\) bits before the raw field and comparing with the three possible successors. None of these decoders reads an answer bit or a count supplied with the probe. [Shared saturated-shift construction and its suffix formula](ordered-shift-shared-cut.md)

## Four states, a single start, and a single top taboo

The same lower bounds hold on a second graph with states \(0<1<2<3\), start \(0\) and taboo \(3\). Its nonidentity letters all have rank exactly three. Its decoder still has an \(O(n)\)-node OBDD, now using a local trace test. This variant has \(O(n)\)-bit layer addresses.

Use an ordered circuit for \(q\) with two gates per edge: first the AND of that edge's two raw bits, then the XOR of the result with the running parity (initially zero). Let \(p=2|E|\). A candidate \(z\in\{0,1\}^p\) supplies the gate bits in that order. The \(p\) gate tests each look at a candidate output bit and at most two bits that are either raw inputs or earlier candidate bits. The final test requires the claimed output to be one. For each \(x\) exactly one candidate satisfies all the gate equations, and it passes the final test exactly when \(q(x)=1\).

In a candidate scan use reset \(A=(1,1,2,3)\), conditional kill \(B=(0,0,2,3)\) and latch \(C=(0,2,2,3)\), in that order, with one kill-or-identity slot per test. Starting from 0 or 1, reset sets the candidate live at 1, any failed test kills it to 0 and the latch sends it to 2 exactly if it survives. States 2 and 3 are fixed throughout. Scan all candidates in numerical order. The product \(F_x\) on the four states is
\[
F_x=(2q(x),2q(x),2,3).
\]
Let \(R\) reverse the active states \(0,1,2\) and fix 3. For each \(x\) use the ordinary scan, then the same scan in the same chronological order with each letter conjugated by \(R\), and finally apply \(J=(0,1,3,3)\). Conjugation preserves numerical order on the active interval and keeps its image below 3, so every reflected letter is nondecreasing on the whole chain. Its rank is the original rank. The reflected scan has product
\[
R F_x R=(0,2(1-q(x)),2(1-q(x)),3).
\]
The full \(x\)-block fixes 0 and 3. Its product is \((0,0,3,3)\) for \(q=0\) and \((0,0,0,3)\) for \(q=1\). The full graph concatenates the blocks in numerical order, making it safe from the single start. Each block, and the full product, has rank two.

Probe state 2 at the start of the reflected scan. If \(q(x)=1\), the unique trajectory from start 0 reaches this probe. If \(q(x)=0\), the probe survives the reflected scan at 2 and the finalizer sends it to the persistent taboo 3. Thus every coherent cut again reports \(q(x)\) at this probe. Lean verifies the letter ranks, order, safety, and the two reachability equivalences for arbitrary finite lists of checks and blocks. [Lean](OrderedSingleStartScan.lean) · [Axiom audit](ordered-expander-cut-audit.log)

For exact addressing, let \(P'=2^{\lceil\log_2(p+4)\rceil}\). A letter address below the horizon has the raw \(x\) bits, one reflection bit, the \(p\) candidate bits, and \(\log_2 P'\) low slot bits. Within each candidate the reset is at slot zero, the gate tests are at slots \(1,\ldots,p\), the output test is at \(p+1\), and the latch is at \(p+2\). Put \(J\) at slot \(p+3\) of the reflected all-ones candidate and use identity at all other unused slots. The horizon is \(2^{n+p+1}P'\); one extra leading bit encodes the terminal layer. The probe fixes reflection to one, candidate and slot to zero, and both state bits to the encoding of 2. An OBDD can read the reflection and low slot bits first. The chosen gate-test branch uses a decision tree on at most three raw or candidate bits. The finalizer branch checks whether the candidate is all ones, using \(O(p)\) nodes. Thus the decoder has \(O(n)\) nodes and permits any fixed order on the raw and candidate bits after the phase and slot fields. The description and its generation time are polynomial in \(n\). [Earlier single-instance reflection](width-four-eth.md#a-safe-forced-readout) · [Shared indexed cuts with an aggregate verifier](https://github.com/Fabnil/pequalnp-proofs/blob/124f4ab30953de0c23f57941857fb341d0284e95/research/ordered-indexed-cut.md)

## Adaptive read-once lower bound

An FBDD is a deterministic acyclic binary branching program with a queried variable at each nonterminal node and at most one query to each variable on every root-to-leaf path. Requiring this only on actual input trajectories is equivalent here. If a directed path has a first repeated query, its earlier query answers concern distinct variables, so some input reaches the repetition. Fixing probe address constants and bypassing their query nodes preserves the read-once property and does not increase size.

Use the standard full-program padding, followed by padding to read all variables at every leaf. For each original node \(v\), let \(U_v\) be the union of variable labels occurring strictly before \(v\) on any root-to-\(v\) path. For each original edge \(u\to v\), insert dummy queries to \(U_v\setminus(U_u\cup\{\operatorname{lab}(u)\})\). A dummy query ignores the answer. This preserves each route through original nodes. Induction shows that every prefix to an original \(v\) now reads exactly \(U_v\), and prefixes to an inserted node also agree on their queried set, since it lies on one padded edge. The queries are fresh since the sets of read variables increase by inclusion along original edges, and \(\operatorname{lab}(v)\notin U_v\) by the original read-once property. For each original leaf append dummy queries to its remaining variables before returning its answer. An \(S\)-node FBDD has at most \(2S\) edges and \(S\) leaves, so the padded size is at most \((1+3n)S\). [Chen et al., Section 3.4, Lemma 3.7](https://www.cs.sfu.ca/~kabanets/papers/shrink-apr-3.pdf#page=13)

Now stop after exactly \(n/2\) reads, just before the next query. For each possible stopping node \(v\), the same set \(U\) of \(n/2\) variables has been read on all prefixes to \(v\). Consequently the event of stopping at \(v\) depends only on those variables. For any input reaching \(v\), changing the unread variables leaves that execution prefix fixed. The continuation depends only on the complementary set. This gives an indicator \(f_v\) on \(U\) and an output sign \(g_v\) on \(V\setminus U\), so the contribution of this event to the correlation with \((-1)^q\) is \(\mathbb E f_vg_v(-1)^q\). Each such contribution has magnitude at most \(2^{-r_0/2}\) by (1), even though the partition may change from node to node. The stop events partition the input space. Hence the total correlation has magnitude at most \((1+3n)S2^{-r_0/2}\). Agreement of \(1/2+\varepsilon\) is correlation at least \(2\varepsilon\), proving the bound.

## Repeated sweeps in a common order

Fix the order of the raw bits and split it after \(n/2\). After restricting probe constants, any constant-address queries can be folded into the transition in their given positions. In every pass, Alice reads the first half and Bob the second. The simulation sends the current program state at each change of reader: once within each pass and once between passes. This is \(2k-1\) messages, each with at most \(W\) possible values. For each fixed transcript its compatibility constraints factor across the two readers, giving a rectangle. Its final output is a function of Bob's own bits and that transcript. Thus its contribution to correlation is of the form (1), with signs absorbed into Bob's factor. There are at most \(W^{2k-1}\) transcripts, which proves the bound. Conditioning on an input-independent seed fixes both the program and, if randomized, its scan order. The same bound on the correlation applies to each seed, hence also upon averaging.

For exact one-pass computation, any two first-half assignments with distinct \(M^{\mathsf T}a\) have distinct second-half residual functions, even allowing the additive constants \(q_U(a)\). The difference retains a nonzero linear term on the second half. Therefore at least \(2^{\operatorname{rank}(M)}\) states are needed at the middle of that pass.

## Polynomial read-eight cuts

The backward cut labels a state one when its unique trajectory avoids the terminal forbidden set. It is coherent by safety. At an arbitrary nonterminal query layer, compute its state \(b\) just after the current block. If the query is in the down half, let \(d'\) count the active signals among the remaining down slots, including the current edge index. Then
\[
b=\min(4P-1,\max(0,a-d')+s(x)).
\]
If the query is in the up half, let \(u'\) count the active signals in the remaining up slots. Then \(b=\min(4P-1,a+u')\). Later blocks preserve states in \([P,4P-1]\) and send states below \(P\) to states below \(P\), since every full block clips from below at \(s(y)\le |E|<P\). They therefore do not change whether \(b\) is taboo. At the final layer simply test the given state.

A branching program reads the low clock fields and state bits first, then follows the fixed endpoint list of the simple edges. Two logarithmic-bit counters suffice for the counts above, using the slot number fixed at each point of the scan and one temporary endpoint bit. It reads each raw variable at most its degree, hence at most eight times. Its width and total size are polynomial in \(n\), since it keeps \(O(\log n)\) bits and scans \(O(n)\) edge endpoints. The same count and comparison calculation also gives a polynomial ordinary Boolean circuit for the whole cut. The repeated-sweep lower bound distinguishes common-order passes from arbitrary repeated queries, even with a fixed query sequence.

For four states use the cut accepting the unique state reachable from 0 at each layer. To find that state inside an ordinary scan, compare the queried candidate with the unique true gate trace. An earlier valid candidate exists exactly when the true trace is numerically smaller and its final parity is one. In that case state 2 is already fixed. Otherwise the partial candidate starts from 0 and is determined by its reset and latch positions and the presence of a failed test among the slots already passed. In a reflected scan use the same calculation in reflected coordinates, with initial state \(R(2q(x))\). State 2 in those coordinates is absorbing and can be handled directly. The finalizer fixes the actual output 0. Earlier input blocks also fix 0.

To carry out these tests in one scan, read the two raw endpoints of each edge in circuit order and interleave the two claimed gate bits for that edge. Maintain the true and claimed running parities, the first difference from the true trace, and a flag for a failed test before the query position. The received slot and phase determine which of these flags to use. The program has polynomial width, reads each raw bit at most its degree, and reads each claimed bit once. It evaluates the forward cut on the whole graph.

## The same lower bound for a sparse pinned cover

Encode the AND and XOR gate equations of the expander circuit by their usual clauses of width at most three. Pin only the \(n\) raw inputs. The \(O(n)\) auxiliary gate variables and \(O(n)\) literal occurrences define a unique satisfying extension for every pin assignment. In particular, the total selector required by the sparse reduction exists on every input and is computed in \(O(n)\) ordinary gates by evaluating the circuit. The sparse reduction gives an instance of linear size and a unique covering list, with an ordinary \(O(n)\)-gate selector after the \(6(v+\ell)\) overhead.

Let \(i\) be the last parity gate. In the sparse construction, the membership flag of `cycleTrip F (.inl i) true` is precisely the selected value of \(i\). Fixing that triple address and any extra unpinned input ports to constants therefore leaves \(q(x)\) as a literal output projection of any selector for a covering list. The FBDD and repeated-sweep lower bounds apply to this one flag under the same uniform-input approximation guarantee. [Sparse reduction and output projection](https://github.com/Fabnil/pequalnp-proofs/blob/6a9668c947ca2972d1a0089a990c288d43c9ca66/research/SparsePinnedTriples.lean)

## Relation to earlier bounds

Bollig, Sauerhoff and Wegener obtain uniform-distribution lower bounds for more general syntactic read-\(k\) programs using a Hankel-matrix family, including the use of bilinear rank to control rectangle discrepancy. Andrews et al. use induced matchings of constant-degree expanders to control balanced ranks in algebraic branching programs, including an edge-sum quadratic as a starting polynomial. Here the same rank calculation separates the indexed Boolean decoder from every compatible read-once cut on one explicit graph per input length. The indexed reads can have high algebraic degree as functions of the slot and raw bits jointly. The Lean files check the finite forcing steps. The graph layouts, rank bound, and branching-program bounds are written proofs. [Bollig, Sauerhoff and Wegener, Section 6](https://www.academia.edu/7115315/On_the_Nonapproximability_of_Boolean_Functions_by_OBDDs_and_Read_k_Times_Branching_Programs) · [Andrews et al., Lemma 21 and Section 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.9/LIPIcs.ITCS.2026.9.html)
