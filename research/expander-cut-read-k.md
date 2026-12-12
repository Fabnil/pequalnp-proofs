# Syntactic read-k lower bounds for shared ordered cuts

For every \(n=4^d\) with \(d\ge1\) and \(k\ge1\), put
\[
 D=2^{64k+192},\qquad r=\left\lfloor\frac{n}{2^{65k+194}}\right\rfloor.
\]
There is one explicitly constructed graph per \((n,k)\), with four ordered states, start \(0\), taboo \(3\), and an indexed letter decoder given by an OBDD of \(O(nD)\) nodes. Every nonidentity letter has rank three and the full word has rank two. A fixed layer-address projection of \(n\) raw bits forces the same Boolean value in every coherent cut. The decoder reads the phase and low slot bits first and then permits any order of the remaining raw and auxiliary address bits.

For uniform raw inputs, agreement at these probes with probability at least \(1/2+\varepsilon\) by a deterministic syntactic read-\(k\) branching program of size \(S\) requires
\[
   (2S+1)^{4k^2}\ \ge\ \varepsilon\,2^{r/2}.
   \tag{1}
\]
The bound also holds for a randomized program when fixing all random choices produces a syntactic read-\(k\) program of size at most \(S\) and the choices are independent of the input. A nondeterministic syntactic read-\(k\) program with \(M\) edges computing the exact probe bit has
\[
    (M+1)^{4k^2}\ \ge\ 2^r/4. \tag{2}
\]
The same statements apply to the membership of one fixed triple in a sparse pinned cover with \(O(nD)\) allowed triples and a unique solution for every pin assignment.

For fixed \(k\), the decoder and cover construction have linear size and these bounds are exponential at constant agreement advantage. The choice \(k=\lfloor\log_2 n/260\rfloor\) for sufficiently large \(n\) gives a polynomial-size decoder and a lower bound \(2^{\Omega(n^{3/4}/\log^2n)}\). Choosing \(k=\lfloor\log_2\log_2 n\rfloor\) instead gives a near-linear description and a lower bound \(2^{n/(\log n)^{O(1)}}\) for one family with a growing read limit.

## A sparse quadratic with rank between smaller disjoint sets

Take the Margulis–Gabber–Galil 8-regular multigraph on \((\mathbb Z/2^d\mathbb Z)^2\). Its adjacency \(A\) is symmetric, with second eigenvalue at most \(5\sqrt2\). The lazy normalized adjacency \(W=(A+8I)/16\) is positive semidefinite and has nonconstant eigenvalues at most \(\rho=(8+5\sqrt2)/16<19/20\). Put \(t=16(k+3)\), so \(\rho^t < 2^{-(k+3)}\), since \((19/20)^{16}<1/2\). Form the simple graph \(G\) with edge \(\{u,v\}\) for distinct \(u,v\) if a length-\(t\) walk in the lazy multigraph joins them. Its maximum degree is at most \(D=16^t\), and an edge set can be computed in time polynomial in \(nD\) by enumerating neighbor slots and removing loops and duplicates. The quadratic uses the simple support graph. [Gabber–Galil spectral bound, Hoory, Linial and Wigderson, Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69)

For disjoint sets \(U,V\) with \(|U|\,|V|\ge n^2/(2\cdot4^k)\), exchange the sets if needed so that \(V\) is larger. Let \(V_0\) be the zero columns in the simple cross-adjacency matrix. Since \(1_U^{\mathsf T}W^t1_{V_0}=0\), subtracting off the constant components and using the operator norm on their orthogonal complement gives
\[
   |U|\,|V_0|/n\ \le\ \rho^t\sqrt{|U|\,|V_0|}.
\]
This implies \(|V_0|\le \rho^{2t}n^2/|U|\le |V|/32\), including when \(V_0\) is empty. The matrix therefore has at least \(|V|/2\) nonzero columns. Basis rows cover all of them, because a column zero on a basis is zero on every row. A row has at most \(D\) nonzero entries. As \(|V|\ge\sqrt{|U|\,|V|}\ge n/2^{k+1}\), the cross-adjacency has rank at least \(r=\lfloor n/(2^{k+2}D)\rfloor\) over \(\mathbb F_2\).

Define \(q(x)=\bigoplus_{\{u,v\}\in E(G)}x_ux_v\). For any such \(U,V\), condition arbitrarily on the remaining coordinates. On \(U,V\) the polynomial has the form
\[
             q(a,b)=q_U(a)+q_V(b)+a^{\mathsf T}B b
\]
over \(\mathbb F_2\), where \(B\) is the simple cross-adjacency. The fixed bits only change the within-party polynomials. For any real \(f(a),g(b)\) bounded in absolute value by one,
\[
   \big|\mathbb E_{a,b} f(a)g(b)(-1)^{q(a,b)}\big|
           \le 2^{-\operatorname{rank}(B)/2}.
   \tag{3}
\]
Indeed absorb the two within-party signs into \(f,g\). For each \(a\) the expectation over \(b\) is a Fourier coefficient of \(g\) at \(B^{\mathsf T}a\). This argument is uniform over an image of size \(2^{\operatorname{rank}(B)}\). The bound follows by Parseval and Cauchy–Schwarz.

For a rectangle \(F\times H\) on which \(q\) is constant, the stronger measure bound \(2^{-\operatorname{rank}(B)}\) holds. If the rectangle is nonempty, choose \(a_0\in F,b_0\in H\). Subtract the four equal polynomial values to see that the spans \(P=\operatorname{span}(F+a_0)\) and \(Q=\operatorname{span}(H+b_0)\) satisfy \(B^{\mathsf T}P\perp Q\). Thus \(\dim P+\dim Q\le |U|+|V|-\operatorname{rank}(B)\). Then \(|F|\le 2^{\dim P}\) and \(|H|\le2^{\dim Q}\).

## Disjoint trace rectangles for adaptive repeated queries

The restriction is syntactic. Every directed source-to-sink path queries each variable at most \(k\) times, regardless of whether the queried literals are consistent. Use the canonical trace construction of Borodin, Razborov and Smolensky. Here the uniqueness of the trace on each path gives a partition for deterministic programs. [Borodin, Razborov and Smolensky, Section 2](https://www.cs.toronto.edu/~bor/Papers/lower-bounds-read-k-times-branching.pdf#page=5)

For nodes \(u,v\) let \(X(u,v)\) be the set of variables occurring on some directed path from \(u\) to \(v\). Put \(h=\lceil n/(4k)\rceil\). Traverse a path from its starting node \(u\) until the first edge \((v,w)\) for which \(|X(u,w)|\ge h\). Record that edge and restart at \(w\). The trace is the list of recorded edges. The union of variables over paths to successive nodes increases along the path, so this process is unique. In each segment preceding a trace edge, the factor requiring a consistent path from \(u\) to \(v\) followed by that edge depends on at most \(h\) bits. This is because \(|X(u,v)|<h\) and the edge tests at most one bit. The final segment up to the terminal sink satisfies the same bound. Conversely, concatenating paths satisfying these factors realizes this trace. Every node before the recorded edge has its variable union contained in \(X(u,v)\), so the edge really is the first crossing. The last segment stays below the threshold by the same containment.

Each variable lies in at most \(k\) of the full segment variable unions \(X(u,w)\), counting also the last segment with terminal endpoint. Otherwise select a directed subpath testing it in every segment where it occurs, then concatenate. This gives a directed source-to-sink path reading that variable more than \(k\) times. The directed acyclic graph ensures the concatenation has no repeated nodes apart from common endpoints. As each recorded edge contributes a union of cardinality at least \(h\), there are at most \(kn/h\le4k^2\) recorded edges. The number of possible traces with \(M\) edges is at most \(\sum_{j=0}^{4k^2}M^j\le(M+1)^{4k^2}\). This count applies separately for each of the two terminal outputs. One can merge sinks of the same bit into a single common sink, retaining parallel edges. In a deterministic program a fixed input follows a unique path. Consequently the conjunctions for its trace and terminal bit form a disjoint partition of the input cube.

To group the factors for a trace, color their support sets independently with two colors. For an input coordinate used in a support, designate it left-exclusive if all its supports are of the first color and right-exclusive if all are of the second color. Assign each unused coordinate an independent random color. Since a variable has at most \(k\) supports of size at most \(h\), it shares a support with at most \(k(h-1)<n/4\) other variables. Among ordered pairs of distinct coordinates, at least \(n^2/2\) pairs share no support, for \(n\ge4\). For each such pair \((u,v)\) the probability that \(u\) is left-exclusive and \(v\) right-exclusive is at least \(4^{-k}\). The two relevant color sets are independent, and an unused variable requires just one assigned color. Some coloring gives disjoint exclusive sets of product size at least \(n^2/(2\cdot4^k)\). Conditioning on their common complement, the trace term factors into a rectangle on these two sets. The two sets can differ with the trace.

Each deterministic trace term has absolute correlation with \((-1)^q\) at most \(2^{-r/2}\) by (3), also after averaging over the common complement. Multiply each term by its output sign. The trace terms are disjoint, so their sum is exactly the program's sign. Thus the total correlation is bounded by \(2(M+1)^{4k^2}2^{-r/2}\). Agreement \(1/2+\varepsilon\) entails correlation \(2\varepsilon\). Merging the two sinks as above, \(M\le2S\) for a binary deterministic program. This proves (1). Averaging over fixed random choices preserves the bound. For randomized DAGs with random nodes of bounded outdegree, fixing the choices and bypassing these nodes gives the claimed deterministic programs and preserves the syntactic restriction.

In a nondeterministic program for the exact target, every accepting trace term is contained in \(q^{-1}(1)\). These trace terms need only cover that set. Condition on the other coordinates in each term. Every resulting rectangle is monochromatic and has measure at most \(2^{-r}\), giving the same upper bound on the measure of the term. The graph \(G\) has an edge, since its lazy walks include paths with one nonloop step. Fixing all but the endpoints of one edge leaves the term \(ab\) plus affine terms, a function taking the value one at least once among the four possibilities. Thus \(q^{-1}(1)\) has measure at least \(1/4\). The union bound over traces proves (2).

The average-case argument also applies to syntactic unambiguous nondeterministic programs that approximate \(q\). Their accepting trace terms are disjoint. Writing their output sign as \(1-2\sum_T 1_T\) and bounding the bias of \(q\) by (3) gives a bound \((1+2(M+1)^{4k^2})2^{-r/2}\) on absolute correlation. The disjointness refers to accepted inputs.

## Force the readout without a selector

The lower bound also holds with a jointly cubic physical decoder, using the [sixteen-state shared graph](shared-cubic-sixteen.md). The construction below uses four states and an indexed table.

Apply the [four-state scan](expander-shift-cut-read-once.md#four-states-a-single-start-and-a-single-top-taboo) to the circuit computing \(q\) as an edge-ordered AND/XOR scan, with one AND and one XOR per edge. The gate count \(p=2|E(G)|\) is at most \(nD\). Candidate addresses contain a \(p\)-bit trace, and each gate-test letter addresses at most three bits. The last output test asks for value one. For every input \(x\), exactly one trace satisfies the gate equations, and that trace passes the output test exactly when \(q(x)=1\). Enumerating all traces in the binary clock supplies this trace without knowing it.

In ordinary scanning coordinates, a candidate resets state \(0\) or \(1\) to live state \(1\), sends state \(1\) back to \(0\) on any failed test, and moves a surviving live state to \(2\) at its latch. States \(2,3\) are fixed. The full scan sends \(0\) to \(2q(x)\). Its conjugate by reversing \(0,1,2\) and fixing \(3\) sends \(0\) to \(0\) and sends \(2\) to \(2(1-q(x))\). Follow it with the letter \((0,1,3,3)\). The full \(x\)-block fixes both \(0\) and \(3\), and has image \(\{0,3\}\). Put all \(x\)-blocks in numerical order. Probe state \(2\) at entry to the reverse scan in the \(x\)-block. The actual start reaches the probe for \(q(x)=1\). For \(q(x)=0\), the probe reaches \(3\) even through all later blocks. These are the respective forcing certificates. [Finite scan and rank proof in Lean](OrderedSingleStartScan.lean)

Take \(P=2^{\lceil\log_2(p+4)\rceil}\). The letter address, before the extra terminal bit, comprises the \(n\) raw bits, a reverse flag, \(p\) trace bits, and \(\log_2P\) slot bits. The horizon is \(2^{n+p+1}P\). The finalizer appears once at the last trace of the reverse scan, on a dedicated slot. The decoder OBDD reads the reverse flag and low slot field, then reads the few queried gate bits in the chosen order. The finalizer branch uses an all-ones check on the trace. It has \(O(nD)\) nodes and an explicit description of \(O(nD\log(nD))\) bits. At the probe all bits except the raw \(x\) field are fixed constants. Substituting these constants into a candidate branching program keeps its syntactic read limit and never increases its size. There is one graph shared by the whole probe family for that length.

For the wider shift graph one can also use the forward and reverse edge-count scans, with \(P\) replaced by a power of two larger than \(|E(G)|\). That graph needs \(O(nD)\) states, with the same projected probe bit. In both constructions there is a polynomial-size cut using a fixed query sequence with at most \(D\) reads of each raw bit. It evaluates the gate trace or the running edge counts directly. This also gives an ordinary polynomial-size Boolean cut circuit.

The [sixteen-state shared cubic construction](shared-cubic-sixteen.md) gives the same projected probe under an explicit joint-degree-three decoder, with the entire source input carried in the clock.

To transfer the bound to the cover, use the width-three gate-equation CNF with raw inputs as pins. It has \(O(nD)\) variables and literal occurrences, with exactly one satisfying extension for each total pin assignment. Its selector is obtained by circuit evaluation. The sparse reduction gives a unique covering list and an ordinary selector circuit with \(O(nD)\) gates. The last XOR output bit is membership of the single distinguished triple `cycleTrip F (.inl i) true` for that variable \(i\). Fix its triple address and any unused input ports to constants. This recovers \(q\) by an output projection, so every lower bound above applies to this one flag. [Lean sparse encoding and transfer](https://github.com/Fabnil/pequalnp-proofs/blob/6a9668c947ca2972d1a0089a990c288d43c9ca66/research/SparsePinnedTriples.lean)

Sauerhoff proved exponential lower bounds for randomized syntactic read-\(k\) programs, and Bollig, Sauerhoff and Wegener proved uniform-distribution nonapproximability in that model. A powered spectral expander and the exact syntactic read-\(k\) bound are also available in CSLib. The contribution here is the size and read-limit tradeoff for a shared forced probe, using this sparse quadratic in both the indexed graph and the pinned cover. The graph dynamics and sparse selector transfer have prior Lean proofs. Lean also checks the support-coloring inequality, treating each unused coordinate as a distinct private support. The trace partition, spectral estimate, and asymptotic bounds above are written proofs. [Lean support coloring](ReadKSupportColoring.lean) · [Axiom audit](read-k-support-coloring-audit.log) · [Bollig–Sauerhoff–Wegener](https://doi.org/10.1006/inco.2002.3174) · [Sauerhoff](https://eccc.weizmann.ac.il/report/1997/019/) · [CSLib read-k bounds](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/BranchingProgram/ReadK.html)
