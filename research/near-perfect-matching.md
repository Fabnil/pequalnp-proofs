# Hall tests with few excess edges

Let \(G\) be a bipartite graph on two sides \(L,R\), each of size \(v\), with at most \(v+W\) edges. For \(A\subseteq L\), its Hall test is \(|N(A)|\geq |A|\). Consider recognizers that first test for isolated vertices and then conjoin the Hall tests for a fixed list \(\mathcal H\) of row sets. The list depends on \(v,W\). Each test is a monotone Boolean function of the edge bits.

## A short certificate for a failed Hall test

Suppose \(G\) has no isolated vertices and fails Hall's condition. Pick a cardinality-minimal deficient row set \(S\), and put \(s=|S|\). Minimality implies \(|N(S)|=s-1\), since removing any row leaves a set whose neighborhood has size at least \(s-1\). Every column in \(N(S)\) has at least two neighbors in \(S\). If a column had a unique neighbor \(u\) in \(S\), removing \(u\) would preserve deficiency.

Consequently the edges from \(S\) number at least \(2(s-1)\), and the surplus \(\sum_{i\in S}(\deg(i)-1)\) is at least \(s-2\). The total row surplus is at most \(W\). Let \(T\) be the degree-at-least-two rows outside \(S\). Their surplus is at least \(|T|\), so
\[
|S|+|T|\leq W+2.
\]
Every row set \(A\) containing \(S\) and disjoint from \(T\) fails Hall. Indeed, each added row has degree one and contributes at most one new neighbor, so \(|N(A)|\leq |N(S)|+|A\setminus S|<|A|\).

There are at least two rows in \(S\) because every row has a neighbor. The set \(T\) is nonempty because the \(v-s+1\) columns outside \(N(S)\) must receive edges from the \(v-s\) rows outside \(S\). Thus it suffices that \(\mathcal H\) realize every disjoint pair \((S,T)\) with \(|S|\geq2,\ |T|\geq1,\ |S|+|T|\leq W+2\), by containing some \(A\) with \(S\subseteq A\subseteq L\setminus T\).

Write \(k=\min(v,W+2)\). The universal family from L-lib-7719 realizes all Boolean membership patterns on up to \(k\) specified rows with at most \((2v+1)2^k\) tests. With the monotone Hall-test compiler in that proof this gives a circuit of size at most \(4(v+1)^3\,2^k\), valid on all inputs with at most \(v+W\) edges. The original construction used \(k=\min(v,3W)\). The combinatorial support proof and the circuit theorem are in [NearPerfectMatching.lean](NearPerfectMatching.lean). The Hall-test compiler is adapted from [L-lib-7719](https://github.com/open-goat/pequalnp-proofs/pull/155954).

## Which patterns every fixed list must realize

In fact every disjoint pair of the specified sizes is necessary for this model. Fix such a pair \(S,T\), with \(s=|S|\) and \(t=|T|\). Build three mutually disjoint parts.

- The rows of \(S\) are vertices of a path on \(s\) vertices. Create one column for each path edge and join it to both endpoint rows. The full row set \(S\) has deficiency one. For any proper row subset, root the path at a row outside the subset. Assign each selected row the edge leading toward the root. These edges are distinct, so a proper subset satisfies Hall.
- The rows of \(T\) are the edges of a path on \(t+1\) vertices, with the vertices as columns. Join each row to its two endpoint columns. A nonempty subset of rows forms a forest with at least one more incident vertex than selected edge. Each nonempty subset has strict Hall surplus.
- Pair each other row with a private column.

There are \(v\) columns. Every vertex has positive degree. The graph has \(v+s+t-2\leq v+W\) edges. The signed deficiency \(|A|-|N(A)|\) of a row set is the sum of the signed deficiencies in the three parts. It is positive exactly when the row set contains all of \(S\) and none of \(T\). A fixed-list recognizer therefore needs a cut realizing \((S,T)\), giving the converse to the preceding sufficient condition.

When \(W\geq1\) and \(v\geq W+2\), fix a core \(K\subseteq L\) with \(|K|=W+2\). Take one graph for each subset \(S\subseteq K\) with \(2\leq |S|\leq W+1\), using \(T=K\setminus S\). A cut detecting deficiency in the associated graph must have trace \(S\) on \(K\), so it cannot serve two such graphs. Thus any fixed list of Hall tests needs at least
\[
2^{W+2}-W-4
\]
distinct cuts. This gives the sharp exponential rate in \(W\) for the fixed-list representation. The path lower bound is proved in this note.
