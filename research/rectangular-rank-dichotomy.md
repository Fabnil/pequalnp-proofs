# A rank dichotomy for a fixed ordered alphabet

Fix \(2\le h<m\) and a finite alphabet \(A\) of nondecreasing rank-\(h\) maps on \(Q_m\). The input supplies a binary horizon and a full-letter OBDD with arbitrary clock-bit order, over \(A\cup\{\mathrm{id}\}\). One can also allow maps of smaller rank, whose occurrence is a direct interval query. Write \(aRb\) when \(b\circ a\) has rank \(h\). A relation is rectangular if \(aRc,dRc,dRb\) imply \(aRb\).

Testing whether the word has rank below \(h\) is in P when the restriction of \(R\) to each strongly connected component is rectangular. It is NP-complete whenever some component fails that condition, even with an LSB-first letter OBDD. For \(h=2\) the polynomial case gives uniform trajectory evaluation and both least and greatest coherent cuts. In the other case, evaluating the greatest cut on a supplied safe graph with a nonempty start set is NP-complete. The polynomial case includes a three-state family for which every cut has exponential OBDD size in every variable order.

## Adjacent letters and rectangular components

Remove the identity letters. If two successive rank-\(h\) letters have rank-\(h\) product, the map from the first letter's ordered outputs to the second letter's ordered kernel classes is an increasing bijection. It preserves the track ordinal. Hence a nonempty filtered word retains rank \(h\) exactly when all its successive pairs lie in \(R\). An incompatible pair can be certified by two original positions with no intervening nonidentity. Restricted OBDD reachability over a dyadic interval cover tests the gap in polynomial time.

In a rectangular component, two rows of \(R\) with a common neighbor have the same neighborhood. Thus the distinct nonempty row neighborhoods are disjoint. Use a type for each such neighborhood, assign it as the outgoing type of its rows and the incoming type of its columns. Give rows with no neighbors and columns with no predecessors distinct unused outgoing and incoming types. Then a pair is compatible precisely when the first letter's outgoing type equals the second letter's incoming type.

For a general interval, find the first nonidentity and then the next nonidentity in a different component, repeating until the interval ends. These are ordinary restricted-OBDD queries. A component entered again after a different component proves a violation, because a directed path in the component DAG never returns. Otherwise there are at most \(|A|\) runs. Check the boundary pairs directly and the interiors by the type test below.

## Checking type agreement by counting triples

In one run let \(s_0\) be the incoming type of its first letter. For type \(c\), give a letter weight

\[
w_c(a)=[\operatorname{out}(a)=c]-[\operatorname{in}(a)=c],
\qquad w_c(\mathrm{id})=0.
\]

For each nonidentity position \(t\) in the run define

\[
D_c(t)=\sum_{i<t} w_c(f_i),\qquad
\phi_c(t)= D_c(t)+[s_0=c]-[\operatorname{in}(f_t)=c],
\]

where the sum starts at the run boundary. Along a compatible path these differences vanish by telescoping. Conversely, subtract the equalities at consecutive active positions \(u,t\). Their prefix weights differ by \(w_c(f_u)\), so \([\operatorname{in}(f_t)=c]=[\operatorname{out}(f_u)=c]\) for all \(c\). This recovers the type agreement.

Check whether the sum of \(\phi_c(t)^2\) over all active \(t\) and all types is zero. Expanding the square gives weighted counts of at most three independently addressed letters, with order constraints such as \(i<t\) and \(j<t\). For a tuple of at most three addresses, run all OBDD copies in parallel, reading their bits at each numeric significance in the common original variable order. For each required comparison, store the highest-significance differing bit seen and its sign. This needs \(O(a)\) states for \(a\) clock bits. The product and its exact integer path counts are polynomial size. Dyadic covers restrict each address to the desired interval. The counts have \(O(a)\) bits, even when the word has exponential length. The same proof permits polynomially many chronological OBDD pieces with separate orders. For each tuple choose its pieces, use their fixed numerical order across pieces, and synchronize copies only within a piece.

At rank two, use the rank test on suffixes to binary search for the last place where a constant letter or incompatible pair begins. The selected step or pair has a singleton image. The remaining suffix preserves rank two, so its trajectory is read from the first kernel and last output using track ordinals, with identity handled directly. A wholly rank-two word uses the same first/last rule without a collapse. This evaluates every interval trajectory in polynomial time. Forward reachability from the starts and backward avoidance of the forbidden ends then give the two extremal cuts.

## A missing rectangle gives NP-completeness

In a nonrectangular component choose \(a,c,d,b\) with \(aRc,dRc,dRb\) and \(a\not Rb\). A compatible path from \(c\) to \(d\) supplies a nonempty word \(W\) starting at \(c\) and ending at \(d\). The entry, repeat and exit transitions show that \(aW^q b\) is compatible for every positive \(q\). The word \(ab\) drops rank. Choose a path with at least one edge from \(b\) to \(a\) and use its internal vertices as the connector. If \(a=b\), such a closed walk exists because a nonrectangular strongly connected component has at least two vertices.

For each assignment to a 3-CNF put \(a\) at its block entry. For each clause emit \(W\) if the clause fails and an identity pad otherwise. End the block at \(b\) and insert the connector. The whole word drops rank exactly when some assignment emits no \(W\), which is satisfiability. In high-to-low order put the assignment bits, two phase bits, the padded clause index and a constant-width microstep index. Phase 0 emits \(a\) at row and slot zero. Phase 1 emits the selected \(W\) or the pad. Phase 2 emits \(b\) and the connector in row zero. Other slots use identity. An LSB-first diagram reads the clause and microstep indices before the assignment and tests at most three declared input bits for the selected clause. The whole diagram is polynomial size. The adjacent-pair certificate gives the matching NP upper bound.

At \(h=2\), let \(c\in\{0,1\}\) be the output ordinal to which the bad pair \(a,b\) collapses both tracks. Choose the start so that the first \(a\) puts it on track \(c\), and forbid the opposite output ordinal of the fixed terminal letter. The start remains on track \(c\) at each nonidentity boundary and the graph is safe. Probe the opposite output of the first \(a\) immediately after it. A compatible pair preserves that track and a bad pair switches it to track \(c\), so the probe reaches an allowed state exactly when some assignment satisfies the formula. This gives NP-hardness for the greatest cut. For the upper bound every rank-one suffix has an allowed image because it contains a terminal image of a start. On the remaining suffixes the first/last rule gives the exact terminal state. Combining the NP rank-one test with this polynomial proxy gives an NP greatest-cut evaluator.

## Exponential OBDD cuts in the polynomial rank class

Take the three-state alphabet \(b=011,u=122,v=001\), with the three digits listing outputs on \(0,1,2\). Its compatibility classes match the two kernel cutoffs. The outgoing neighbors of \(b,v\) are \(\{b,u\}\), and the outgoing neighbor of \(u\) is \(\{v\}\). Thus it has a single rectangular component.

For every input \(x\), define the rows \(P_i(x)=[|x|=i\ \land\ x_i=1]\) for \(1\le i\le n\). At most one row is true. Begin the block with \(b\). In a first row scan emit \(u\) for a true row and identity elsewhere. Probe state 1, and then run the same scan with \(v\) in place of \(u\). If a row is true, the start trajectory moves from 0 to 1 at the probe and back to 0 afterwards. The high trajectory moves from 1 to 2 and back to 1. With no true row both tracks stay fixed. Thus complete blocks preserve the two endpoint tracks, and forbidding terminal 1 gives a safe graph with full rank two. For a positive input the probe is reached from the start. For a negative input its hypothetical state 1 reaches the forbidden terminal state. Every coherent cut reads the hidden weighted bit function at this projection.

Use \(\ell=\lceil\log_2(n+1)\rceil\) row bits and two phase bits below the input field. Phase 0 applies \(b\) at row zero. Phase 1 sets the marker, phase 2 clears it, and phase 3 is idle. All unused slots are identities. The horizon is \(2^{n+\ell+2}\) and the vertex address allows an extra terminal bit. The probe fixes phase 2, row zero and state 1, leaving each input bit once. The LSB-first letter OBDD reads the row and phase first. For a selected \(i\), it counts the Hamming weight and remembers \(x_i\) in a common order on the input bits. With \(O(n^2)\) nodes per row its total size is \(O(n^3)\).

Here is an all-orders lower bound for \(n\) divisible by eight. Let \(S\) be the first \(n/2\) variables in any target order. One of \([n/8,5n/8]\) and \([3n/8,7n/8]\) contains at least \(n/8\) indices of \(S\), since their union misses at most \(n/4\) indices. Write its lower end as \(w\), and take \(T\subseteq S\cap[w,w+n/2]\) of size \(n/8\). Each assignment to \(T\) admits an extension to \(S\) with weight exactly \(w\). For any two of these extensions choose an index \(i\in T\) where they differ. An assignment of weight \(i-w\) on the remaining variables makes the total weight equal to \(i\) in both cases, distinguishing the outputs \(x_i\). There are \(2^{n/8}\) distinct residual functions at that partition, so the conditioned OBDD needs at least \(2^{n/8}-2\) internal nodes. [Bryant on hidden weighted bit](https://www.cs.cmu.edu/~bryant/pubdir/ieeetc91.pdf)

Lean checks the prefix-balance equivalence, the test by sum of squares, rectangular equality of overlapping rows, the three-state type table, and the endpoint and forcing statements for the unique-marker construction. The synchronized counting algorithm, reduction and OBDD lower bound are in the text. [Finite proof](RectangularRankPath.lean)
