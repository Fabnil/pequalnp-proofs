# Shallow ordered cuts for guarded 2-CNF

Let \(X\) be \(a\) data bits and \(Y\) be \(p\) witness bits. A fixed verifier consists of guarded clauses. A binary clause \(u\lor v\) is required when its guard \(G(X)\) is true, where \(u,v\) are witness literals. Guarded units and empty clauses are allowed. The shared guard circuit has size \(s_X\), wire count \(w_X\) including one output tap per clause, and AND/OR depth \(d_X\). Gates have unbounded fan-in. Negations may be moved to the inputs by computing both polarities of every signal, doubling size and wires and preserving AND/OR depth.

Use the \(2p\) witness literals as vertices. Every binary clause supplies candidate arcs \(\bar u\to v\) and \(\bar v\to u\), both labelled by its guard. Treat repeated arcs as separate labelled occurrences when measuring the maximum out-degree \(\Delta\). A certificate gives a rank in \(\{0,\ldots,L\}\) to every literal, strictly increasing along every candidate arc. The certificate is checkable directly from the description. A topological sort and longest-path computation in the resulting directed acyclic graph can also find the smallest such \(L\). Units are kept separately as forced literals. The path bound concerns the binary-clause arcs.

Let \(P\) be the number of nonempty directed paths in this fixed template. There is a deterministic compiler producing a selector on feasible pins, the feasibility bit, the exact suffix predicate \(T(X,J)=[\exists Y\ge J,\ V(X,Y)]\), and one coherent cut on all binary time and state addresses. The shared circuit for these outputs has

\[
 O(s_X+P+(p+1)^2)
 \quad\text{gates},\qquad
 O(w_X+(L+1)P+(p+1)^3)
 \quad\text{wires},
\]

and AND/OR depth at most \(d_X+10\). The compiler runs in time polynomial in the description, the certificate and the output length. In particular, fixed \(\Delta\) and \(L=O(\log(p+1))\) give polynomial size, since \(P\le 2p\sum_{\ell=1}^L\Delta^\ell\). The statement also applies when this sum is polynomial by another estimate. A single circuit takes the binary layer address, including the pins. The earlier constraint-language result supplies a cut for each explicitly described layer. [Earlier constraint-language result](constraint-language-cuts.md)

## From active arcs to a witness

For each pair of literals \(u,v\), compute the reflexive reachability bit \(R(u,v)\) by an OR over paths of ANDs of their guards. Each nonempty path contributes one AND and its length in wires. This costs \(P+O((p+1)^2)\) gates and adds two layers. Every active arc has its contrapositive, so reachability satisfies \(R(u,v)\Rightarrow R(\bar v,\bar u)\). The active graph is acyclic. In particular opposite literals are in distinct classes of mutual reachability. These are the classical implication-graph facts for 2-SAT. [Aspvall, Plass and Tarjan](https://doi.org/10.1016/0020-0190%2879%2990002-4)

Fix an ordering of the \(2p\) literals and write \(B(v)=(R(u,v))_{u}\) for the predecessor vector of \(v\). If \(R(u,v)\), then \(B(u)\le B(v)\) coordinatewise and in lexicographic order. The vectors \(B(v)\) and \(B(\bar v)\) are distinct, since equality and reflexivity would give paths in both directions. Choose a literal \(v\) exactly when \(B(v)>B(\bar v)\) lexicographically. This chooses exactly one literal of each variable. A true literal \(u\) implying a false literal \(v\) would give

\[
 B(u)\le B(v)<B(\bar v)\le B(\bar u),
\]

contradicting the choice of \(u\). Thus the selection satisfies all active binary clauses. The \(p\) lexicographic comparisons use \(O((p+1)^2)\) gates, \(O((p+1)^3)\) wires and four layers. Compute equality for each pair of compared bits, then AND the appropriate strict comparison with equality of all earlier pairs, then OR over the first differing position. [Lean proof of the predecessor selection](PreorderWitness.lean)

Let \(U(u)\) say some active unit forces literal \(u\). The forward cone is \(D(v)=\bigvee_u[U(u)\land R(u,v)]\). Feasibility is equivalent to the absence of an active empty clause and of any pair \(D(v),D(\bar v)\) both true. Necessity follows by propagation of the units. For sufficiency keep the predecessor selection on unconstrained variables and give every cone literal its required value. A selected forced literal has all its consequences in the cone. If a free selected literal implied a false literal whose opposite is in the cone, the contrapositive would force the opposite of the free literal into the cone. On two free literals the predecessor selection preserves the implication. The resulting assignment satisfies every active clause. The cone and override have \(O((p+1)^2)\) gates and add at most six layers above the reachability outputs when computed alongside the comparisons. [Lean proof of the override](PreorderWitness.lean)

## Exact suffix and coherent cut

An admissible witness with \(Y\ge J\) either equals \(J\) or has a first differing bit \(i\) with \(J_i=0,Y_i=1\). For each \(i\le p\) impose the prefix units \(Y_j=J_j\) for \(j<i\) and the unit \(Y_i=1\). For the equality candidate impose \(Y_j=J_j\) for all \(j\). Reuse the original reachability table. With \(y_j\) the positive literal of bit \(j\), the candidate \(i\le p\) has cone

\[
 D_i(v)=D(v)\lor R(y_i,v)\lor
 \bigvee_{j<i}\big[(J_j\land R(y_j,v))\lor(\neg J_j\land R(\bar y_j,v))\big].
\]

The equality candidate has the same formula with all \(j\) present and \(R(y_i,v)\) omitted. Share each of the two conjunctions for a pair \(j,v\) across all candidates. The candidate-specific ORs then cost \(O((p+1)^2)\) gates and \(O((p+1)^3)\) wires. The prefix cones use an AND and an OR above reachability. Compute \(D(v)\) and the candidate ORs at the same depth by feeding the unit-to-\(v\) conjunctions directly into each candidate OR. For each candidate, compute all opposite-literal collisions in parallel and OR those bits with the active empty-clause signal and, for a first-difference candidate, \(J_i\). OR together the negations of these rejection bits. This gives exact \(T(X,J)\) in at most five layers above reachability. The original feasibility bit is the same cone test with no comparison units. When \(p=0\), the empty assignment is the only candidate and feasibility tests only the empty-clause guards.

For \(K=2^p\), use the four-state schedule padded to \(8K\) transitions per pin word. The entry transition is at offset \(K-1\), the first scan is at \(K,\ldots,2K-1\), expose is at \(2K\), the clear scan is at \(4K,\ldots,5K-1\), and the exit transition is at \(6K-1\). All other transitions are identities. A layer address consists of the leading terminal bit \(e\), the \(a\) pins, three phase bits \(\mathrm{tag}\), and \(p\) low bits \(J\). A cut also reads the two state bits \(q_0,q_1\), with \(q_1\) high. Use the label

\[
 \neg q_1\land\big(\neg q_0\lor e\lor[\mathrm{tag}\in\{0,6,7\}]
 \lor([\mathrm{tag}\in\{1,2,3\}]\land\mathrm{feasible}(X))
 \lor([\mathrm{tag}=4]\land T(X,J))\big).
\]

At the terminal address both low states are included. In the clear scan a drop at state 1 requires a witness at that position, because removing that position changes the exact suffix predicate. The clear transition then sends state 1 to state 0. At all other positions the fixed masks maintain coherence. This is the existing suffix-cut construction with its suffix and feasibility wires supplied by the new compiler. It uses \(a+p+6\) ports and constant gate overhead. [Padded binary address and cut verification](symbolic-witness-frontier.md) · [Finite suffix cut](OrderedTailCut.lean)

## Why directed path length matters

Use two positive witness literals \(Y_{i,0},Y_{i,1}\) at each layer \(i=0,\ldots,n\). Under pin bit \(x_i\), impose the two implications

\[
 Y_{i-1,b}\ \Longrightarrow\ Y_{i,b\oplus x_i},\qquad b\in\{0,1\}.
\]

Identity and swap each have two candidate arcs, with guards \(\neg x_i\) and \(x_i\). Add the units \(Y_{0,0}\) and \(\neg Y_{n,1}\). The positive arcs run forward and their negative contrapositives run backward. The fixed template is acyclic, has maximum out-degree two, and can be ranked with at most four literals at each of \(n+1\) levels by reversing the level numbers on the negative arcs. The longest path has length \(n\). A witness exists exactly when the parity of \(x_1,\ldots,x_n\) is even. Odd parity propagates \(Y_{0,0}\) to \(Y_{n,1}\). On even parity, marking exactly the positive literals on the routed path from \(Y_{0,0}\) satisfies all the implications and the two units.

Every coherent cut returns feasibility at \(e=0\), \(\mathrm{tag}=4\), \(J=0\), \(q_1q_0=01\). This substitution fixes ports and adds no AND/OR depth. A depth-\(d\) cut for this family therefore needs \(\exp(\Omega_d(n^{1/(d-1)}))\) gates for every fixed \(d\ge 2\). The verifier has \(2(n+1)\) witness bits and a linear number of clauses, each of width at most three after writing the input guard as a clause literal. Thus out-degree and layer width alone allow hard cuts even though each active routing step is trivial. [Forced clear start](OrderedWitnessCut.lean) · [Håstad's parity lower bound](https://johanhastad.se/largesmalldepth.pdf)

The small-path compiler can apply to high-width templates. For example, orient all edges of an open square grid from its black to its white side, impose \(y_b\Rightarrow y_w\) on an edge under a private pin, and give black positive units and white negative units independent guards. The binary template has \(\Delta=4,L=1\) and the residual primal graph is the grid. The grid treewidth and the lower bound relating it to the width of branch satisfaction-pattern tables apply to this fixed residual clause graph before substituting pins. The new compilation criterion uses the direction of implications. [Residual grid width proof](signed-graph-witness-cuts.md)

## Parallel readout for majority-closed fibers

Suppose each nonempty feasible witness set \(S_X\) is closed under coordinatewise majority of three witnesses. For an arbitrary verifier of such a family, form a single new ordered graph with two literal tags in the pin address. A tagged witness must satisfy \(V(X,Y)\), literal \(u\), and \(\bar v\). The forced clear-start labels at \(J=0\), obtained in parallel for all ordered pairs of literals, give the negations of the semantic implications \(u\Rightarrow v\) on \(S_X\). This relation is reflexive, transitive and closed under contraposition. Opposite literals are never mutually implied when \(S_X\ne\varnothing\). Apply the same predecessor selection to obtain a word satisfying every entailed unary and binary clause.

Such a word belongs to \(S_X\). All its two-coordinate restrictions occur in \(S_X\), since every absent pair would give an entailed clause violated by the word. Unary restrictions occur for the same reason. Induct on the size of a coordinate subset. For at least three coordinates, choose witnesses matching the word on the subset with one of three distinct coordinates omitted. Their majority matches on the full subset. This proves the claimed membership and is the majority closure characterization of bijunctive relations. [Schaefer](https://doi.org/10.1145/800133.804350)

The readout uses \(4p^2\) parallel copies of the same tagged cut circuit. It adds three AND/OR layers, \(O((p+1)^2)\) gates and \(O((p+1)^3)\) wires. For the depth bound, let \(E(u)\) be the existence of a witness with \(u\) true, available from the pair \((u,\bar u)\). The bits saying \(u\Rightarrow v\) and \(u\Rightarrow\bar v\) are equal exactly if both are zero or \(E(u)=0\). Write equality as the conjunction of the two OR terms \((\neg E(u)\lor\neg[u\Rightarrow v])\) and \((\neg E(u)\lor\neg[u\Rightarrow\bar v])\), absorbing the conjunction into each first-difference term of the lexicographic comparator. This counts depth above the supplied cut. A width-two residual representation immediately implies the majority hypothesis. The path-template compiler is available when the specified guarded clauses and their rank certificate are supplied.

## Isolation for arbitrary fibers

An augmented graph can also give parallel extraction without majority closure. For \(p\ge1\), add pins for an affine binary hash matrix \(A\), its offset \(b\), the enabled prefix length of its rows, and a witness-coordinate index \(i\). Put a leading bit \(s=Y_i\) and unique Tseitin auxiliaries for the hash and lookup into the scanned witness. Each hash-isolated original witness then has exactly one augmented witness in every valid coordinate block. At the clear midpoint \(J=10\cdots0\) in the enlarged witness width, any coherent cut returns \(Y_i\) in that block. The same hash is applied to the original \(Y\) in every block. For a pinned 3-CNF verifier the augmentation uses \(O((p+1)^2)\) new clauses and variables using XOR and multiplexer gate definitions. Tags and seed bits are data ports, so the extraction queries need only constants or raw input wires at those ports.

One random \((p+1)\times p\) affine hash and all positive row-prefix lengths isolate some witness of each fixed nonempty fiber with probability at least \(1/8\). If its cardinality is \(m\), the prefix of length \(\lceil\log_2m\rceil+1\) has expected surviving count between \(1/4\) and \(1/2\). Pairwise independence gives singleton probability at least \((m/2^r)(1-(m-1)/2^r)\) for that prefix length \(r\). With \(R\) trials, use \(R(p+1)p\) cut copies. For each candidate verify the recovered \(Y\) with \(V\), and select the first passing candidate. For cut size and depth \(g,d\), verifier size and depth \(s_V,d_V\), the selector uses \(O(R(p+1)(pg+s_V+p+1))\) gates and depth at most \(d+d_V+2\). The last two layers AND each candidate bit with its verification and rejection of all earlier candidates, then OR over candidates. The randomized extraction has failure at most \((7/8)^R\) on each feasible pin word. A union bound gives a fixed advice bank with \(R=O(a+1)\) working for all pin words of a fixed verifier. This is a parallel search-to-decision reduction using hash restrictions, with additional depth and address bookkeeping for the ordered cut. [Valiant and Vazirani](https://ics.uci.edu/~vazirani/ValVaz.pdf) · [Ben-David, Chor, Goldreich and Luby](https://www.wisdom.weizmann.ac.il/~oded/PSX/aver.pdf)

The augmented graph is essential to this general argument. In the original graph, choose the canonical cut for an unknown singleton witness. Every informative cut query is the ordered threshold \([J\le Y]\) in the clear column. A batch of \(q\) fixed queries splits the witness universe into at most \(q+1\) intervals. A decoder allowed \(r\) direct equality checks to the witness relation after the batch can succeed on at most \(r+1\) witnesses per interval. Its success on a uniform witness is at most \((q+1)(r+1)/2^p\), also after averaging over random coins. The adversary is a black-box verifier with the source description hidden. This bound excludes general one-batch extraction from the original order by polynomially many such queries. A deterministic hash bank that isolates every nonempty subset of the witness universe would itself need \(2^p\) filters. Repeatedly remove the sole element isolated by a used filter. That filter has empty intersection with all later sets, so all steps in the removal sequence need distinct filters.

Lean verifies the abstract predecessor selection and the forced-literal override. The guarded path compiler, its circuit counts, the exact suffix construction, the parity example and the two readouts above are given as gate-list proofs.
