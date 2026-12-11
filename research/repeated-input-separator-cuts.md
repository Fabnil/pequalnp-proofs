# Linear treewidth for coherent cuts with repeated input nodes

Fix a positive integer \(r\). There is a uniformly constructible family of safe four-state ordered words whose transition decoder has \(O_r(n)\) monomials over \(\mathbb F_2\), on \(n+O(1)\) raw address bits. For the rank-two family the decoder is jointly cubic. A rank-one family has joint degree at most four. Each has one allowed start and one taboo terminal.

Consider a Boolean circuit, of any depth, predicting any coherent cut of one of these graphs. Count every physical input node in the undirected wiring graph. Up to \(r\) separate input nodes may carry the same raw pin bit, and each node may have unrestricted fan-out. The gate basis may include arbitrary bounded-fan-in functions, unbounded AND and OR, and weighted MOD gates with moduli in a fixed finite set. If the circuit's error on uniform nonterminal layer–state addresses is at most \(1/128\), its wiring graph has treewidth \(\Omega_r(n)\). Its size is consequently \(\Omega_r(n^2)\) when that graph is planar. The same error threshold works on all legal layer–state addresses, or on a full raw address cube with one terminal indicator and any extension of the cut to unused codes.

The bound counts input occurrences instead of identifying equal labels before measuring treewidth. This matters for planar circuits and formulas. There is a linear-size formula for the underlying pin function with a larger constant occurrence bound and treewidth one.

## The pin function

Take \(n=2^{2d}\) for positive integers \(d\). The [explicit Margulis–Gabber–Galil family](expander-shift-cut-read-once.md#a-sparse-quadratic-with-large-rank-across-each-balanced-cut) provides a symmetric nonnegative integer adjacency matrix \(A\) with row sum \(8\) and second eigenvalue at most \(5\sqrt2\). Its eigenvalues are bounded below by \(-8\) by the row-sum norm bound. Choose a positive integer \(j=j(r)\) with \(((8+5\sqrt2)/16)^j\le1/(8r)\). Set \(D=16^j\) and \(W=(A+8I)^j\). View \(W\) as counting directed adjacency slots, with the two directions counted separately. It has row sum \(D\) and nontrivial eigenvalues at most \(D/(8r)\). Let \(E\) contain every distinct unordered pair of *different* vertices with positive entry in \(W\). This simple graph has maximum degree at most \(D\). It is explicit, since all walks of length \(j\) can be enumerated in \(O(D)\) slots per vertex.

The pin function is
\[
H(x)=\sum_{\{u,v\}\in E}(1+x_u)(1+x_v)\pmod2 .
\]
In particular \(H(1^n)=0\). It is nonconstant, as witnessed by setting the complemented bits to the endpoints of one edge. The complementing of inputs is only to make the last clock block negative. The communication argument uses the same adjacency form for complemented and uncomplemented inputs.

## A separator with bounded input occurrences

Let \(w\) be the circuit treewidth after fixing all non-pin address bits. Keeping the physical input nodes with fixed values and their wires is permitted. Mark each physical node carrying a pin bit by weight one, and add one isolated occurrence if a bit has no input node. The total weight is at most \(rn\). Set \(\delta=1/(8r)\). Every induced subgraph of treewidth at most \(w\) has a bag of size at most \(w+1\) whose removal leaves each component with at most half the original weight. Assign each vertex weight to one bag containing it, find a weighted centroid of the decomposition tree, and use connectivity of the bags of each vertex to transfer its balance to the graph.

Recursively separate just the components with more than \(\delta n\) input nodes. At most \(r/\delta\) components at any given depth need further separation, and depth \(\lceil\log_2(r/\delta)\rceil+1\) suffices. This gives a removed set \(S\) of at most \(C_r(w+1)\) vertices. Each remaining connected component has at most \(\delta n\) input occurrences. If \(|S|\ge n/8\), the treewidth lower bound already follows. Otherwise set aside every pin variable with at least one occurrence in \(S\), at most \(|S|\) variables.

For each remaining component \(C\), let \(U_C\) be the set of non-set-aside variables with a node in that component. Then \(|U_C|\le\delta n\) and \(\sum_C |U_C|\le rn\). By decomposing \(\mathbf1_U\) into its constant and orthogonal parts,
\[
\mathbf1_U^{\mathsf T} W\mathbf1_U
\le D |U|(|U|/n+1/(8r)).
\]
Thus at most \(Dn/4\) adjacency slots have both endpoints in some \(U_C\), using a union bound over components. At most \(2D|S|<Dn/4\) slots touch a set-aside vertex of the host. At least \(Dn/2\) slots remain whose endpoints have disjoint sets of occurrence components.

Color each component independently with an Alice or Bob bit. For a remaining ordered pair \((u,v)\), the event that all copies of \(u\) are on Alice's side and all copies of \(v\) on Bob's side has probability at least \(2^{-2r}\). Therefore some coloring has at least \(Dn2^{-2r-1}\) such oriented slots. The multiplicity of any ordered pair is at most \(D\), so there are at least \(n2^{-2r-1}\) distinct crossing edges between the two exclusively owned variable sets. The crossing graph has maximum degree \(D\). Greedily keep a crossing edge and discard every edge incident to either endpoint's opposite-side neighbors. At most \(2D^2\) edges are discarded per step, giving an induced crossing matching of \(\ell=\Omega_r(n)\) pairs.

The component coloring and matching depend on the circuit graph, not on the values of its inputs. Fix all pin variables outside these pairs to a choice for which the conditional error on the remaining \(2\ell\) independent uniform bits is at most the original pin error. Such a choice exists by averaging. Every live variable now occurs exclusively on one side. Edges within each side and edges meeting fixed vertices only change one-sided phases and a constant. The target sign on the live rectangle is therefore the Walsh–Hadamard matrix of order \(2^\ell\), up to row and column signs.

## Communication across the removed set

Both parties know the values of fixed input nodes. Evaluate separator gates in the circuit's topological order, making each such output known to both parties. On each side, a predecessor outside \(S\) can be evaluated using only that side's inputs and the earlier separator outputs. For a bounded-fan-in separator gate, one party sends its missing predecessor bits and the recipient returns the output bit. For an AND or OR gate send one partial result. For a MOD gate send the weighted partial residue. This costs a constant \(b_0\) bits per separator gate for the stated basis, including its returned bit, regardless of its fan-out or depth. Send the final output if needed. The resulting deterministic two-party protocol uses at most \(b=b_0|S|+1\) bits.

For a rectangle \(R=U\times V\) the absolute expectation of the target sign times \(1_R\), with both live inputs uniform, is at most \(2^{-\ell/2}\sqrt{\Pr[R]}\). This follows by applying the operator norm \(2^{\ell/2}\) of the unnormalized Walsh–Hadamard matrix to the two indicator vectors. One-sided signs are diagonal orthogonal matrices and preserve that norm. The at most \(2^b\) transcript rectangles partition the inputs and each has a constant output sign. By Cauchy–Schwarz their contribution to total correlation has magnitude at most \(2^{(b-\ell)/2}\). With conditional error at most \(\epsilon<1/2\) this yields
\[
b\ge\ell+2\log_2(1-2\epsilon).
\]
For any fixed \(\epsilon<1/2\) and fixed \(r,b_0\), it follows that \(w=\Omega_r(n)\). The planar size lower bound follows from the planar separator theorem: recursively decompose planar subgraphs of size at most two thirds of the parent size and put the removed separator in all descendant bags. The sum of separator sizes on a branch is \(O(\sqrt{s})\) for a planar graph of size \(s\). Thus its treewidth is \(O(\sqrt{s})\). [Lipton and Tarjan](https://www.cs.princeton.edu/courses/archive/fall06/cos528/handouts/appplanar.pdf)

Keeping the constants in the coloring proof gives \(w+1\ge n\,2^{-O(r)}/b_0\) up to the correlation inequality's additive constant. In this expression \(j=O(\log(r+1))\), so \(D\) and \(C_r\) are polynomial in \(r\). In particular one can let \(r=\lfloor\log_2\log_2 n\rfloor\), giving a single explicit family with treewidth at least \(n/(\log n)^{O(1)}\) for this growing occurrence allowance. The transition description remains of length \(n(\log n)^{O(1)}\).

## An allowance on total input occurrences

For a bound of \(rn\) total physical pin nodes, use the host constructed with parameter \(R=16r\). After including isolated representatives, the total is at most \(2rn\). Set aside all variables with more than \(R\) occurrences, at most \(n/8\) variables. Use \(\delta=1/(8R)\) for the separator, whose size is bounded by a polynomial in \(r\) times \(w+1\). If the separator has at least \(n/16\) vertices, it already gives the claimed width bound. Otherwise the heavy variables and variables touching the separator together remove at most \(3Dn/8\) adjacency slots. Co-location again costs at most \(Dn/4\), since every component has at most \(\delta n\) occurrences and the total weight is at most \(Rn\). The coloring probability \(2^{-2R}\) holds for all surviving endpoints. The rest of the proof therefore gives the same \(n\,2^{-O(r)}\) treewidth bound for a fixed gate basis and fixed error.

Taking \(r=\lfloor a\log_2 n\rfloor\) for a sufficiently small positive constant \(a\) gives a family requiring \(\Omega(n\log n)\) planar circuit size even with unrestricted duplication of inputs. A circuit exceeding the total occurrence allowance already has this size. A circuit below it must have treewidth at least \(n^{3/4}\) for sufficiently large \(n\), which in the planar case gives a larger size bound. The pin and transition descriptions stay within \(n(\log n)^{O(1)}\) bits.

## Dense forced probes

In order \(0,1,2,3\) use the following ordered letter table within each pin block. Enumerate the pin vectors \(x\) in numerical order, with the phase bit \(\rho\) immediately below the pin field.
\[
\begin{array}{c|cc}
 &\rho=0&\rho=1\\\hline
H(x)=0&(0,2,2,3)&(0,1,1,3)\\
H(x)=1&(1,2,3,3)&(0,0,1,2)
\end{array}
\]
For raw state bits \((u,v)\) with \(u\) the high bit, its two rows over \(\mathbb F_2\) are
\[
u+v+uv+\rho(u+v),\qquad uv+\rho(u+v)+(1+\rho+v)H(x).
\]
Direct substitution gives the table. These rows have degree at most three. There are \(T=2^{n+1}\) transitions, and \(O_r(n)\) decoder monomials with an \(O_r(n\log(n+2))\)-bit indexed description.

Every complete block fixes zero and one. With start zero and taboo one, this makes the graph safe. Query state one at phase one of each block. When \(H(x)=1\), the start trajectory enters this state from zero on the first letter. When \(H(x)=0\), the phase-one letter fixes state one, and all future complete blocks fix it too, forcing the probe to zero. Hence the probe value of every coherent cut is \(H(x)\).

The positive complete block sends all states to at most two, and both complete blocks preserve that range. The last block is negative and sends this range to \(\{0,1\}\). There is an earlier positive block since \(H\) is nonconstant. This proves full rank two. To get full rank one, append a leading raw clock bit \(z\), multiply both decoder rows by \(z\), and take the whole \(z=0\) half as preparation. Every letter there is constant zero. The \(z=1\) half is unchanged. The decoder now has degree at most four, with the same size order. The earlier [modular readout construction](dense-modular-cut-probes.md) used the same four ordered updates with a different pin function and field.

The probes have mass \(1/8\) and \(1/16\) respectively among nonterminal addresses. Including the terminal multiplies the mass by \(T/(T+1)\) at the corresponding horizon. Encoding the terminal with a separate indicator and including unused codes in a full raw cube halves the nonterminal mass. In all cases mass at least \(1/32\) and error at most \(1/128\) give conditional probe error at most \(1/4\). Each pin bit occurs once as a free coordinate of the address restriction. In the predicting circuit this restriction only fixes constants, so its treewidth and number of physical occurrences per live bit cannot increase.

## Scope and verification

Bounded-fanin planar circuit lower bounds from separators are classical. Turán gives an expander example for exact planar circuits and discusses different bounds when input occurrences are repeated. The result here uses an occurrence-dependent host and partitions components after controlling the number of host edges with co-located copies. This gives a treewidth bound for arbitrary depth, constant error and the stated modular gate basis, then transfers it to dense forced probes. [Turán, *On the Complexity of Planar Boolean Circuits*](https://www.academia.edu/76281693/On_the_complexity_of_planar_Boolean_circuits)

Lean checks the number of colorings with disjoint prescribed component colors and the averaging step that produces one coloring satisfying the claimed fraction of slots. Indexing the slots separately permits repeated pairs. Lean also checks the finite ordered transition identities, including the full rank-two image constraint. The weighted separator, spectral and communication arguments are written proofs. [Lean colors](SeparatorColorings.lean) · [Audit](separator-colorings-audit.log) · [Lean transitions](DenseTwoPhaseCut.lean) · [Audit](dense-two-phase-cut-audit.log)
