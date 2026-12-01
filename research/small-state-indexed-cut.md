# Indexed cuts with constant state width

For safe succinct layered graphs whose state has three bits and whose edges are permutations, a single polynomial bound on indexed cut size in the graph description size is equivalent to $\mathrm{PSPACE}\subseteq\mathrm{P/poly}$. A polynomial-time compiler for these cuts exists exactly when $\mathrm{P}=\mathrm{PSPACE}$. With one state bit and permutation edges, the two characterizations become $\oplus\mathrm{P}\subseteq\mathrm{P/poly}$ and $\mathrm{P}=\oplus\mathrm{P}$. The hard families in both cases use complementary single-bit endpoint predicates and an identity total permutation. Each individual layer has a constant-size cut circuit.

## Forcing all labels

Write $\pi_t$ for the permutation from layer 0 to layer $t$. A graph with $\pi_L=1$, start predicate $A$, and forbidden finish predicate $B=\neg A$ is safe. Its unique coherent cut is

$$
  c(t,q)= A(\pi_t^{-1}(q)).
$$

The trajectory through $(t,q)$ starts and ends at $\pi_t^{-1}(q)$. If this state satisfies $A$, start acceptance propagates to $(t,q)$. Otherwise its finish is forbidden, and accepting $(t,q)$ would force acceptance there. The displayed labels propagate with equality along each edge.

Use binary indices for $0\le t\le L$, with enough bits to include $L$ itself. The graph description includes an edge circuit on the index and the two states, its input arities, the endpoint circuits, and binary $L$. An indexed cut uses one circuit on $(t,q)$. Out-of-range tuples may be assigned any value.

## Three bits

Fix a language $H\in\mathrm{PSPACE}$. By alternating polynomial time equals polynomial space, choose a fixed alternating decider for $H$ with binary branching and polynomial time bound $d=d(n)$ on $n$-bit inputs. Pad each halt to exactly depth $d$ by duplicating its terminal value. The resulting complete binary tree for input $x$ has an AND at each universal node, an OR at each existential node, and Boolean values at the leaves. Given $x$ and a prefix of branch choices, the node type or leaf bit is computable in polynomial time by simulating just that branch. [Chandra, Kozen and Stockmeyer, *Alternation*](https://doi.org/10.1145/322234.322243)

Use permutations of $\{0,1,2,3,4\}$, extended by fixing the other three states in $\{0,\ldots,7\}$. The Barrington commutator construction gives two five-cycles whose commutator is a five-cycle. Since all five-cycles are conjugate in $S_5$, for every target five-cycle $\alpha$ we can fix a pair $\beta,\gamma$ with $\beta\gamma\beta^{-1}\gamma^{-1}=\alpha$. This is a constant lookup table. Permutation products here act right to left, and a word of steps acts in chronological order. [Barrington, Theorem 1 and Lemma 3](https://people.cs.umass.edu/~barring/publications/bwbp.pdf)

For any node of remaining depth $r$, any choice of its value or its complement, and any target five-cycle $\alpha$, define a word of $8^r$ permutations whose effect is $\alpha$ if the requested value holds and identity otherwise. At a leaf test the requested bit and use $\alpha$ or identity. At an internal node, apply De Morgan's laws to express the requested value as AND or OR of the two child values with the appropriate signs. Divide the word into eight slots of equal length $8^{r-1}$.

- For AND, with $\beta\gamma\beta^{-1}\gamma^{-1}=\alpha$, put the child words for $(1,\gamma^{-1}),(0,\beta^{-1}),(1,\gamma),(0,\beta)$ into the first four slots in that order. Pad the other slots with identity. If both requested child bits are true the resulting product is $\alpha$. If either is false the remaining factors cancel.
- For OR, build the AND of the complemented child bits with target $\alpha^{-1}$ in the first four slots. Put one copy of $\alpha$ in the first position of the fifth slot and identities in all remaining positions. The product is identity when both requested child bits are false and $\alpha$ otherwise.

A random-access decoder reads a length-$3r$ index in base eight. At each recursion level its next digit either names one child slot, in which case it updates the target cycle, the requested sign, and the branch prefix, or it names a slot with a directly specified constant permutation. The decoder never expands the word. It takes polynomial time in $n$, including the simulation along the chosen branch, so its circuit has polynomial size and is constructible in polynomial time from $1^n$.

Fix $\alpha=(0\;1\;2\;3\;4)$ at the root and let $W_x$ be the resulting word for the uncomplemented root value. Its length is $M=8^d$ for every $x\in\{0,1\}^n$. Use a single graph $G_n$ consisting of the blocks $W_x$ followed by their reverse inverses, in lexicographic order of $x$. Block $x$ has length $2M$ and net effect identity on all eight states. Thus $L=2^{n+1}M$. For an edge index $i<L$, its binary form consists of $x$, one half-block bit, and $3d$ low bits. In the first half the edge is the decoded permutation from $W_x$. In the second half it is the inverse of the entry at the complemented low-bit index. The state transition just checks whether its second state is the image of the first under this permutation.

Take $A(q)$ to be the high bit of the three-bit state, and take $B=\neg A$. At the middle of block $x$, all preceding blocks have already canceled. The prefix permutation is $\alpha$ if $x\in H$ and identity otherwise. Since $\alpha(4)=0$, $A(4)=1$, and $A(0)=0$, the forced readout is

$$
 c\big((2\,\mathrm{value}(x)+1)M,\,0\big)=1[x\in H].
$$

In the common layer-index arity that includes $L$, this readout uses one leading zero, the input bits $x$, one 1, and $3d$ trailing zeros. All three state bits are fixed to zero. Wiring an indexed cut on $G_n$ to this slice costs at most two shared constant gates. A single $\mathrm{PSPACE}$-complete language, such as true quantified Boolean formulas, suffices for the lower implications. The construction also works separately for each $H\in\mathrm{PSPACE}$. [Stockmeyer and Meyer, *Word Problems Requiring Exponential Time*, Theorems 4.2–4.3](https://people.csail.mit.edu/meyer/meyer-stockmeyer-word-probs.pdf)

One can require each layer to apply a single elementary reversible gate or the identity. A signed Toffoli transposes the two endpoints of any chosen edge of the three-bit cube. Edge transpositions of a connected graph generate all permutations of its vertices. Express each of the finitely many instructions by a fixed gate word, implement any negative controls with surrounding NOT gates, and pad all these words to the same constant power-of-two length. The step decoder gains only a constant number of low index bits, and the readout and block cancellation are unchanged after scaling the indices.

## One bit

Every permutation on one bit is $b\mapsto b\oplus F(i)$ for a given step $i$. For arbitrary start predicate $A$, let $P_t=\bigoplus_{i<t}F(i)$. Exact prefix reachability is $A(b\oplus P_t)$, so it is a coherent cut on every safe input graph of this type. For graphs specified by an edge predicate, use $F(i)=E(i,0,1)$ on the permutation promise. On valid indices the cut language is in $\oplus\mathrm{P}$. Its bit is $A(b)\oplus[(A(0)\oplus A(1))P_t]$. A polynomial-time verifier has one distinguished possible witness for $A(b)$ and one possible witness for each $i<t$ with $F(i)=1$ when $A(0)\ne A(1)$. This description defines a total $\oplus\mathrm{P}$ language by the same formula even outside the permutation promise.

Conversely let $H\in\oplus\mathrm{P}$ have a polynomial-time verifier $V(x,y)$ with witness length $p(n)$. Use $M=2^{p(n)}$. In the first half of block $x$, toggle the state by $V(x,y)$, in binary order of $y$. Repeat the same sequence in the second half. The two halves give identical XOR sums and hence cancel globally. An edge circuit reads $x$ from the high bits and $y$ from the low bits, so the family is uniformly constructible in polynomial time. Set $A(b)=b$, $B(b)=\neg b$. At the middle of block $x$, the cut at state 0 is $\bigoplus_y V(x,y)=1[x\in H]$. Its layer-index wiring and two-constant cost are the same as above with $p(n)$ low bits.

## Size and uniformity

For each width, consider the single language of tuples $(G,t,q)$ giving canonical prefix reachability. At three bits a polynomial-space decider can carry the current reachable subset of eight states, the binary counter, and the graph description and its edge-evaluation workspace. At one bit use the parity verifier above. Thus the corresponding class inclusion in $\mathrm{P/poly}$ gives a universal polynomial cut bound by specializing the circuits for the tuple language to each fixed $G$. The tuple length is polynomial in the graph description size, including its input arities and the binary horizon.

In the uniform case, equality of the corresponding class with $\mathrm{P}$ lets one compile the tuple decider to circuits in polynomial time and hardwire $G$. Conversely, given a polynomial-time cut compiler on safe graph descriptions, generate $G_n$, run the compiler, and evaluate the displayed slice. This decides each $H$ in polynomial time, since the entire family consists of safe graphs, with $G_n$ depending only on $n$. The nonuniform converse takes the small circuit for $G_n$ and uses the same slice.

At each fixed layer the cut is a Boolean function of at most three bits. A budget that charges only the largest individual layer circuit is therefore bounded by an absolute constant on these families. The variable input in the indexed readout is supplied by the layer number, and a single circuit must compute the corresponding label across all blocks.
