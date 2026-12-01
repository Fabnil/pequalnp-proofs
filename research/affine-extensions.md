# Sparse affine checks and frozen branches

## Minimum support with two occurrences

Count a variable once for each row in which it has a nonzero coefficient. Simplify each row over `F₂` before counting. In the row graph a variable occurring twice connects its two rows. A variable occurring once gives a terminal at its only row. Isolated rows are allowed.

A cancelling row multiplier is constant on each connected component. Indeed, the column for a twice occurring variable gives the sum of its two row multipliers, and a singleton occurrence forces its row multiplier to be zero. Conversely, any union of components with no terminals gives a cancelling multiplier. It is an inconsistency certificate exactly when the sum of the right-hand sides in the selected components is odd. In particular, a safe affine path system has a component with no terminals and odd right-hand side.

Within any fixed variable column, all incident rows lie in one component. Consequently, restricting a certificate to a selected component either retains a partial column coefficient or changes it to zero. At least one selected component has odd right-hand side, so the restriction can preserve inconsistency and shrink the support at every layer simultaneously. [Lean component localization](./DegreeTwoAffineSupport.lean)

Let $d_i(T)$ count the columns of a closed, odd component $T$ whose two rows lie on opposite sides of the prefix through layer $i$. The minimum worst-layer support is
\[
\min_T\max_i d_i(T).
\]
The same reasoning works for any nondecreasing objective on the vector of layer supports. Compute the components once, take their right-hand side sums and count their crossing columns by layer. A column can cross at most one interface since its rows can only lie in the blocks on either side of its state. Component finding and sorting indexed pairs of component and interface give a polynomial algorithm. In a two-input basis with both XOR and XNOR and free constants and signed single inputs, the exact worst-layer binary gate budget is $\min_T\max_i (d_i(T)-1)_+$.

Two disjoint pairs of contradictory parity checks immediately give a four-transition example. Use even and odd checks on the first middle state in the first pair and on the second middle state in the second pair. Each interface can be separated pointwise by a constant because one side contains an entire inconsistent pair. A coherent cut needs one whole component and hence all $m$ data bits at one interface. For $m\ge3$, decompose each parity as a chain of ternary XOR equations with private accumulator bits. The same example has exactly three distinct variables in every row and at most two occurrences of each variable.

## Three occurrences already preserve the decoding gap

Consider the two-edge reduction from binary nearest codeword with both affine supports on the middle data word $x$. Work on each edge separately. Replace every occurrence of an original input variable by a private copy in that edge's outer state. Connect these copies by a path of equality constraints, with the public data variable at one endpoint. An original data variable now has at most one occurrence on each side. Each private copy appears once in its rewritten original equation and at most twice in its equality path.

A row of arity $d\ge3$ can be written as a chain of $d-2$ ternary XOR equations with $d-3$ fresh private accumulators. Every accumulator appears twice and its value is determined by the inputs to the row. To make an equation with fewer than three variables ternary, add one fresh forced-zero bit for each missing place. A forced-zero bit $z$ can use three fresh ternary equations on distinct variables
\[
a+b+z=0,\qquad a+c+d=0,\qquad b+c+d=0.
\]
Their sum gives $z=0$, and all-zero values give an extension for $z=0$. The padding occurrence gives $z$ total degree two, and each of $a,b,c,d$ also has degree two. Remove any zero-arity tautologies before transforming. The two affine supports in the decoding reduction are nonempty, so neither edge contains a false row with no variables.

Each existential projection onto the original middle data is unchanged. Pad all three states to equal widths with unused input bits. A separator lifts by ignoring padding, and a cut restricts to its middle separator by wiring all padding inputs to any one existing data input, preserving the circuit budget. Thus the degree-three, exact-arity-three construction preserves the original minimum support and every circuit budget at least one.

The direct syndrome form also gives a sparse exact decision reduction from Exact Cover by 3-Sets. For a universe of size $3q$, use one incidence column per triple and add a singleton column for every element. Use the all-ones syndrome. A solution of weight at most $q$ covers every element an odd number of times, hence at least once. The selected columns contribute at most $3q$ incidences, so they must all be triples and every element must be covered exactly once. An exact cover gives such a syndrome solution. The singletons guarantee feasibility on all inputs. The count of incidences is linear in the input, and the reduction gives threshold $q+1$ for the minimum cut support. [Gonzalez, the restricted exact-cover problem](https://www.cs.columbia.edu/~verma/classes/uml/ref/clustering_minimize_intercluster_distance_gonzalez.pdf#page=12) · [Syndrome support theorem](./AffineSyndromeCut.lean)

For a binary code of length $n$, a basis has at most $n$ rows and the dense reduction uses $O(n^2)$ coefficient incidences. The expansion just described is linear in this count, so its physical state width $D$ is $O(n^2)$ and bit length $S$ is $O(n^2\log n)$ with indexed variables. Song's deterministic $n^{1-\eta}$ nearest-codeword gap yields hardness within $D^{1/2-\varepsilon}$ and $S^{1/2-\varepsilon}$ for every fixed $0<\varepsilon<1/2$. Take $\eta<\varepsilon$ and absorb constant gate factors, the unit offset and logarithms for sufficiently large $n$. The classical constant-factor hardness also transfers unconditionally. [Arora–Babai–Stern–Sweedyk, Theorem 5](https://www.di.ens.fr/~stern/data/St49b.pdf#page=4) · [Song, Theorem 7.1](https://eprint.iacr.org/2026/1655) · [Gao's derivation](https://arxiv.org/abs/2610.39211)

The row-addition interpolation rule over $\mathbb F_2$ and the splitting of wide XOR constraints by private witnesses appear in Han and Jiang. Here the support characterization uses a single coefficient certificate for a full sequence of interfaces. [Han and Jiang, Sections 2.1 and 4.1](https://alcom.ee.ntu.edu.tw/assets/publications/cav12.pdf)

## Affine backdoors

Suppose a set of $k$ physical state bits can be fixed so that all predicates of each resulting branch are affine. A full path in a frozen branch yields an original full path by restoring the frozen bits, so every branch of a safe graph is safe. Obtain its affine cut.

At layer $i$, fix the current pinned bits to their actual values. Accept if some assignment to the past pins makes the branch labels accept for every assignment to the future pins. At a transition, retain the chosen past assignment and append the actual pinned values of the old layer. The preceding universal quantifier already covers the actual pinned values of the new layer and every continuation. The matching branch transition propagates acceptance. The initial test has no past pins, and the final test rejects using the branch defined by the chosen past and actual last-layer values. [Lean coherence theorem](./PinnedBranchCut.lean)

If each branch label costs at most $g$ gates, the merged label costs at most $2^k(g+4)-4$ gates in fan-in-two AND, OR and NOT. For each fixed assignment to the $r$ current pins, combine $2^{k-r}$ branch labels by an OR over the past and an AND over the future. Across all $2^r$ current assignments the AND/OR overhead is $2^k-2^r$. The $2^r$ combined outputs can be selected by a complete binary multiplexer tree with at most $4(2^r-1)$ gates. Affine labels have $g=O(m+1)$ at state width $m$, so a logarithmic affine backdoor rules out a superpolynomial minimum ordinary cut in polynomial-description graph families.
