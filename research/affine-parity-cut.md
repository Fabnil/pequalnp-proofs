# Optimal input support for coherent affine cuts

Consider a layered graph with an $m$-bit state. The start, transition and finish predicates are given by systems of affine equations over $\mathbb F_2$. Stage $0$ is the start check. Stage $i+1$ is the transition from layer $i$ to $i+1$, and stage $L+1$ is the finish check. Every row may read only the state bits incident to its stage. A cut accepts start states, rejects finish states and propagates along each transition.

There is an exact characterization of which input coordinates a coherent cut needs. It applies to arbitrary Boolean cut labels. A cut on specified coordinates can be replaced by one affine parity test on a subset of those coordinates at every layer. The same certificate works on the whole sequence.

## One row combination for the whole cut

Unroll the equations into $A x=b$. An inconsistency certificate is a multiplier $\lambda$ with $\lambda^\top A=0$ and $\lambda^\top b=1$. Gaussian elimination finds one on any safe input. At layer $i$, retain the multipliers of rows through stage $i$. The resulting equation has the form
\[
a_i\cdot x_i=b_i.
\]
Rows in the prefix have no terms on a later layer. Earlier state bits have already appeared in all their possible rows, so their coefficients cancel. Use this single equation as the cut label.

The start satisfies the first prefix. The transition to the next layer gives exactly the additional rows of the next prefix. Adding their weighted sum to the current label equation proves the new one. If the final label and finish equations were both satisfied, their sum would give $0=1$. This generalizes the row-addition rule for the two-part affine interpolant to one coherent sequence. Lean checks the certificate, the path semantics and all three cut conditions. [Inconsistency certificate](./AffineContradiction.lean) · [Coherence](./AffineLayerCut.lean) · [Han and Jiang, Section 4.1](https://alcom.ee.ntu.edu.tw/assets/publications/cav12.pdf#page=9)

## Exact support and ordinary circuit budget

Let $S_i$ be a set of coordinates on layer $i$. A cut supported on those sets exists exactly when a multiplier certificate exists with $\operatorname{supp}(a_i)\subseteq S_i$ at every layer. The prefix construction proves sufficiency. For necessity, split every omitted bit into separate copies used by its incoming and outgoing block. The abstract graph must remain safe because a cut supported on $S_i$ has the same value on the two copies of each interface state. Apply linear inconsistency to the split system. Its certificate still cancels each original column because that column is the sum of the two copies. It also cancels each forgotten incoming copy separately. That is precisely the condition $a_i(j)=0$ for $j\notin S_i$. [Exact support theorem](./AffineCutSupport.lean)

Thus checking a proposed sequence of supports is polynomial, by adding these linear vanishing conditions to the system for $\lambda$. The minimum worst-layer support equals $\min_\lambda\max_i|\operatorname{supp}(a_i)|$, with $\lambda$ ranging over certificates. In a binary XOR/XNOR basis with constants and signed input wires free, the exact worst-layer binary gate minimum is the same expression with $|\operatorname{supp}(a_i)|$ replaced by $(|\operatorname{supp}(a_i)|-1)_+$. For the lower bound a connected output cone with $s$ binary gates reads at most $s+1$ distinct input positions.

The feasible multipliers form an affine coset. Their linear image under $\lambda\mapsto(a_0,\ldots,a_L)$ is also an affine coset, and Gaussian elimination computes a generator and a shift for it. Minimum total support over all layers is thus an instance of Nearest Codeword. The minimum worst-layer support instead minimizes the largest block weight in the same coset.

In the project's ordinary AND/OR/NOT basis, an affine test on $k$ coordinates costs at most $\max(1,4(k-1))$ gates. Use a chain of XORs, with an XNOR at the final gate if its affine offset requires it. Each requires four gates. A single signed input and a constant each require at most one gate. In particular every safe graph has a cut of at most $\max(1,4(m-1))$ gates per layer. Any coherent cut of budget $s\ge1$ can be replaced by affine labels with budget $4s$. Both statements are checked in Lean. [Parity compiler](./AffineParityCompiler.lean) · [Circuit replacement](./AffineCircuitTransfer.lean)

The degree-two case is exactly optimizable. Form the graph on equation rows whose edges are the variables occurring twice. A single occurrence makes a terminal. A certificate is constant on each row component and vanishes on components with terminals. Its support can always be pruned to one closed component with odd right-hand-side sum. Lean checks that this pruning simultaneously preserves every vanishing boundary coefficient. The resulting polynomial-time exact optimization and the extension to frozen nonlinear coordinates are described separately. [Component theorem](./AffineComponentCut.lean) · [Degree bounds and affine backdoors](./affine-extensions.md)

## A code-distance instance with tractable safety

For a binary linear code $C\subseteq\mathbb F_2^n$ and target $t$, let
\[
D=\{(c+\alpha t,\alpha):c\in C,\ \alpha\in\mathbb F_2\}.
\]
The two affine supports on a common middle state are $P=D^\perp+e_\star$ and $Q=D^\perp$, where $e_\star$ is the last unit vector. The endpoints are true. The supports are disjoint because $D$ contains $(t,1)$.

A projection onto $S$ distinguishes the supports exactly when there is a vector in $D$ supported on $S$ with last coordinate $1$. One direction takes that vector's parity. For the other, the shift $e_\star|_S$ must lie outside the projection of $D^\perp$. A linear functional annihilating that projection and taking value $1$ on the shift extends by zero to the required vector. Consequently the minimum middle support is exactly $1+d(t,C)$. If $d$ is this distance, the minimum ordinary cut size lies between $\max(1,d)$ and $\max(1,4d)$. The lower bound holds for arbitrary circuits, because of the output-cone bound. The upper bound uses the last bit and $d$ other bits to compute their odd parity. The support equivalence and these finite budget implications are checked in Lean. [Exact support budget](./AffineCosetCut.lean) · [Ordinary size bounds](./AffineCosetCut.lean)

For a consistent binary system $H z=b$, the direct syndrome form is
\[
Q=\{(H^\top y,\ b^\top y):y\in\mathbb F_2^{\operatorname{rows}(H)}\},
\qquad P=Q+e_\star.
\]
The normal vectors in $Q^\perp$ with last coordinate $1$ are exactly $(z,1)$ with $H z=b$. A feasible vector proves disjointness. The same proof gives minimum support $1+\min_{Hz=b}\operatorname{wt}(z)$. Private outer-state bits can hold $y$ and any linear computation of the two output banks. The dense version also has a witness-free realization by taking each transition to be the identity restricted to its corresponding affine support. [Direct syndrome form in Lean](./AffineSyndromeCut.lean)

Nearest Codeword hardness within every fixed constant transfers to support and ordinary gate optimization, with its constant absorbed by the factor four and the unit offset. The sparse degree-three construction preserves these costs. A structured use of the stronger gap in Song's preprint gives hardness within $S^{1-\varepsilon}$ even when $S$ is the actual serialized length of two sparse affine transitions. [Arora, Babai, Stern and Sweedyk, Theorem 5](https://www.di.ens.fr/~stern/data/St49b.pdf) · [Sparse near-linear gap](./affine-moment-gap.md)

## Limits of reading only a few coordinates

Write $\delta=1+d(t,C)$ in the two-coset example. Uniform words in two parallel affine cosets project uniformly onto their projected cosets. A projection to fewer than $\delta$ coordinates therefore gives identical distributions. An adaptive query tree with fewer than $\delta$ queries has identical transcript law on the two supports. A randomized decision procedure of that query budget has balanced-prior success exactly $1/2$. A minimum parity uses exactly $\delta$ queries.

The same threshold gives an exact lower bound on formula and tree representations. The union of the two supports is itself affine. A consistent conjunction of literals fixes independent affine coordinates after redundant tests are removed. If such a term lies wholly on one side of the promise, the independent subset must have size at least $\delta$. Its mass in the union is at most $2^{-\delta}$. The corresponding half of the union needs at least $2^{\delta-1}$ terms in DNF, and the symmetric statement holds for CNF clauses. There must be at least $2^\delta$ reachable leaves in any exact decision tree. A minimum parity attains all three counts. For real multilinear polynomials, the equal small projections imply equal expectations through degree $\delta-1$, so approximating the separator pointwise to error below $1/2$ requires degree at least $\delta$. These implications use the exact support calculation above.
