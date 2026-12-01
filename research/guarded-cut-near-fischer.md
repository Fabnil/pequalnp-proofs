# Coherent cuts with nearly Fischer's number of negations

There is a uniform family of safe layered graphs given by a stationary partial Horn 3-CNF transition and a binary horizon. The transition is functional on its domain. It is obtained from a map of copies, constants and binary conjunctions by adding a single negative unit clause on an old state bit. Each variable appears in at most four clauses of the transition formula. An indexed cut reads the state and the binary number of steps remaining.

Write $M$ for its full input arity and $D$ for the graph description length. For this family, polynomial-size unrestricted circuits for coherent cuts exist. A monotone cut also exists, with no size promise. There is an absolute constant $c$ such that every cut circuit with at most $\log_2 M-c\log_2\log_2 M$ negation gates requires $D^{\omega(1)}$ gates as a family. More precisely, the construction below has parameter $d$ with $M,D=2^d d^{O(1)}$. Every cut circuit with at most $d$ negation gates has size at least $2^{\Omega(d^{3/2})}-2$, including the choice of explicit constant gates. The proof uses a restriction to a polynomial-time function and yields a lower bound for the stated gate budget.

## A recursive function with short accepting paths

Let $h$ be a nonconstant monotone Boolean function. Set $T_0=h$ on one input block. Define $T_{s+1}$ on two disjoint copies $X,Y$ of the input of $T_s$ and one fresh input block $Z$ of $h$ by
\[
T_{s+1}(X,Y,Z)=T_s(Y)\lor(T_s(X)\land h(Z)).
\]
The block tree has $2^{d+1}-1$ occurrences of $h$ in $T_d$. Each internal node carries a copy of $h$. Every leaf carries a copy as well. An accepting path from the root to one leaf must pass the seed test at every internal node from which it takes the left child, and it must pass the seed test at its leaf. Right choices at internal nodes have no condition. The recurrence gives the equivalence by induction on the height. For a fixed input, passing the seed tests can be certified independently at each visited depth. [Accepting path and low-bit address equivalence in Lean](SerialAcceptingPath.lean)

The first-negation argument gives $L_{\le d}(T_d)\ge L_{\le0}(h)$ for fan-in-two AND and OR with unary NOT, with constant inputs free in these bounds. Write $S=L_{\le0}(h)$, and induct on $d$. Suppose $C$ of size below $S$ computes the next function with at most $d+1$ negations. A monotone $C$ restricted to $X=\mathbf1$, $Y=\mathbf0$ computes $h$ and contradicts $S$. Otherwise, let $g$ be the input to the first NOT in topological order. It has a monotone subcircuit of size below $S$, so for some $z$ the value $g(\mathbf1,\mathbf0,z)$ differs from $h(z)$. If $g(\mathbf1,\mathbf0,z)=1$ and $h(z)=0$, fix $X=\mathbf1$, $Z=z$. The first NOT has constant input 1 by monotonicity of $g$, while $T_{d+1}$ restricts to $T_d(Y)$. If $g(\mathbf1,\mathbf0,z)=0$ and $h(z)=1$, fix $Y=\mathbf0$, $Z=z$. The first NOT has constant input 0, and the restricted function is $T_d(X)$. In either case simplify away the constant NOT gate and apply the induction hypothesis. This is Kardeş's recursive lower-bound argument with the asymmetric operator allowed in Remark 2.2. The accepting-path property of that operator enables the periodic encoding here. [Kardeş, Lemma 2.1 and Remark 2.2](https://eccc.weizmann.ac.il/report/2026/354/)

Take $d\ge2$, $\ell=d^3$, and let $h$ test bipartite perfect matching on an $\ell$ by $\ell$ adjacency matrix. The ordinary input length of $T_d$ is
\[
N=(2^{d+1}-1)\ell^2.
\]
Bipartite matching admits a polynomial-time algorithm and outputs a matching on positive instances. Rao's monotone size lower bound gives $L_{\le0}(h)\ge2^{\Omega(\sqrt{\ell})}$. The lower bound for $T_d$ therefore grows as $2^{\Omega(d^{3/2})}$. [Rao, Corollary 2, revision 5](https://eccc.weizmann.ac.il/report/2026/129/revision/5/)

## Combining branch and certificate choices in one phase

Use a nonnegative phase $r$ interpreted modulo a common period $P$. Its low $d$ bits select a path, in order from its least significant bit to its most significant bit. At each depth $a<d$, the low $a$ bits name the current node and bit $a$ chooses the child, with 0 for left and 1 for right. The leaf depends on the low $d$ bits. A table for depth $a$ can therefore use only the residue modulo $2^{\rho_a}$, where $\rho_a=a+1$ for $a<d$ and $\rho_d=d$.

For each depth $0\le a\le d$ and each row $0\le i<\ell$, choose a distinct prime $p_{a,i}>\max(3,\ell)$ to carry a proposed matching column. Assign the first $\ell$ primes to the leaf depth $d$, the next $\ell$ to depth $d-1$, and so on. By the prime number theorem,
\[
p_a:=\max_i p_{a,i}=O((d-a+1)\ell\log((d-a+1)\ell)).
\]
All the primes are found by trial division in time polynomial in $d$. Take
\[
P=3\cdot2^d\prod_{a=0}^d\prod_{i=0}^{\ell-1}p_{a,i}.
\]
The factor 3 is a synchronization condition $r\equiv0\pmod3$. The Chinese remainder theorem supplies a phase in $[0,P)$ satisfying that condition and any given path and column choices. At a depth where the seed test is skipped, choose the identity permutation.

There are two kinds of periodic Boolean tables. A table cell is a constant or an original data bit. At a phase whose residue modulo 3 is nonzero every table gives 0. At the other phases, require a valid permutation of columns at every depth. Use the low $\rho_a$ bits to decide whether the depth-$a$ seed is required and which node supplies it.

- A row table for $(a,i)$ reads the column residue $c=r\bmod p_{a,i}$. It gives 0 for $c\ge\ell$. If $c<\ell$ and the seed is required, it gives the adjacency bit in row $i$, column $c$, in the chosen seed block. If $c<\ell$ and the seed is skipped, it gives 1. Its period is $3\cdot2^{\rho_a}p_{a,i}$.
- A distinctness table for $(a,i,j)$ with $i<j$ gives 1 exactly when the proposed columns have different integer values. This test is independent of the path, so its period is $3p_{a,i}p_{a,j}$. Column validity is enforced in the row tables.

The leaf seed is always required. Pad the table list to a power of two of at least two using distinct extra tables of period 3 that give 1 only in phase 0 modulo 3. All entries are then either copies or constants. The conjunction of all table values in some phase $0\le r<P$ is equivalent to $T_d(x)=1$. One direction reads the path and matching at each required depth. The other uses an accepting path, chooses witnesses for the required seeds, and combines them by the Chinese remainder theorem.

## The stationary graph and forced checkpoint

For every table of period $q$ the state has a cyclic track of $q$ bits, shifted by one cell at each step. At the initial layer, track cell $i$ holds table cell $(i-1)\bmod q$, with subtraction interpreted modulo $q$. The designated leaf cell of each track, at index zero, therefore samples phase $t-1$ at layer $t$. The state also holds the data bits unchanged and a binary certificate register of length $\lceil\log_2P\rceil$, erased on the first step. A balanced binary tree performs a conjunction of the table values. Every internal tree bit is initially 0, and at every step is updated to the AND of its two old children. Let $b\ge1$ denote the tree depth and let $F$ denote the total hypothetical update. The actual transition is allowed only if the old root bit is 0. The transition formula consists of copy equalities, constant clauses, three clauses per binary conjunction and one negative unit clause on the root bit.

In the unguarded orbit, the root is zero at layers $t<b$. At layers $t\ge b$ it samples the conjunction of the leaves at layer $t-b$ by the balanced tree latency. At layer 0 all leaves are 0 by the synchronization condition. Hence at layer 1 all internal tree bits are still 0. The initial transition allowed by the zero root has advanced each track to its phase-zero layout and erased the certificate register. Layer 1 at the resulting state $s(x)$ is a readout in which every state coordinate is a copy of a data variable or a constant. [Balanced tree latency in Lean](BalancedAndPipeline.lean)

A start state must have the specified initial track layout and zero tree bits, and its certificate register must encode a phase $r<P$ at which every table gives 1. Fix the horizon to $L=P+b+1$, and designate every state as a finish. Such a start would reach a true root at $t=r+b+1\le L-1$ under the hypothetical update, so the genuine trajectory is blocked at or before that layer. The graph is safe.

When $T_d(x)=1$, an admitted start reaches $s(x)$ at layer 1 and every cut labels it 1. When $T_d(x)=0$, from $s(x)$ all future tested conjunctions vanish in the full remaining phase period and the trajectory reaches a designated finish. Every cut then labels it 0. Fixing the layer code and applying $x\mapsto s(x)$ transfers a circuit for any indexed cut to $T_d$ directly by wiring and constants. No extra NOT gate is needed, and at most two constant gates suffice when the basis charges constants. [Guarded checkpoint transfer in Lean](GuardedOrbitCut.lean)

Every track bit is copied out in two clauses and is used as a tree leaf at most once, where it occurs in two further clauses. Internal old tree bits have one parent, except for the root used only in the guard. Internal new tree bits occur in the three clauses defining their output. The data and certificate registers require only copies or constants. Thus each old or new variable occurs in at most four clauses in the one stationary formula.

## Size of the construction

The row tracks contain
\[
O\left(\sum_{a=0}^{d} 2^{\rho_a}\ell p_a\right)
=O\left(2^d\ell^2\sum_{j=0}^{d}2^{-j}(j+1)\log((j+1)\ell)\right)
=O(N\log\ell)
\]
bits. The distinctness tracks contain $O(d\ell^2p_0^2)$ bits, polynomial in $d$. Tree and padding overheads are linear in the number of tracks. The certificate and time registers each have $O(d\ell\log p_0+d)$ bits. The full arity is $M=O(N\log\ell)$ and is at least $N$. For $\ell=d^3$, this gives
\[
d\ge\log_2 M-6\log_2\log_2 M-\log_2\log_2\log_2 M-O(1).
\]
Alternatively take $\ell=d^2\lceil\lceil\log_2 d\rceil^\varepsilon\rceil$ for any fixed positive rational $\varepsilon$. This rounding is computable with integer powers and roots. The same argument gives $d\ge\log_2 M-4\log_2\log_2 M-(1+2\varepsilon)\log_2\log_2\log_2 M-O(1)$ and size at least $2^{\Omega(d(\log d)^{\varepsilon/2})}-2$, still superpolynomial in the description length.

The graph representation lists the transition clauses using variable identifiers of length $O(\log M)$. The start test checks the copy-and-constant layout and zero tree bits. To verify a phase certificate $r$, compute $(r+1)\bmod q$ for each track period $q$ and use it to address the corresponding cell of the initialized track. Binary remainder uses time polynomial in the sizes of the operands. A binary selector tree for a $q$-cell track uses $O(q)$ gates, and the number of residue checks is bounded by the number of tracks. These operations give an explicitly constructible start circuit of size $M\operatorname{poly}(d)$ and a graph description of length $D=2^d d^{O(1)}$. The large product $P$ is held in binary throughout.

## Finite monotone cut and small unrestricted cut

Encode a layer $t$ by its remaining horizon $\tau=L-t$. On all raw binary inputs define
\[
C(\tau,s)=\bigvee_{0\le j<\min(\tau,L)} \operatorname{root}(F^j(s)).
\]
This is the cut defined by a future blocked transition, extended to the unused time codes. The allowed edges preserve a future blockage with the remaining horizon decreased by one. All starts have a blockage and the finish horizon is zero. Since $F$ copies and conjoins bits, the function is monotone jointly in the individual state and time bits and hence has a monotone circuit of some finite size.

For an unrestricted polynomial-size cut one can construct a particular blockage time on each positive data input. Compute the values of all seed tests by bipartite matching and determine an accepting path. For each required depth compute a matching. These operations have time polynomial in $N$. Combine the witnesses by constructive CRT to obtain a phase $r(x)<P$. The chosen blockage is at $b+1+r(x)$. Label the admitted starts at layer 0. At every positive layer accept only the canonical hypothetical state at that layer for the data $x$ stored in it, only if $T_d(x)=1$, and only up through the chosen blockage. The canonical state is computable in polynomial time from $x$ and a binary layer address by rotating every track by its modular offset and computing the tree bits from earlier sample phases. Accepted states before the chosen blockage can only move to their canonical successors. The chosen blockage admits no edge and occurs strictly before the final layer. The described label gives a polynomial-size circuit for a coherent cut.

Thus the readout gives a superpolynomial size lower bound at a logarithmic negation budget within $O(\log\log M)$ of Fischer's general conversion bound. The lower bound concerns compact coherent cuts with a restricted number of NOT gates.

A [HALF-CLIQUE root variant](guarded-cut-near-fischer-np.md) preserves this negation lower bound and has polynomial unrestricted cut size exactly under \(\mathsf{NP}\subseteq\mathsf{P/poly}\). The [Harnik–Raz variant](guarded-cut-harnik-raz.md) reduces the deficit below \(\log_2 M\) further for a polynomial-time verifiable seed.
