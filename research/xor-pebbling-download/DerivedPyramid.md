# A two-bit pyramid can encode SAT in one exact parity update

The [two-bit algorithm for axiom-only configurations](README.md) relies on each active head having a private value at a fixed parity. Here we allow derived clauses and keep the original pyramid, ordinary resolution without weakening, and two raw bits per vertex.

**Theorem.** Given a 3-CNF $F$, a polynomial-time construction gives a two-bit XOR pyramid pebbling contradiction, a clause configuration $C_F$, and a bottom-vertex axiom $A$. The pyramid and $A$ can be fixed by an upper bound on the input size. The configuration is reachable without ever downloading $A$, by ordinary resolution and erasure of width at most six, in $O(H^2+|C_F|)$ steps and $|C_F|+O(H)$ clause space for height $H$. Before $A$, every parity vector extends. The following are equivalent.

1. $F$ is satisfiable.
2. The all-zero parity vector extends $C_F\cup\{A\}$.
3. Every parity vector extends $C_F\cup\{A\}$.

The point test is in NP by checking one raw assignment. Thus one exact source update is NP-complete under these reachability promises. The graph, axiom and queried parity can be held fixed while the configuration varies. The reduction can also output the full polynomial-length derivation as a certificate of reachability, so verifying the preparation does not simplify the point test.

## Gate clauses by ordinary resolution

Write $Q_v^+=v_0\lor v_1$ and $Q_v^-=\neg v_0\lor\neg v_1$, the two clauses requiring odd parity at vertex $v$. Let $h$ have parents $u,v$, let $\ell_u,\ell_v$ be signed literals on their first bits, and use a prime to denote the same sign on the second bit. For either head sign $s$ a genuine expanded internal axiom is

$$
Q_h^s\lor\ell_u\lor\neg\ell'_u\lor\ell_v\lor\neg\ell'_v.
$$

Each parent pair forbids an odd pattern and the head pair forbids an even pattern. Resolve on the second bit of $u$ against $\ell_u\lor\ell'_u$ and on the second bit of $v$ against $\ell_v\lor\ell'_v$. The result is exactly $Q_h^s\lor\ell_u\lor\ell_v$. If either parent premise includes a common guard literal on a variable other than the pivots, the resolvents retain it by set union. Derive the four sign combinations and cancel both first bits to obtain $Q_h^s$, with the guard when present.

Choose a bottom vertex $a$, guard $\gamma=\neg a_0$, and $A=Q_a^+$. At $a$ load only $Q_a^-=\gamma\lor\neg a_1$. At other bottom vertices load both signs. For an immediate child of $a$, use $\ell_a=\gamma$ in the two resolutions, and cancel the other parent's singleton signs. This gives $Q_h^\pm\lor\gamma$. Process subsequent rows in topological order. Outside the descendant cone of $a$, derive $Q_h^\pm$ from ordinary parity clauses. Inside the cone at least one parent gives guarded premises, and the two resolutions followed by sign cancellation derive $Q_h^\pm\lor\gamma$. The later pivots are distinct from the first bit of $a$. This derives the needed premises without using $A$.

At any later head in the cone the same calculation gives each desired clause $\gamma\lor Q_h^s\lor\ell_u\lor\ell_v$. With all parities zero, $Q_h^+$ represents the first bit and $Q_h^-$ its negation. When $\gamma$ is false, four such clauses impose any binary Boolean gate. For each input pair, exclude its combination with the wrong head bit. A copy is a function of the two parents that ignores one input. A unit on the first bit uses the guarded parity clause of the desired sign. At any parity, a substituted clause is satisfied when its corresponding first-bit clause is satisfied, since $Q_h^s$ contains the signed first literal.

## Computing along a pyramid

At row $t$ the vertices have indices $0,\ldots,H-t$. The next row's vertex $i$ reads the two registers at $i,i+1$. Maintain a contiguous block of $B$ registers, encoded by their first bits. It can perform any adjacent binary operation that writes to one operand and keeps the other.

- To write to the left member at positions $i,i+1$, keep the entire block at the same positions. Compute its new left member at $i$ and copy the other registers from the same-index parent.
- To write to the right member, shift the whole block one position left. Compute the new right member at $i$ from the old pair at $i,i+1$, and copy all other old positions $j$ to $j-1$.

Three consecutive XOR writes, left then right then left, swap the two register values. Thus adjacent swaps route any named values to neighboring positions. Evaluate a Boolean circuit for $F$ with one register per input and per gate. For a binary gate, route its fresh destination next to its first operand, copy that operand into the destination, then route the destination next to the second operand and update it. This preserves both original operands. Constants or unary gates can be obtained by ignoring parent values. At most $O(Bg)$ adjacent writes suffice for $g$ gates.

Choose an upper bound $T$ on those writes and pad with identity steps. Set $L=T+1$, $S=L+B-1$, and $t_0=B+1$. Put $a$ at bottom position $S$ and start the register block at row $t_0$, positions $L,\ldots,S$. The cone in row $t$ is $[S-t,S]$ intersected with the row. At step $s\le T$ the block's left endpoint is at least $L-s\ge1$ and its right endpoint is at most $S$. Because $S-(t_0+s)=L-s-2$, the block stays in the cone. Taking $H\ge S+t_0+T+2$ ensures all its physical vertices and both parents for every step are present. These polynomial choices can depend only on the input size. The gates stored in $C_F$ carry the formula.

Include in $C_F$ the guarded truth-table clauses for each computation and copy, any constant initial values, and $Q_o^+\lor\gamma$ at the final output $o$. Input registers in row $t_0$ are free. The earlier derived parity premises at those vertices are temporary proof lines. Process the pyramid one row at a time to obtain the guarded and unguarded parity clauses and the selected computation clauses, and erase auxiliary lines after their last use. Two rows of parity premises plus constant-size local derivations fit the $O(H)$ extra space. Each of the $O(H^2)$ vertices needs a bounded number of ordinary resolution steps, with a bounded number per stored computation clause. The expanded axioms have width at most six. A partner resolution removes one raw literal, keeps the matching first literal already present, and adds at most the common guard. The following resolutions reduce widths. Keep exactly $C_F$ at the end, erasing $Q_a^-$ and the parity premises used only during preparation. The construction has never downloaded $A$.

## The exact update

Before $A$, set $a_0=0$ and assign all partner bits to realize any prescribed parity vector. Every stored clause contains $\gamma$, so they all pass.

At all-zero parity after $A$, the two bits at $a$ must be equal and their disjunction is true. Hence $a_0=1$ and $\gamma$ is false. Each stored computation clause is then its corresponding first-bit clause. The row constraints enforce the calculation of $F$ from the free starting inputs, and the final clause forces output one. This gives a satisfying assignment to $F$.

Conversely, take a satisfying assignment and its evaluation run, put those values on the relevant first bits, and set $a_0=1$. For any parity vector, choose the partner bit in each block to realize it. The first-bit computation satisfies every stored clause, and $a_0=1$ satisfies $A$ under either parity at $a$. This proves full extension after the download exactly for satisfiable $F$.

## The full-cube test is $\Pi_2^{\mathsf P}$-complete

The full-cube test has the form $\forall p\,\exists\sigma$, with a polynomial-time test that the raw assignment $\sigma$ has parities $p$ and satisfies the updated configuration. For hardness, reduce a quantified formula $\forall u\,\exists v\,F(u,v)$ with a 3-CNF matrix. The program still evaluates $F$. Insert an identity-copy row immediately after the starting input registers. [Quantified 3-SAT and the polynomial hierarchy](https://arxiv.org/pdf/1908.05361#page=6)

For each universal input register $x$ and its copy head $h$, add the two clauses

$$
\gamma\lor Q_h^+\lor\neg x_1,\qquad
\gamma\lor Q_h^-\lor\neg x_1.
$$

Use the same partner resolution, now retaining the second coordinate of $x$ instead of the first. The coordinates can be exchanged in the local derivation since the parity premises and the expanded axiom set are symmetric in them. Cancel the other parent's two singleton signs. This gives each guarded clause exactly, with the same width and resource bounds. All parities still extend before $A$, by the common guard.

If the updated cube is full, fix an arbitrary vector $u$ and prescribe it as the parities of the universal input registers. Set all other parities to zero. Then $A$ makes $\gamma$ false. At each copy head the two head disjunctions are opposite literals, so the displayed pair forces $x_1=0$. Consequently $x_0=p_x$. The computation now supplies existential values $v$ with $F(u,v)$ true. This holds for each $u$.

Conversely, suppose the quantified formula is true. For arbitrary $p$, set $a_0=1$ and $x_1=0,\ x_0=p_x$ at each universal input. Pick $v$ making $F$ true and assign all remaining first bits according to that run. Choose their partner bits to realize $p$. The anchor clauses hold by $\neg x_1$ and the gate clauses hold by the first-bit calculation. This also satisfies $A$. Therefore the full-cube test is $\Pi_2^{\mathsf P}$-complete under the same width-six preparation and first-download promises. Testing whether the download deletes any old parity is $\Sigma_2^{\mathsf P}$-complete, already when the old set is the whole cube. In general, guess a parity and an old lift, then universally exclude lifts for the updated configuration.

## The historically unused source block

There is also a necessary condition for a first download to change the parity set. For $d$-bit XOR, let $S_a$ be the even-parity raw values at the positive source $a$ that satisfy every expansion of its source unit already used anywhere in the derivation. At every $b\in S_a$, the subclause on the $a$-block in each historical axiom mentioning $a$ has value true. This holds for the other axioms because $a$ occurs as a negative parent and their forbidden tuple requires odd parity at $a$.

The property persists under resolution. A pivot outside the block retains any such satisfied subclause from a premise. For a pivot in the block, one of the two opposite pivot literals is false at $b$, so a different true literal survives from that premise. Thus the value at $a$ of an old witness with even parity can be replaced by any $b\in S_a$ without affecting any stored clause. If some $b\in S_a$ also satisfies a fresh $A$, the download preserves every even-parity extension. Odd-parity extensions already satisfy $A$. Each expanded source clause forbids exactly one even raw value. It follows that a never-used $A$ can affect the parity set only if all $2^{d-1}-1$ other source clauses have already been used. The construction achieves that necessary threshold at $d=2$ by using $Q_a^-$.

## Verification scope

[`XorPebbleResolution.lean`](XorPebbleResolution.lean) checks the exact partner resolutions and sign cancellations using the project's `IsResolvent` and `IsDerivation`. [`PyramidRouting.lean`](PyramidRouting.lean) checks the adjacent writes, finite row bounds and the three-write XOR swap. The induction for guarded premises along the cone, the Boolean circuit compiler, width and space accounting, and the two complexity reductions are given above.

The pebbling literature transfers proof space and length between games and refutations. This theorem addresses a different operation within that framework, the cost of deciding one exact projected bit at a reachable configuration. [Nordström, *On the Relative Strength of Pebbling and Resolution*](https://arxiv.org/abs/1003.3047)
