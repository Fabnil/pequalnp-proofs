# The nonidentity update threshold for ordered indexed cuts

On the four states \(0<1<2<3\), let the allowed update tables be identity and
\[
f=(0,0,0,2),\qquad g=(1,2,3,3).
\]
Both tables preserve numerical order. Universal polynomial-size indexed cut circuits for safe graphs using these three fixed tables are equivalent to \(\mathsf{NP}\subseteq\mathsf{P/poly}\). A uniform polynomial-time compiler on safe descriptions exists exactly when \(\mathsf P=\mathsf{NP}\). The lower implications already use the complementary high-bit endpoint predicates. For identity and any one order-preserving table, there is always a small indexed cut. The same unconditional size bound holds for identity and any two idempotent order-preserving tables.

## Two nonidentity tables suffice

Fix a polynomial-time verifier \(V(x,y)\) for a language \(H\in\mathsf{NP}\), with \(p(n)\) witness bits for \(n\)-bit \(x\). For each \(x\), make a block with four scans of the witness indices \(y\). Every position of a scan occupies four edges. If \(V(x,y)=0\), use four identities. If \(V(x,y)=1\), use the corresponding word from the table, in chronological order. Fill any unused position with identity.

| Scan | Word before padding | Composed table |
| --- | --- | --- |
| 1 | \(gfg\) | \((1,1,3,3)\) |
| 2 | \(fgg\) | \((2,2,2,3)\) |
| 3 | \(fg\) | \((1,1,1,3)\) |
| 4 | \(gf\) | \((0,0,2,2)\) |

Every composed table in the third column is idempotent. Each scan therefore acts either as identity when there is no witness, or as the stated table when there is at least one witness. In a block with a witness, the two tracks starting from 0 and 2 obey
\[
(0,2)\longmapsto(1,3)\longmapsto(2,3)
\longmapsto(1,3)\longmapsto(0,2).
\]
The whole block acts as \((0,0,2,2)\) on all four states. A block without a witness acts as identity, so every block preserves the high bit at its end. [Finite block and alphabet in Lean](OrderedTwoUpdate.lean)

Concatenate the blocks for the \(2^n\) inputs \(x\) in lexicographic order. Let \(A=\{0,1\}\) and \(B=\{2,3\}\). High-bit preservation of the completed blocks proves safety for all choices of the verifier bits. Put \(W=2^{p(n)}\), so a complete block has length \(16W\). An edge index before the horizon consists of \(x\), two bits for the scan, \(p(n)\) bits for \(y\), and two bits for the within-slot position. The one additional leading bit in the common index width is zero. Evaluating \(V\) and selecting the appropriate constant table yields a polynomial-size edge circuit constructible in polynomial time from \(1^n\).

The probe at \(t_x=(16\,\operatorname{val}(x)+8)W\) is after two scans. At state 2, every coherent cut accepts this probe when \(x\in H\), since the track starting from 0 passes through it. It rejects the probe when \(x\notin H\), since the track from 2 passes through it and finishes in \(B\). Wiring the bits of \(x\) into the time address and fixing all other ports costs at most two shared constant gates. The bound already holds for one graph per length, including for SAT. The upper implications follow from the polynomial-hierarchy reachability construction for the larger class of ordered four-state graphs, since it applies to these update tables. [Proof of the upper implications](ordered-indexed-cut.md) · [Gate bound for the slice](IndexedCutReadout.lean)

The construction also permits witness extraction by evaluating a cut as a circuit or an oracle. State 2 has a rejected label at the block exit \(t_x+8W\), along the same negative track through every later block. If the probe label is true, bisect the interval from the probe to the exit, keeping endpoints labeled true and false at state 2. This finds a consecutive drop after \(O(1+p(n))\) evaluations. Coherence would prohibit that drop along an identity edge, so its edge is inside a matching witness slot in scan 3 or 4. The witness is read from the index bits of that edge. Bisection uses only the opposite endpoint values at each iteration.

## Unconditional bounds for one generator and for two idempotent generators

Let \(r\ge 1\) be the number of ordered states, \(L\) the horizon, and \(h=\lceil\log_2(L+1)\rceil\). These bounds allow arbitrary endpoint sets \(A,B\). An order-preserving map \(F\) on an \(r\)-element chain satisfies \(F^r=F^{r+1}\), since each orbit is monotone from its first comparison. [Finite-chain saturation in Lean](OrderedTransitionMonoid.lean)

If the only nonidentity table is \(f\), the exact reachability label changes only at the first at most \(r\) updates by \(f\). The table on the states at each intervening interval is computed by a fixed power of \(f\) applied to \(A\). Hardwire the interval boundaries and the label table in each interval. There are \(O(r(h+r))\) gates, using binary comparisons for the boundaries and a linear-size truth-table evaluation for each fixed set of states.

Now suppose the only nonidentity tables are \(f,g\), both idempotent. Delete identities and collapse consecutive copies of the same table. The collapsed word alternates, beginning with \(\alpha\in\{f,g\}\) and using the other table \(\beta\). Record the time of the first occurrence of each of the first \(2r\) runs of the original word. If there are at most \(2r\) runs, an exact cut again uses \(O(r(h+r))\) gates.

If there are more than \(2r\) runs, let \(H=\beta\circ\alpha\) and define the reachable sets at the two alternating phases after saturation by
\[
A_\beta=H^r(A),\qquad A_\alpha=\alpha(A_\beta).
\]
Then \(\beta(A_\alpha)=A_\beta\). Also, \(\alpha\) fixes \(A_\alpha\) pointwise and \(\beta\) fixes \(A_\beta\) pointwise by idempotence. Their union is invariant under both tables. Use exact reachability up to the first edge of run \(2r\). From the layer immediately after this edge, use \(A_\alpha\cup A_\beta\) until the last nonidentity edge, inclusive of its source layer. This last edge maps the entire union to the correct reachable set \(A_\alpha\) or \(A_\beta\), according to its table. Use that exact set for all subsequent layers, which have only identity edges. This labeling propagates along every edge and agrees with exact reachability at the finish, so it is a cut. It adds just two regions to the described short prefix circuit and has the same \(O(r(h+r))\) bound.

In particular, fixing an arbitrary ordered state width makes either upper bound linear in the index width. Restricting the two tables to be idempotent suffices for the nonuniform size bound even if computing a suitable interval endpoint is hard. The uniform compilation question already captures \(\mathsf P=\mathsf{NP}\) for two ordered states with identity and the two constant maps. [Uniform one-bit construction](ordered-indexed-cut.md)
