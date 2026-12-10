# Eight states suffice for hardness with one pure cubic clock coordinate

Computing an exact endpoint on eight numerically ordered binary states is NP-hard for a fixed two-map upper alphabet. The top two output coordinates are jointly quadratic in time and state. The new bottom bit is state-independent, and its only cubic terms are in a single scalar challenge on the clock. A second pass gives an NP-hard forced probe on a safe word with one fixed start and the top state as the only forbidden finish. In the power-of-two width model this meets the [four-state polynomial boundary](cubic-four-state-polynomial.md), even though that upper bound allows arbitrary joint cubic coordinates.

## Physical letters

For a state `x` in the chain from 0 to 7 and bits `e,j`, use
\[
 F_{e,j}(x)=2h_e(x)+j,\qquad
 h_0(x)=\max(x-4,0),\quad h_1(x)=\min(x,3).
\]
For every fixed `e,j` the letter is nondecreasing on the full chain. Write the input bits as \((A,B,C)\) in decreasing significance. Over the two-element field the output bits are
\[
 (AB+e(A+B),\ AC+e(A+C),\ j).
\]
At \(e=0\) the two upper bits are ANDs of \(A\) with the other input bits. At \(e=1\) they are ORs. The affine difference lets an affine clock bit switch the two maps without creating mixed cubic terms. The reflection \(I(x)=7-x\) satisfies \(I F_{e,j} I=F_{1+e,1+j}\).

## Clock and packet

For a supplied SAT instance, enumerate candidates \(a\) consisting of an assignment and a proposed accepting gate trace for its verifier. Write the trace checks, including the required output, as quadratic Boolean equations \(P_i(a)=0\), \(1\le i\le h\). The binary challenge field is \((r_0,r_1,\ldots,r_h)\), and its scalar is
\[
 Q(a,r)=\sum_{i=1}^h (r_i+r_0) P_i(a).
\]
All challenges have color zero precisely for a valid candidate, by setting \(r_0=0\) and using each unit choice of the remaining field. The all-zero and all-one challenge both have color zero for every candidate.

The clock fields in decreasing significance are
\[
 (a,\alpha,\beta,r,u_1,u_0).
\]
Every challenge occupies the four local addresses in numerical order. Use
\[
 e=u_0+\alpha+\beta,\qquad
 j=Q(a,r)+1+u_0+\alpha u_0+\alpha\beta .
\]
Thus \(Q\) accounts for all cubic terms. Each gate equation contributes a constant number of monomials, so the scalar uses \(O(h)\) terms of degree at most three before cancellation. The one-pass address has \(|a|+h+5\) bits. Each address field and its explicit polynomial description have polynomial length in the SAT input. The initial and final layer are the boundaries of the full binary word.

Let \(P_q,S_q,L_q,E_q\) denote the four-letter packets of color \(q\) for the modes \(00,01,10,11\). Their two sign and offset pairs repeat twice. The following tables are their outputs on the eight states in increasing numerical order.

| Packet | Color 0 | Color 1 |
| --- | --- | --- |
| Preparation \(P\) | \((2,2,2,2,2,6,6,6)\) | \((1,1,1,1,1,5,7,7)\) |
| Test \(S\) | \((0,0,2,6,6,6,6,6)\) | \((1,1,1,5,5,5,5,5)\) |
| Latch \(L\) | \((1,1,7,7,7,7,7,7)\) | \((0,0,0,4,4,4,4,4)\) |
| Exit \(E\) | \((0,0,0,0,0,0,6,6)\) | \((3,3,3,3,3,7,7,7)\) |

A pair \((x_0,x_1)\) is stable in a phase if a packet of color \(q\) maps either point to \(x_q\). Each phase starts and ends with color zero. Its behavior follows from the stable pairs and its first zero packet.

- Preparation sends the pending inputs 0 and 1 to 2, and the successful inputs 6 and 7 to 6. The stable pairs \((2,1)\) and \((6,7)\) carry these outcomes back to 2 and 6 at the phase end.
- The test phase holds a pending run at 2 as long as it sees only zero. Its first color one sends 2 to 1. The stable rejecting pair \((0,1)\) ends at 0. A previously successful run stays in the stable pair \((6,5)\) and ends at 6.
- The latch sends 0 to 1 and sends 2 and 6 to 7 on the first packet. Its stable pairs \((1,0)\) and \((7,4)\) retain those two outcomes until phase end.
- Exit sends 1 to 0 and 7 to 6 on the first packet. The stable pairs \((0,3)\) and \((6,7)\) give final code 0 or 6.

Consequently a valid candidate sets the final code to 6. An invalid candidate maps 0 and 1 to 0, and 6 and 7 to 6. This proof permits arbitrary intervening challenge colors, including arbitrarily many returns to zero after a mismatch.

## Safe forced probe

Let \(F\) be the full one-pass product. The candidate list is nonempty. The alias states in the preparation imply \(F(1)=F(0)\) and \(F(7)=F(6)=6\). From 0 its final output is 6 exactly when the SAT instance is satisfiable, and 0 otherwise.

Add a leading pass bit \(s\), adding it to both \(e\) and \(j\). The second pass therefore implements \(I F I\) without changing the degree promise. Start at 0 and forbid only the top state 7 at the final layer. At the first layer of the second pass probe state 6.

- On a satisfiable instance the actual start reaches the probe. Its subsequent image is \(I(F(1))=1\).
- On an unsatisfiable instance the actual start reaches 0 at the pass boundary and finishes at \(I(F(7))=1\). The hypothetical probe reaches \(I(F(1))=7\).

Both instances are safe. Forward closure forces a positive probe label along the first trajectory and excludes the probe in the second case through its suffix to the forbidden finish.

## Exact product ranks

Each physical letter has all four upper outputs and a fixed bottom bit, so its rank is exactly four. The first neutral preparation packet partitions the full chain at state 5. Inputs below 5 take the pending preparation rail, and inputs at least 5 take the successful preparation rail. Every invalid candidate therefore sends the two parts to 0 and 6 in order. Every valid candidate sends both parts to 6. The full one-pass product has rank one on satisfiable instances, and rank two on unsatisfiable instances.

In the two-pass graph, a satisfiable instance sends every state to 1. An unsatisfiable instance sends the states below 5 to 1 and the remaining states to 7. This gives NP-hardness of deciding rank one under the full-product promise of rank one or two, even on the same safe words. The input addresses and degree bounds are those of the forced-probe construction.

## The same width for lexicographic readout

The code sets \(\{0,1\}\) and \(\{6,7\}\) represent a stored bit. Reflection exchanges them. The unreflected block sets a valid candidate's stored bit to one and preserves the bit on an invalid candidate. The reflected block sets the bit to zero and preserves the bit on an invalid candidate. Using \(s=1+B\) for a designated candidate bit \(B\) implements an overwrite by \(B\) precisely on valid candidates. The endpoint top bit is the value of that field in the last valid candidate, with default zero.

The [lexicographic NP transcript reduction](pure-cubic-clock-sat.md#lexicographic-readout-on-the-same-restricted-decoder) gives \(\Delta_2^{\mathsf P}\)-hardness for this endpoint family. Use the guessed oracle reply bits as the most significant candidate bits, then the deterministic decision bit and then the certificates and verifier gate trace. The lexicographically last feasible reply transcript is the truthful one because every yes answer must have a certificate and every correct prefix can be extended by guessing no for the remaining queries. NP prefix-existence queries recover the last valid candidate on this family, yielding completeness.

[Lean](PureCubicEight.lean) checks the degree-bearing bit formula, monotonicity and reflection of the physical letters. It also checks the needed packet entries and stable pairs, the exact candidate and pass rules for arbitrary finite lists of intervening challenge colors, the probe suffix, safety and the exact ranks. The binary clock and the complexity transfers are proved in text. [Axiom audit](pure-cubic-eight-audit.log)
