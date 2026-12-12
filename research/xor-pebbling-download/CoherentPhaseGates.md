# Two tractable ways to compose paired-XOR routing gates

At a prescribed phase each queried raw pair \((a,b)\) satisfies \(a\oplus b=p\). The decision question here is whether there exists a phase with no satisfying lift.

## Gates with a permanent conflict between their inputs

Use one private queried pair \((a,b)\) and the four raw implications
\[
 s\to a,\qquad b\to t,\qquad u\to b,\qquad \neg a\to v .
\]
In the even phase the terminal relation is \(s\to t,\ u\to t,\ t\lor v\). In the odd phase it is \(u\to t,\ u\to v,\ \neg s\lor\neg u\). The common terminal assignment \(s=t=1,\ u=v=0\) extends at every phase. It permits serial identifications within each rail.

Write \(X_{\rm in}=\neg t,\ X_{\rm out}=\neg s,\ Y_{\rm in}=u,\ Y_{\rm out}=v\). The exact phase projections are a permanent clause \(\neg X_{\rm in}\lor\neg Y_{\rm in}\) and the two implications from the selected input to both outputs. The selected input is \(X_{\rm in}\) in the even phase and \(Y_{\rm in}\) in the odd phase.

**Theorem.** A network of these projected gates with distinct private phases can be tested for a missing phase in linear time. The permanent terminal constraints may also include positive or negative units, arbitrary implications and negative binary clauses, all in the displayed terminal polarities.

Run forward closure from the positive units with all implications from both phases of every gate, adding one new true variable at a time. Stop at the first violation of a negative clause or unit. If closure terminates without such a violation, the closure is a model for every phase, and the private variables lift independently. If closure finds a violation, only one of each gate's two inputs could be true before the final step because their negative clause is permanent. Every phase-dependent implication used in this prefix at a given gate therefore came from the same input. Set this gate's phase to that input and fill unused phases arbitrarily. The same implication derivations yield the violation at the chosen phase. A gate may acquire its second true input on the final step, where no new implication has to fire from that input.

Adding a single positive clause \(x\lor y\) changes the condition. At a fixed phase the formula fails exactly when both the closure seeded by \(x\) and the closure seeded by \(y\) violate a negative constraint. The two failures must occur at the same phase. For example, take just one gate with inputs \(x,y\), set one of its outputs to zero and impose \(x\lor y\). The even phase blocks \(x\), the odd phase blocks \(y\), and each phase has a lift. Independent union-closure tests for the two seeds would incorrectly report failure. This identifies a two-source synchronization problem within the pure paired model.

## Port-complete two-input two-output switches

For each switch \(v\), let \(a_v,b_v\) be its queried pair. The two incoming wires \(e_{v,0},e_{v,1}\) and two outgoing wires \(f_{v,0},f_{v,1}\) obey
\[
 e_{v,i}\to(a_v=i),\qquad (b_v=j)\to f_{v,j}.
\]
For a port-complete network each wire is one output port of some switch and one input port of some switch. Distinct wires are distinct variables, with otherwise unused partners if needed. Each switch has at most one true input and at least one true output. The total number of true inputs equals the total number of true outputs, so every switch has exactly one on each side. A wire from output \(j\) of \(v\) to input \(i\) of \(w\) therefore imposes exactly the affine equation
\[
 a_w\oplus a_v=p_v\oplus i\oplus j .
\]
Conversely any solution of these equations gives a wire assignment and a lift. Write the system as \(Aa=c+Bp\) over \(\mathbb F_2\). A lift exists for every phase exactly when \(c\) and every column of \(B\) belong to the image of \(A\). Thus this coherent two-lane switch network has a polynomial decision algorithm by Gaussian elimination.

## Composition of positive implications under a common all-off lift

Work in the signed raw implication graph with switch arcs for each prescribed pair parity. A path is compatible if some phase includes every switch arc it uses. Suppose every phase admits a model with all designated terminals false, and every phase admits a model with source literal \(s\) true. If there is a compatible path \(s\leadsto a\) and a compatible path \(a\leadsto b\), where \(a,b\) are designated terminals, there is a compatible path \(s\leadsto b\).

Let \(P\) be a simple compatible path from \(s\) to \(a\), and \(Q\) a compatible path from \(a\) to \(b\). In its chosen phase, \(P\) cannot visit two complementary literals because \(s\) is feasible. Hence \(P\) uses at most one switch arc in each block. If the requirements of \(P,Q\) agree, concatenate them. Otherwise choose the last switch arc on \(Q\) whose phase conflicts with \(P\). The two opposite matching arcs in this block share exactly one signed literal \(w\); the other two endpoints are complementary. If the \(Q\) arc enters \(w\), join the prefix of \(P\) at \(w\) to the suffix of \(Q\) there. The suffix starts after the last conflict. If both arcs leave \(w\), the same splice keeps the last conflicting arc of \(Q\) but drops the sole conflicting arc of \(P\) in that block.

In the remaining configuration, write the \(P\) arc as \(z\to w\) and the \(Q\) arc as \(w\to\bar z\). Reverse and complement the suffix of \(P\) to obtain a path \(\bar a\leadsto\bar w\). Follow it by the matching counterpart \(\bar w\to\bar z\) and the suffix of \(Q\) from \(\bar z\) to \(b\). These requirements are compatible by the choice of last conflict. This would yield \(\bar a\leadsto b\), contrary to feasibility of the all-off assignment at that phase.

The sign restriction on the target matters. On a single queried pair \((A,B)\), use \(s\to A,\ t\to A\) and \(B=y\). The even projection is \(s\to y,\ t\to y\). The odd projection is \(y\to\neg s,\ y\to\neg t\). Each phase permits the all-off assignment and also \(s=t=1\). Combining \(s\to y\) from the even phase with \(y\to\neg t\) from the odd phase would give a false inference.

The Lean companion verifies the local projections and the wire equation. The closure proof, linear-system reduction and path composition are text proofs. [Lean source](CoherentPhaseGates.lean)
