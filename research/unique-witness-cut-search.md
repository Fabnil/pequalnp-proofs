# Small-cut synthesis and monotone feasibility

Use the [four-state unique-witness clock](shared-witness-cut-cost.md) with saturated shifts and identity, start 1, forbidden state 3 and full product of rank three. Each block has two scans of the same public candidates. On the support of an accepting witness, state 2 is reached in the time window between the two events. Outside that window it leads to 3. Lean checks the forced labels across the entire window and the recovery of the witness from threshold queries. [Lean](UniqueWitnessWindow.lean) · [Axiom audit](unique-witness-window-audit.log)

## Uniform synthesis with a known small cut

For supplied-instance synthesis take a single block with \(V(y)\) a CNF promised to have at most one satisfying assignment. Every promised clock has an \(O(q)\)-gate cut, by hardwiring the witness if present. The [letter selector](shallow-defect-one-cuts.md) uses one NOT with dual-rail candidates, preserving the promise. A polynomial-time compiler for these promised clocks gives a polynomial-time unique satisfiability algorithm. Conversely a promise-UniqueSAT decision procedure finds the witness by prefix restrictions, all of which preserve uniqueness, and writes the small cut. A deterministic compiler on this small-cut promise therefore puts SAT in RP by the Valiant–Vazirani reduction. Given each isolation output, retrieve a candidate witness and verify it against the formula, treating malformed or late compiler outputs as rejection. Isolation has inverse-polynomial success probability, and witness verification handles outputs outside the uniqueness promise. [Valiant and Vazirani](https://ics.uci.edu/~vazirani/ValVaz.pdf)

## An \(\mathrm{AC}^{0}\) decoder with a feasible monotone cut

Fix a monotone Boolean function \(f(x)\) computed by a polynomial-size ordinary circuit. Use a CNF that accepts exactly the encoding of the circuit's gate values when \(f(x)=1\). Prepend the \(n\) bits \(\neg x\) to the witness, enforced by local clauses. The accepting witness value is strictly decreasing along each strict bitwise increase \(x<x'\) with \(f(x)=f(x')=1\). The prefix \(\neg x\) determines this comparison with arbitrary gate bits in the tail.

Scan the suffix in reverse witness order. Keep the binary layer fields \((L,x,p,y)\), with one change to their encoding. For \(p=0\), \(y\) is the numerical slot. For \(p=1\), \(y\) is the bitwise complement of the numerical slot. Thus the unique \(D\) in a true block occurs at numerical suffix slot \(2^q-1-w(x)\), and at coded slot \(y=w(x)\). The two valid \(L=1\) codes remain unchanged. The three-letter graph is still safe and has exact rank three. The decoder on coded slots uses the same verifier \(V\), since both kinds of event have \(y=w(x)\) in their respective fields. A relation on two encoded time addresses can decode and re-encode the time by conditional bitwise complementation and test binary increment. These operations have polynomial-size constant-depth circuits.

The active interval at state 2 now reads
\[
 B(x,p,y)
   =f(x)\land\bigl([w(x)<y]\lor(p\land[w(x)\le y])\bigr).
\]
This function is monotone in all its inputs. On positive \(x\)-inputs, higher \(x\) decreases the threshold, and higher \(p\) weakens the inequality. Bitwise increases in \(y\) increase its numerical value. A false \(x\)-input always gives zero. Write \(b_1,b_0\) for the two bits encoding \(3-s\). An explicit globally monotone cut predicate is
\[
 b_1\lor \bigl(b_0\land(B(x,p,y)\lor (L\land y_0))\bigr).
\]
It chooses the downward interval through state 1 at the final boundary because \(p=y=0\) there. It chooses the downward interval through state 2 at the terminal layer. Within the blocks it agrees with the active-interval rule. Consequently a monotone cut exists. The ordinary cut size is polynomial because the gate values and \(\neg x\) are available from a polynomial-size witness circuit.

The midpoint probe uses state 2 and coding \((0,x,1,1^q)\). Pinning these constant ports of any monotone cut circuit leaves a monotone circuit for \(f\), with at most two shared constant gates added. Bipartite perfect matching on \(v+v\) vertices has \(n=v^2\) input bits, is in P, and needs \(2^{v^{1/3-o(1)}}=2^{n^{1/6-o(1)}}\) monotone gates. This gives an unconditional superpolynomial cut lower bound in the monotone circuit model, with a polynomial ordinary cut, constant chain width, and a polynomial-size AC0 decoder. [Cavalar, Göös, Riazanov, Sofronova and Sokolov, Theorem 1](https://arxiv.org/abs/2507.16105)

The encoding is material for full monotonicity across the time ports. In an ordinary forward suffix code, the initial suffix slot with \(y=0\) has forced label one on true \(x\), while any valid slot after its \(D\) has forced label zero. The reflected code reverses just that order. With ordinary binary time and the reversed suffix enumeration, \(B\) is still monotone in the \(x\) ports for every fixed scheduling field. So the probe lower bound also applies to circuits that permit arbitrary gates on scheduling-only signals and preserve monotonicity on the exposed \(x\) ports. A finite such cut follows by selecting a separate monotone \(x\)-circuit for each non-exposed field assignment.
