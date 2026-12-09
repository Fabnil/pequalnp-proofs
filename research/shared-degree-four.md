# Shared SAT readout on sixteen ordered states at joint degree four

For every NP language there is a uniform family with one safe indexed graph per input length, sixteen ordered states, and binary layer addresses of polynomial length. Every transition bit is a multilinear polynomial of total degree at most four in all clock and state bits over F₂. A coordinate projection with constants fixes one probe state and embeds each input \(x\) into a clock address. Every coherent cut evaluated at that probe equals the language bit of \(x\).

The result gives both the uniform and nonuniform complexity equivalences for this fixed-width, degree-four model. A polynomial-time compiler for all safe graphs in the model exists exactly when P = NP. A single polynomial size bound on ordinary Boolean cut circuits for all safe graphs in the model holds exactly when NP ⊆ P/poly.

## Decoder

For a fixed polynomial-time verifier, use a field \(w\) containing a candidate witness and all gate values of a polynomial-size verifier circuit. The circuit has fan-in two AND, XOR and NOT gates. The gate conditions and final acceptance are equations \(P_i(x,w)=0\) of degree at most two. The graph constructor produces these equations uniformly. It does not need an accepted witness.

In a challenge field \(r\), set
\[
Z(x,w,r)=\sum_i (1+r_i)P_i(x,w).
\]
A valid certificate gives \(Z=0\) at every challenge. An invalid one gives \(Z=1\) somewhere, since the complemented challenge vectors include every unit vector. The last challenge is all ones and gives \(Z=0\) for every \((x,w)\). Thus the decoder can check all the equations on consecutive letters using a cubic \(Z\).

Write a state as \(B,A,V,S\), most significant first. Here \(B\) is a permanent forbidden flag, \(A\) is the acceptance bit, \(V\) is the current candidate bit, and \(S\) stores the challenge from the preceding letter. The full binary address of a source layer is \(x,p,q,w,u,v,r\) in that order, most significant field first. The graph runs through every source address. Its transition bit polynomials are
\[
\begin{aligned}
 S' &= Z+1+q,\\
 V' &= (1+u)(1+v)(1+q) + (1+u)v\big[VS+q(V+S)\big]+uq,\\
 A' &= A+u\big[(1+p)\{V(1+A)+q(A+V)\}+pA\big],\\
 B' &= B+pu(1+B)A .
\end{aligned}
\]
Each has degree at most four and a polynomial-size representation. In particular, \(Z\) enters the decoder directly as a clock-only term. A separate low state bit stores it until the next letter, which avoids multiplying it by a phase selector.

For any \((x,p,q,w,u,v,r)\), \(S'\) is constant as a function of the old state. When \(u=0\), the two top bits stay fixed and the new \(V\) is \(1+q\) at \(v=0\), \(V\land S\) at \(v=1,q=0\), or \(V\lor S\) at \(v=1,q=1\). These are nondecreasing within a fixed \(B,A\) block. When \(u=1,p=0\), \(B\) stays fixed and \(V'=q\); the new \(A\) is \(A\lor V\) if \(q=0\) and \(A\land V\) if \(q=1\), nondecreasing in the numerical order of the \((A,V,S)\) suffix. When \(u=1,p=1\), the output upper bits are \(B\lor A,0,q\), and \(S'\) is again constant. These cases prove order preservation for every raw state and every raw clock address.

## Scan and forced probe

At \(p=0\) each candidate \(w\) has a preparation phase \((u,v)=00\), a check phase \(01\), and two commit phases \(10,11\). Preparation sets \(V=1+q\), and its final letter also sets \(S=1+q\). The first check therefore preserves \(V\). Every check after the first processes its predecessor's challenge via \(S\). No failing challenge is lost by this one-letter delay because the final challenge always gives zero. At the end of the check, \(V=1+q\) exactly when \(w\) is valid.

The first commit sets \(A\) by OR with \(V\) for \(q=0\) and AND with \(V\) for \(q=1\), and sets \(V=q\). Repeated commits preserve the updated \(A\). Both commits end with \(S=1+q\). Consequently the phase \((p,q)=00\) sets \(A\) if any candidate is valid, and phase \(01\) clears \(A\) if any candidate is valid. In phase \(10\) or \(11\), the first \(u=1\) letter sets \(B=B\lor A\) and clears \(A\). Once set, \(B\) remains set under every transition.

Start solely at \((B,A,V,S)=(0,0,0,0)\), and forbid all final states with \(B=1\). Every actual input block starts with \(B=A=0\) and returns to \(B=A=0\). If there is a valid witness the first two scans set and clear \(A\). If there is none, they leave \(A=0\). This proves safety for the whole length-shared graph, regardless of the values of the two scratch bits between blocks.

At the first layer of phase \(01\) of block \(x\), query \((0,1,0,1)\). The layer address consists of \(x\), the phase \(01\), and zeros thereafter. Positive inputs reach this precise state from the start, since the end of the up scan has \(V=0,S=1\). For a negative input a path starting at that very state preserves \(A=1\) through the down scan, sets \(B=1\) in phase \(10\), and reaches a forbidden finish. A coherent cut must include the former and exclude the latter by closure along edges. Neither a separate graph for each answer nor a precomputed witness is used. If the vertex index includes a leading bit for the terminal layer, that leading bit is zero at the probe.

## Complexity and checking

For the upper directions, all nondecreasing maps on this fixed chain form a finite aperiodic monoid: every orbit of a letter stabilizes under iteration. Schützenberger's theorem gives a fixed star-free expression for each product language. A succinct interval can be evaluated in its expression by a fixed alternation of quantifiers over binary split points, with polynomial-time letter checks. This computes the canonical reachability cut in PH, uniformly in the graph description and query. Under P = NP it gives a polynomial-time compiler. Under NP ⊆ P/poly it gives polynomial-size cut circuits by hardwiring the graph into the tuple-language circuits. In both directions the matching lower implication follows by specializing the length-shared family above to SAT. [Aperiodic-monoid theorem](https://www-igm.univ-mlv.fr/~berstel/Mps/Oeuvres-Completes/tome06.pdf#page=58) · [Circuit-indexed word framework](https://doi.org/10.1016/0020-0190(96)00096-8)

Lean checks monotonicity on the entire raw sixteen-state chain and the exact formulas for both subphases, for every Boolean choice of phase and challenge. The scan composition and complexity transfer are proved in text. [Lean](LowDegreeOrderedCut.lean) · [Axiom audit](lowdegree-cut-audit.log)

[Finite scan replay](check-sat-scans.py) · [Output](sat-scans-replay.log)
