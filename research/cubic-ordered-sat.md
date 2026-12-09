# Shared SAT readout at joint degree three with the input in the state

For every language in \(\mathsf{NP}\), there is one uniformly described safe graph per input length \(n\) on \(8\cdot 2^n\) numerically ordered states, with deterministic nondecreasing transitions. The binary layer address has polynomial length, and each transition output bit has exact multilinear degree at most three over \(\mathbb F_2\) jointly in the layer and state bits. One fixed layer, with state address consisting of the input and three constants, gives the answer in every coherent cut. Hardwiring one input gives a safe graph on eight states of the same degree.

## Scan a quadratic certificate

Write the state as \((X,G,U,V)\), with the input \(X\) as the high field, and \(G,U,V\) as successive low bits. Every map preserves \(X\). For a fixed verifier at input length \(n\), a candidate \(w\) consists of the witness and one bit per gate of its proposed trace. A system \(P_i(X,w)=0\) of quadratic gate tests and a linear acceptance test describes valid certificates. For example, fan-in-two AND can use \(y+x_1x_2=0\). Correct gate values are unique for each witness.

The clock fields in decreasing significance are \(q,w,\alpha,\beta,r\). The first bit \(q\) distinguishes the two scans. The two phase bits \(\alpha,\beta\) are followed by the entire Boolean challenge cube \(r=(r_0,r_1,\ldots,r_h)\), where \(h\) is the number of equations. Set
\[
 B=1+q,\qquad Q(X,w,r)=\sum_{i=1}^h(r_i+r_0)P_i(X,w).
\]
The first and last challenge addresses have \(Q=0\). The challenger sees all coefficient vectors, since setting \(r_0=0\) visits every tuple of the remaining bits. Thus a candidate is valid exactly when no challenge has \(Q=1\).

Use the following update over \(\mathbb F_2\):
\[
\begin{aligned}
 G'&=G+\alpha\bigl(G+GU+B(G+U)\bigr),\\
 U'&=(1+\alpha)\bigl(UV+(B+\beta)(U+V)\bigr)+\alpha(1+B),\\
 V'&=B+Q.
\end{aligned}
\]
Every coordinate has joint degree at most three. The quadratic part \(UV\) is common to AND and OR, so switching between them multiplies the selector by the linear term \(U+V\). The same fact applies to \(GU\).

For fixed clock and \(X\), if \(\alpha=0\), the output preserves \(G\), the middle bit is AND or OR on the input pair \(U,V\), and the bottom bit is constant. If \(\alpha=1\), the high local bit is AND or OR on the input pair \(G,U\), and both lower outputs are constant. Each pair is adjacent in the numerical state order, so both kinds of map are nondecreasing on all eight states. Different \(X\)'s remain ordered because \(X\) is preserved.

## Both outcomes force the same probe address

At phase \(00\), \(U\) updates by OR when \(B=1\) and AND when \(B=0\). The first challenge stores \(V=B\) for the next step, so the preparation sets \(U=B\) irrespective of its initial value. Once set it stays at \(B\) throughout this phase. There are at least two challenge slots, and the last also leaves \(V=B\).

At phase \(01\), the operations are reversed. The first transition consumes the last neutral scratch value of the preparation phase. Thereafter \(U\) consumes each challenge with a one-step delay, except for the last challenge, which has \(Q=0\) anyway. A mismatch makes \(U=1+B\), which is absorbing during this phase. If all challenges pass, \(U=B\).

In the two phases with \(\alpha=1\), \(G\) updates by OR when \(B=1\) and AND when \(B=0\). The first step sets \(G=B\) when the candidate is valid and preserves \(G\) otherwise. It also sets \(U=1+B\), so all further steps of these phases preserve the new \(G\). At the last slot \(V=B\).

Start each \(X\) block at local state \(000\) and take as forbidden at the terminal layer exactly those states with \(G=1\). The first scan uses \(B=1\), so its finishing \(G\) is the verifier's answer \(A(X)\). Its finishing \(U,V\) are \(0,1\). At the first layer of the second scan probe \((X,1,0,1)\). The second scan uses \(B=0\), clearing \(G\) if it sees a valid certificate. For \(A(X)=1\) the actual start reaches this probe and the second scan clears its \(G\). For \(A(X)=0\) the actual start has \(G=0\) throughout, while the probe keeps \(G=1\) to the forbidden finish. Thus every actual start is safe and every coherent cut labels the probe by \(A(X)\). The decoder and probe require only the verifier's circuit.

Both constructions use degree three. For the converse under \(\mathsf P=\mathsf{NP}\), each queried suffix stays in a fixed eight-state block. The monoid of ordered maps on eight states is finite and aperiodic, so each product language has a fixed star-free expression. Evaluating that expression on a circuit-indexed suffix uses a fixed number of quantifiers over binary split addresses with polynomial-time letter tests, hence lies in the polynomial hierarchy. Under \(\mathsf{NP}\subseteq\mathsf{P/poly}\) the same argument gives a universal polynomial bound on cut sizes for this block-preserving class. The shared construction gives the reverse nonuniform implication for a universal bound, since the input appears as a direct part of the state address. The local calculation, monotonicity, and scan boundary identities are checked in Lean. The full clock reduction and complexity implications are proved in text. [Lean](CubicOrderedSat.lean) · [Axiom audit](cubic-ordered-sat-audit.log)

## A lexicographic trajectory variant

For a single scan, take \(B\) to be a designated bit of the witness instead of \(1+q\). Both remain affine clock functions. The same degree-three transition and scan argument then overwrite \(G\) with that bit exactly for a valid witness. In lexicographic witness order, with all trace bits below the witness bits, the final value of \(G\) is the designated bit of the lexicographically greatest accepted witness, with default zero. This gives a \(\Delta_2^{\mathsf P}\)-complete trajectory readout on this family by the standard lexicographic transcript reduction. The two-scan coherent forcing argument uses the fixed upward and downward polarities.

[Finite scan replay](check-sat-scans.py) · [Output](sat-scans-replay.log)

For the lexicographic optimization source, see [Krentel, The Complexity of Optimization Problems](https://www.sciencedirect.com/science/article/pii/0022000088900396).
