# Arbitrary circuit evaluation in a static ordered quadratic graph

Given a fan-in-two Boolean circuit \(G\) on \(n\) bits with \(m\) gates and depth \(D\), construct a safe ordered graph on a full binary numerical chain with \(O((n+m)(D+2))\) state bits and horizon \(D+2\). Every transition is the same numerically nondecreasing map, of exact joint degree at most two over every field. Its decoder has a constant number of Boolean gates per output bit. The start predicate is a width-three CNF, and the taboo predicate reads one bit. For each \(x\in\{0,1\}^n\), the probe has layer 1 and a fixed low field independent of \(x\). Every coherent cut at that probe agrees with \(G(x)\).

This yields all of \(\mathsf{P/poly}\) under projections to the high probe bits. The start predicate permits accepting traces as starting states. The earlier [formula compiler](quadratic-formula-forced-cuts.md) uses an unconditional low-field start per high field.

## Packets of circuit values

Use AND, OR, NOT and constants, expanding another finite binary basis at constant-factor cost if necessary. The high field \(x\) is unchanged. Below it arrange low-field blocks \(E_0,E_1,\ldots,E_{D+1}\) from the most significant down, followed by an extra workspace \(W\) of \(m\) bits. The bit in \(E_0\) is an enable flag \(e\). Block \(E_1\) has the flag and \(n\) input slots. Each later block contains the same fields as its immediate predecessor plus one field per gate at the next circuit depth.

One application of the fixed map \(F\) sets \(E_0=1\), sets \(W=0\), and transports each source block into its successor. Each transport copies every source bit in order to the highest positions of the successor block. It appends the new values below those copies:

- For \(E_0\) to \(E_1\), the new values are \(e x_i\) for all \(i\).
- For a gate phase, AND and OR append \(uv\) and \(u+v-uv\). A NOT gate appends \(e(1-u)\). Constant gates append zero or the flag.

The gate sources are packet fields, including the snapshot of \(x\) in the input slots. After the input snapshot no gate reads the high field directly. If a gate output is also the output of \(G\), retain it through all later packet copies. If \(G\) has depth zero, read the appropriate input slot or use a depth-one constant gate.

For a zero source block every new bit is zero, regardless of the high field. For a packet enabled by flag one, the fields are exactly the indicated circuit values. All polynomial formulas give Boolean values on the entire physical cube, including source blocks unrelated to any circuit computation. Their total degree is at most two and they have constant-size Boolean circuits per row.

For fixed \(x\), compare two raw low states at their first differing block. If that block is \(E_j\) with \(j\le D\), all earlier output blocks agree. The first difference in the successor \(E_{j+1}\) is inside the copied high fields and keeps its original sign, independently of any appended bits. If the only differences are in \(E_{D+1}\) and \(W\), they are ignored. Thus \(F\) is nondecreasing within each fixed \(x\) block. Across high fields the preserved \(x\) field determines the order. This verifies order on all raw states.

There are \(D+2\) packet blocks, each with at most \(n+m+1\) bits, and an extra \(m\)-bit workspace. The row table, including bit indices, has length \(O((n+m)(D+2)\log(n+m+2))\). The transition circuit uses constant depth.

## Safe endpoints and the probe

In a start state all packet blocks are zero. The workspace \(W\) contains an accepting circuit trace for the high \(x\). Each gate equality on its output and at most two inputs has a constant-size width-three CNF, and one unit clause requires the output to be one. The packet-zero tests are additional unit clauses. The verifier uses the trace only in the start predicate. The probe has no trace, computed gate outputs, or other advice.

The first transition discards the workspace. It puts flag one in \(E_0\) and zero in every other low position, since all source blocks were zero and their appending rules preserve zero. This is the probe for the high field \(x\), at layer 1. At the horizon \(D+2\) the oldest packet, seeded at this probe, occupies \(E_{D+1}\) and contains the output \(G(x)\). Later seeds are in earlier blocks and cannot affect the indicated bit. The terminal forbidden set consists of states with this output bit zero.

- If \(G(x)=1\), the true gate trace provides a start reaching this probe. Forward closure forces every coherent cut to accept it.
- If \(G(x)=0\), the suffix starting at the probe reaches the forbidden set. Forward closure and avoidance of the forbidden set force every coherent cut to reject it.

Every actual start has a correct accepting trace, so its terminal output is one. This establishes safety. A nonempty start set can always be arranged by adding one high input \(d\) and replacing \(G(x)\) by \(d\lor G(x)\), fixing \(d=0\) in the original probe projection.

## Exact complexity for static quadratic graphs

Take one circuit for each input length of a \(\mathsf{P/poly}\) family. The same graph works for all inputs at that length. The query transformation fixes the layer and every low bit and leaves the high bits as the original input. Thus a polynomial size bound for coherent cuts over a circuit basis closed under restrictions would put \(\mathsf{P/poly}\) inside the corresponding nonuniform class.

For the converse inclusion on forced labels, the canonical suffix-safe cut accepts a vertex exactly when its deterministic suffix avoids the taboo predicate. With polynomial horizon and polynomial-description transitions and terminal predicate, evaluate it by iteration in polynomial time. This also applies to binary horizons and degree-two time-independent ordered decoders by the [quadratic iteration bound](quadratic-state-iteration.md), which stabilizes each orbit in \(O(s^2)\) steps for \(s\) state bits. Any vertex forced across all coherent cuts agrees with the canonical cut. Consequently restrictions of forced labels in this static class have exactly the nonuniform expressive power \(\mathsf{P/poly}\), for polynomial-description families and polynomial-size probe projections.

Evaluating the terminal bit of a named trajectory in the polynomial-horizon promise version is \(\mathsf P\)-complete under deterministic logspace reductions. Use Circuit Value as the source, place the assignment into the high state bits, build the packet map, and designate the oldest packet's output at the horizon. The packet rows can be listed in logspace by using one gate per stage in the given topological order. This version still has polynomial state length and horizon. Including the trace-check start gives the same completeness for the promised forced-label problem on safe graph descriptions. This is hardness of computing a value from a description. A polynomial-size unrestricted cut follows by iteration. [Ladner's Circuit Value theorem](https://cir.nii.ac.jp/crid/1360292620927015040)

The rank profile is independent of the gate values. Fix \(x\) and apply \(F\) \(k\ge1\) times. The first \(k\) packet blocks, when present, are determined by \(x\). Each later block \(E_j\), \(j\ge k\), contains an injective transport of the distinct original \(E_{j-k}\), because each phase retains the entire source packet. The workspace is discarded. Thus the rank is
\[
 \bigl|\operatorname{im}(F^k)\bigr|
   =2^{\,n+\sum_{i=0}^{D+1-k}|E_i|},
\]
with an empty sum when \(k\ge D+2\). In the Circuit Value reduction all assigned inputs can instead be hardwired as constants. With no high field the named trajectory remains \(\mathsf P\)-complete even though the full product rank is exactly one. For the safe forced-label reduction, retain a single high bit \(d\), use \(d\lor G(\text{assigned constants})\), and probe at \(d=0\). Accepting trace starts always exist at \(d=1\), the full product rank is exactly two, and the forced-label problem remains \(\mathsf P\)-complete.

## An exponential lower bound for parameter-monotone cuts

For monotone \(G\), a genuine coherent cut that is monotone in \(x\) exists. Add auxiliary within-layer edges that replace \(x\) by any coordinatewise larger \(x'\) while retaining every low bit. Take the set of vertices reachable from the original starts using original edges and these extra edges. It includes starts, is forward closed, and is monotone in \(x\). It avoids taboo: the oldest packet snapshots \(x\) exactly once as \(E_0\) moves to \(E_1\), and thereafter circuit gates use only the packet fields. Along an enlarged path this snapshot is some \(x'\ge x_0\), where \(G(x_0)=1\) was certified at the allowed start. The terminal output is \(G(x')=1\) by monotonicity, irrespective of subsequent changes to the high field.

Every coherent cut, including this class of cuts, restricts to \(G(x)\) at the probe. Restrict the circuit basis by requiring syntactic positivity in the high field: in negation normal form only positive literals of \(x\) may appear. Equivalently one can use a De Morgan circuit with internal NOT gates and require that each occurrence of a high-input bit has positive polarity in the negation-normal representation produced by pushing negations through its gates. The usual dual-copy transformation increases DAG size by at most a constant factor. The layer and low-state variables may occur with either polarity. Fixing those inputs to the probe constants leaves a monotone AND/OR circuit for \(G\).

As a concrete example, take the monotone 3Xor-Sat family, where each input bit adds a ternary linear equation over \(\mathbb F_2\) and the output is one when the resulting system is unsatisfiable. It has polynomial-size \(\mathsf{NC}^2\) circuits but needs monotone circuit size \(2^{N^{\Omega(1)}}\) for \(N\) input bits. The pipeline uses polylogarithmic horizon for that family. Thus parameter-monotone coherent cuts exist, but every syntactically positive circuit cut needs \(2^{N^{\Omega(1)}}\) gates. Tardos's original monotone separation in \(\mathsf P\) alternatively supplies a \(2^{N^{1/6-o(1)}}\) lower bound on a family with polynomial horizon. Both bounds are superpolynomial in the graph description as well. [Göös, Kamath, Robere and Sokolov, Theorem 1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2019.38) · [Tardos](https://www.cs.cornell.edu/~eva/Gap.Between.Monotone.NonMonotone.Circuit.Complexity.is.Exponential.pdf)

The bound tolerates negating a small number of high inputs. If a cut circuit of size \(s\) in negation normal form uses negative literals only on a set \(K\) of \(k\) high inputs, fix the probe and then substitute every \(a\in\{0,1\}^{K}\) into a copy of the circuit. The result \(G(x_{\bar K},a)\) has a monotone circuit of size at most \(s\). Since \(G\) is monotone,
\[
 G(x)=\bigvee_{a\in\{0,1\}^{K}}
   \left(\bigwedge_{\substack{i\in K\\a_i=1}} x_i
         \;\wedge\; G(x_{\bar K},a)\right).
\]
The term for \(a=x_K\) gives equality in one direction, while every active term uses \(a\le x_K\). With fan-in two this converts the cut restriction to a monotone circuit of size \(O(2^k(s+k+1))\). A monotone lower bound \(M\) therefore gives \(s\ge\Omega(M/2^k)-O(k+1)\). This parameter counts high variables with negative polarity after normalization. Negations on the layer and scratch fields are unrestricted.

The Lean file checks lexicographic order for whole-block copies with arbitrary appended rows, preservation of that order across a shift of all blocks, and the abstract forcing implications of the accepting trace and evaluated suffix. The construction, complexity classifications, and application of the circuit lower bound are written proofs. [Lean](QuadraticPacketOrder.lean) · [Axiom audit](quadratic-packet-order-audit.log)
