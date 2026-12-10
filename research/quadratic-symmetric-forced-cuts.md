# Symmetric forced labels at joint degree two

Let \(n\ge 1\) and let \(B:\{0,\ldots,n\}\to\{0,1\}\) be supplied as a table. There is a safe ordered graph of description length polynomial in \(n\), on a full binary numerical chain with \(O(n^2)\) state bits, whose \(4n+2\) transitions all equal one map \(F\) of exact joint degree at most two over every field. A single fixed layer and a single fixed low field specify the probe for all high fields \(x\in\{0,1\}^n\). Every coherent cut at that probe equals \(B(\sum_i x_i)\).

For parity this gives a size lower bound of \(\exp(\Omega_d(n^{1/(d-1)}))\) for every depth-\(d\), \(d\ge 2\) cut with unbounded fan-in AND and OR and input negation. Both the transition circuit and the query restriction are small in this same model. The long state chain is exponential in the number of state bits, but the horizon itself is linear.

## One monotone map with a fixed quadratic degree bound

As in the [copy construction for finite-time rank](quadratic-copy-rank-hardness.md), preserve the high \(x\) field. For each value of \(x\), define a partial, strictly increasing map \(p_x\) on low-field bit positions, with domain a most-significant suffix of those positions. Copy an input bit to its position under \(p_x\) whenever this is defined. Set all empty output positions to zero.

This is nondecreasing on all numerical states. In a common high field, if two inputs first differ at a discarded bit then the images coincide, since all less significant bits are discarded too. Otherwise their first output difference is at the copied position of that bit, with the same sign, since \(p_x\) is strictly increasing. Across high fields the unchanged high field determines the order.

Set \(M=2n+1\) and \(L=2M\). Order the low bit blocks \(D_0,\ldots,D_{L+1}\) from the most significant downwards. Within \(D_j\) label its \(s_j\) positions by \(0,\ldots,s_j-1\) in increasing significance. Set \(s_0=1\). To allocate \(D_{j+1}\), set \(s_{j+1}=2s_j+12\) if phase \(j\) is one of the two mark phases defined below, and \(s_{j+1}=s_j+12\) otherwise. The allocation of \(D_{L+1}\) also uses the additive rule. The domain consists of all positions in \(D_0,\ldots,D_{L-1}\), so the two lowest blocks are outside the domain. There are only two doubling phases. Consequently \(s_j\le 4(1+12j)\), giving \(O(n^2)\) low bits.

In each phase \(j\), the following rules send a coordinate \(v\) in \(D_j\) to its designated position. Extend \(B\) by zero on integers greater than \(n\).

- For phases \(0,\ldots,n-1\), translate \(v\) to \(v+x_i\) in \(D_{j+1}\), reading \(i=1,\ldots,n\) in order. Phase \(n\) marks by \(v\mapsto 2v+B(v)\) in \(D_{n+1}\). For phases \(n+1,\ldots,2n\), subtract \(2x_i\), reading \(i=n,\ldots,1\).
- For phases \(M,\ldots,M+n-1\), translate \(v\) to \(v+2x_i\) in \(D_{j+1}\), reading \(i=1,\ldots,n\). Phase \(M+n\) marks by \(v\mapsto 2v+B(\lfloor v/2\rfloor)\) in \(D_{M+n+1}\). For phases \(M+n+1,\ldots,L-1\), subtract \(4x_i\), reading \(i=n,\ldots,1\).
- A subtraction with nonnegative result \(u\) sends the input to coordinate \(u\) in \(D_{j+1}\). For a negative result \(u\in[-4,-1]\), send it instead to coordinate \(s_{j+2}+u\) in \(D_{j+2}\).

Both mark rules are strictly increasing, since \(v\mapsto 2v+\beta(v)\) is strictly increasing for every Boolean function \(\beta\). Within other phases ordinary translations are strictly increasing. On underflow, the skipping inputs form the lowest prefix and map, in their original order, into a more significant portion of the lower block. All normal arrivals in \(D_k\) have coordinate at most \(s_k-9\), and all skipping arrivals have coordinate at least \(s_k-4\). Hence in the only possible overlap of destination blocks from distinct phases, the skipping arrivals from the more significant source phase are strictly above all normal arrivals from the less significant phase. Nonconsecutive phases have disjoint ordered destination blocks. This proves the strict increase of \(p_x\).

The disjoint destination ranges hold for all assignments simultaneously. An output row can therefore have possible source only in a single phase. In a mark phase this is a fixed copy row or zero. In a translation phase, let \(Y_0,Y_1\) be the source bit at \(x_i=0,1\), respectively, interpreting an unoccupied row as zero. The output polynomial is
\[
(1-x_i)Y_0+x_iY_1.
\]
It has degree at most two over every field. Its Boolean circuit is a constant-size multiplexer. The unchanged high fields are identity rows and the decoder ignores the time bits. Listing the rows, with bit indices in binary, takes \(O(n^2\log(n+2))\) bits. The graph supplies \(O(\log(n+2))\) layer bits and the endpoints described next.

## One probe forces the value in both directions

The allowed starts are all \((x,e_{0,0})\), where \(e_{j,v}\) is the one-hot low field with its only one at coordinate \(v\) in \(D_j\). The horizon is \(L\), and a terminal state is taboo precisely when its coordinate 2 in \(D_L\) is one. The probe for \(x\) is \((M,x,e_{M,1})\). In particular, its low field and its layer do not depend on the answer or on any computed function of \(x\).

Let \(S=\sum_i x_i\) and \(b=B(S)\). In the first half the tracked one starts at coordinate zero, reaches tally \(S\), is marked as \(2S+b\), and then returns to \(b\) by subtracting \(2x_i\) in reverse. Every intermediate coordinate is nonnegative. In the second half, from coordinate \(v\in\{0,1\}\), the analogous tally is \(w=2S+v\). The mark uses \(B(\lfloor w/2\rfloor)=b\), giving \(4S+2v+b\). Subtracting \(4x_i\) in reverse returns to coordinate \(2v+b\), again without underflow.

The actual start uses \(v=b\) in the second half and therefore ends at coordinate \(3b\), either 0 or 3. Thus the graph is safe for every \(x\).

- If \(b=1\), the allowed start for \(x\) reaches the probe. By forward closure the probe belongs to every coherent cut.
- If \(b=0\), the probe takes the second-half path with \(v=1\) and reaches coordinate 2, a taboo terminal state. By forward closure and disjointness from the taboo set, the probe is outside every coherent cut.

These statements use only the requirements that a coherent cut includes the allowed starts, is forward closed across edges, and avoids taboo endpoints. No additional correctness requirement on arbitrary vertices is imposed.

## Consequences and check scope

Take \(B(S)=S\bmod 2\). Any depth-\(d\) circuit for a coherent cut restricts to a circuit for parity by fixing its layer bits to \(M\) and every low bit to its probe value. The remaining \(n\) bits are the original input bits. Constants do not increase depth or size. Negation can be pushed to the inputs at a factor-two size cost if needed. Håstad's parity bound therefore gives the claimed \(\exp(\Omega_d(n^{1/(d-1)}))\) for each fixed \(d\ge 2\). The decoder itself has constant-depth, linear gate count in the number of state bits, and unrestricted polynomial-size suffix-safe cuts follow by iterating it \(O(n)\) times. The separation concerns bounded-depth cuts and gives no lower bound against unrestricted circuits. [Håstad exponent, as stated by Oliveira, Santhanam, and Srinivasan](https://eccc.weizmann.ac.il/report/2019/073/download#page=3) · [Independent Lean formalization of the parity bound](https://arxiv.org/abs/2609.24188)

The earlier [Lean copy-phase lemmas](CopyPhaseSeparation.lean) check the ordered separation and unique-source argument in the same coordinate model. The new Lean file checks the mark operation, the half-coordinate identity used in the suffix, the arithmetic of the two readouts, and the forcing argument from safety and closure. The complete reduction and its use of the literature circuit bound are written proofs. [Lean](SymmetricCutReadout.lean) · [Axiom audit](symmetric-cut-readout-audit.log)
