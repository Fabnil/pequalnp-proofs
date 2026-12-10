# Formula evaluation forced by a fixed ordered quadratic map

Given a fan-in-two Boolean formula \(G\) on \(n\) bits of depth \(D\), construct an ordered deterministic graph using repetitions of a single nondecreasing map on a full binary numerical chain. Its transition bits have joint time-state degree at most two over every field. The decoder description length, the number of state bits, and the horizon are polynomial in \(n+2^D\). At one fixed layer, one fixed low field and the raw \(n\)-bit input as the high field, every coherent cut has value \(G(x)\). The graph is safe for all \(x\).

In particular, every nonuniform \(\mathsf{NC}^1\) family appears by literal projection in the cut of one polynomial-description graph per length. Any restricted cut circuit class closed under such projections inherits all lower bounds for \(\mathsf{NC}^1\) in that class. The chain width is exponential in the number of state bits.

## Controlled translations on a cursor

Use the rank construction's ordered copy maps. A cursor coordinate is the location of the only one bit in a designated low-field block. One phase copies each bit position to a distinct position in a later block, in order. Thus the phase acts on the cursor coordinate as a strictly increasing integer map. Reading an input bit can choose between two such maps, provided all candidate sources for one output position come from the same phase. We specify the phase maps first and justify their embedding on all raw states below.

For a formula \(H\), an integer weight \(w\), and a bound \(R\ge 0\), build a sequence of phases with the following contract: from a cursor at \(0\le a\le R\) such that \(a+wH(x)\ge 0\), it reaches \(a+wH(x)\), advancing one block per phase. The phases may depend on \(H,w,R\), but their choice of output rows does not depend on \(x\) except for the individual literals they read. Write \(P=R+|w|+1\).

For a literal, use one signed translation of size \(w\) conditioned on that literal. For a constant, use one fixed signed translation. A negative result on a raw off-contract coordinate will use the skipping part of the embedding.

Suppose \(H=g(A,C)\) for a Boolean gate \(g\). Let \(K=|w|\), \(Q=R+K+1\), and \(Q'=Q+2K\). Proceed as follows.

1. Use the macros for \(A\) with weight \(Q\) and \(C\) with weight \(2Q\), in that order. They produce \(Qr+a\), with \(r=A(x)+2C(x)\in\{0,1,2,3\}\).
2. For \(0\le v<4Q\), write \(v=Qr+t\), \(0\le t<Q\), and mark it by
   \[
   v\longmapsto Q'r+t+K+w\,g(r\bmod 2,\lfloor r/2\rfloor).
   \]
   For \(v\ge4Q\), use \(v\mapsto v+8K\). This is one fixed table of cursor positions, with no input dependent choice.
3. Use the macros for \(C\) with weight \(-2Q'\) and \(A\) with weight \(-Q'\), in that order. Finally subtract \(K\) by a fixed translation.

To check the mark, for each \(r<4\) its offset \(K+w\,g\) is in \([0,2K]\). Within each group \(r\) the map increases by one. The size \(Q'=Q+2K\) permits the largest possible offset drop between groups. The last marked value is at most \(4Q-1+8K\), so the continuation at \(4Q\) and above is strictly increasing too. Its rightward displacement is at most \(8K\) everywhere, even arbitrarily far beyond the four used groups. This last property avoids a multiplicative blowup in block sizes across all gate occurrences.

On a contracted input, \(t=a\) because \(R<Q\). The first reverse macro subtracts \(2Q'C(x)\) from \(Q'r+a+K+wH(x)\), leaving \(Q'A(x)+a+K+wH(x)\ge 0\). The second subtracts \(Q'A(x)\), leaving \(a+K+wH(x)\ge0\). The final subtraction is safe by the contract. This proves the macro's effect by induction.

For its parameters, assign the two forward calls upper bounds \(R\) and \(R+Q\), respectively. The marked result is at most \(3Q'+R+2K\le 12P\), so use \(12P\) for both reverse calls. Every child parameter \(R_{\rm child}+|w_{\rm child}|+1\) is at most \(20P\). The macro makes four recursive calls and uses two other phases. Consequently a depth-\(D\) macro has at most \(2\cdot4^D\) phases, and all translation magnitudes and mark displacements are bounded by \(8\cdot20^D P+1\). These are polynomial when \(D=O(\log n)\). A logarithmic-depth bounded-fan-in Boolean circuit can be unfolded to a formula of logarithmic depth and polynomial size.

## Embedding the cursor for all input states

Choose an integer \(U\ge1\) that bounds every normal phase's rightward coordinate displacement and every signed translation's absolute amount. With \(L\) phases, allocate low-field bit blocks \(E_0,\ldots,E_{L+1}\), in order from most to least significant. Give \(E_j\) size \(s_j=1+(3U+1)j\). Coordinates within a block increase from least to most significant. The most-significant suffix \(E_0,\ldots,E_{L-1}\) of positions is the copy domain, and the last two blocks are unused as sources.

A normal destination from \(E_j\) is in \(E_{j+1}\) at the phase's nonnegative output coordinate. If a signed shift produces \(u<0\), use \(E_{j+2}\) at coordinate \(s_{j+2}+u\). The underflowing inputs are a lowest prefix, and these destinations are strictly increasing in their original coordinates. They are in the lower block, below the normal arrivals from the same input phase. Normal arrivals into any \(E_k\) have coordinate at most \(s_k-2U-2\), while skipping arrivals have coordinate at least \(s_k-U\). Thus when arrivals from different phases can share a destination block, the skipping arrival from the more significant source phase strictly exceeds every normal arrival from the less significant source phase. Nonconsecutive phases are already separated by the destination block order. For each \(x\), the copy map on the full domain is therefore strictly increasing.

Across all values of \(x\), the disjoint arrival ranges ensure that a given output row has possible sources in only one phase. A mark row is a fixed copy or zero. For a literal shift, its two possible source bits \(Y_0,Y_1\) give the row \((1-x_i)Y_0+x_iY_1\) or the same expression with the two sources switched. An absent source means zero. The whole map preserves the high \(x\) field, and is nondecreasing on every physical state by the ordered-copy construction. Every output bit has degree at most two. Both the number of rows \(O(UL^2+n)\) and the time to list them are polynomial in \(n+2^D\). All graph transitions use this one fixed map.

## Safe graph and both forced labels

For the prefix use the macro for \(G\) with \(w=1\) and \(R=0\), followed by an identity-coordinate phase. From cursor 0 this ends at \(b=G(x)\), at a fixed middle block and layer. The probe uses coordinate 1 in that block. Then use a fixed mark taking \(v=0,1\) to \(2v\) and taking all \(v\ge2\) to \(v+1\). Use the macro for \(G\) again, with \(w=1\) and \(R=2\), so the suffix effect from \(v\in\{0,1\}\) is \(2v+b\). The prefix and suffix have equal phase counts, since the two macros have the same formula tree.

The starts are all high fields with the single low bit set at coordinate 0 in \(E_0\). The taboo condition at the horizon is that the single output bit at coordinate 2 in \(E_L\) is one. The actual start ends at \(3b\), either 0 or 3, so the graph is safe. If \(b=1\), the start reaches the probe. If \(b=0\), the probe reaches the taboo terminal coordinate 2. A coherent cut includes all starts, is forward closed, and excludes taboo endpoints. The value in both cases is therefore forced. Fixing the layer and the entire low field to their probe values leaves only the raw \(x\) bits in a circuit for a cut.

## Consequences and scope

Applying the construction to the Andreev family gives a lower bound \(n^{3-o(1)}\) on De Morgan formula size for every coherent cut in this model, where \(n\) is the number of unfixed probe bits. This lower bound is a function of \(n\), not of the larger total graph description. The projection argument also transfers lower bounds for restricted depth and gate sets when the input function is in \(\mathsf{NC}^1\). Conversely, on this family a polynomial-size unrestricted suffix-safe cut can be obtained by iterating the decoder across the polynomial horizon. These conclusions leave unrestricted superpolynomial size open. [Andreev lower bound and references](https://eccc.weizmann.ac.il/report/2017/091/download/#page=2) · [Earlier five-state formula lower bound](ordered-five-state-formulas.md)

There is a logspace upper bound for suffix-safe cut evaluation in the time-independent copy submodel with an explicit row table and a single taboo bit. Follow that bit's selected source backwards and read the resulting input bit, returning zero if a source is absent. In an ordered partial copy map on \(b\) bit positions with suffix domain, \(p_x(i)\le i\). Indeed the \(b-1-i\) defined positions above \(i\) need distinct positions above \(p_x(i)\). Thus each reverse step either strictly increases the position or hits an unchanging self-copy, and at most \(b+1\) steps are ever needed even for a binary horizon. Row indices and a capped step count take logarithmic space. The programmable cut lower bound therefore applies inside a submodel whose canonical suffix-safe evaluation is in \(\mathsf L\).

The [copy-phase Lean lemmas](CopyPhaseSeparation.lean) and the [safe forced readout](SymmetricCutReadout.lean) check shared parts of the argument. The new Lean checks the order of the rounded-block mark, its raw extension, and the inverse arithmetic for both child calls. The recursive compiler, total size bound and circuit consequences are written proofs. The finite replay checks signed translations and both endpoint computations on nested example formulas. [Lean](FormulaCursorMark.lean) · [Axiom audit](formula-cursor-mark-audit.log) · [Replay](check-formula-cursor.py) · [Output](formula-cursor-replay.log)
