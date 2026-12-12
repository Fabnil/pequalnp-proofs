# Parity cuts when three-state letters have adjacent images

Use the chain \(0<1<2\), start 0 and forbid 2. Write a letter by its three outputs. Suppose the full product has rank at least two, and no rank-two letter has image \(\{0,2\}\). The allowed tables are identity and
\[
011,\quad 001,\quad 122,\quad 112.
\]
The tables \(001,122\) are called switches. Let \(P(t)\) be the parity of switch positions strictly before layer \(t\).

**Theorem.** There is one bit \(b\), shared across the entire word, such that
\[
c(t,q)=[q=0]\lor([q=1]\land(b\oplus P(t)))
\]
is coherent. If the trajectory from 2 ends at 2, the choice \(b=1\oplus P(L)\) is valid, including for an identity word. After any nonidentity edge has been read, every coherent cut has this same label at state 1 under the terminal trajectory promise. Before the first nonidentity edge the claim of forced labels can fail.

## Finite proof and the first-edge exception

The full rank promise means that the trajectories from 0 and 2 are distinct at every layer. After any nonidentity edge their pair is the full image of that letter. The two allowed images are \(D=(0,1)\) and \(U=(1,2)\), and compatibility requires the next active map to be injective on the current image. The table \(011\) preserves \(D\) and merges \(U\). The table \(112\) preserves \(U\) and merges \(D\). At a compatible occurrence, \(122\) maps \(D\) to \(U\), and \(001\) maps \(U\) to \(D\). Thus the image bit changes exactly at switches. For the first active edge the input image is virtual. Choose the unique adjacent pair on which that edge is injective. Its images under the edge equal the images of the actual extreme starting states. All earlier edges are identities, so the selected initial label stays constant up to that first edge and includes state 0. This virtual initial image contributes just the single bit \(b\), independent of the query address.

The specified cut is the downset through the virtual lower point. A compatible map sends that point to the next virtual lower point, so monotonicity of the map proves edge coherence. The label excludes 2 at every layer. If the upper trajectory ends at 2 and there is a first active edge, the final pair is \(U\), so \(b\oplus P(L)=1\). If there is no active edge, the choice \(b=1\) is coherent. From the first active edge onward, state 1 is either the reached low point or the high point on the forbidden trajectory. This proves both forced values for every coherent cut. In the single-letter word \(112\), state 1 at time zero is free: the cut can accept only 0 initially, or it can also accept 1. Both cuts may accept 0 and 1 after the update.

## Application 1. Exact arithmetic and gate counts for the clock

Let \(k\) include all layer bits, so every valid layer has \(t<2^k\). On the listed tables the switch indicator is the complement of the low binary bit of \(f_i(1)\). Consequently only one bit of the decoder at one fixed state needs the following structure. Suppose its switch indicator is supplied as a multilinear \(\mathbf F_2\) polynomial on the \(k\) clock bits with \(s\) nonzero monomials and degree at most \(d\). This is a syntactic condition on the supplied decoder for that bit. One may also recover the coefficients by \(\sum_{j\le d}\binom kj\) evaluations under an explicit promise of algebraic degree at most \(d\).

Use least-significant coordinates numbered \(0,\ldots,k-1\). For a monomial with support \(S\), if all coordinates are in \(S\), its parity on \([0,t)\) is zero. Otherwise let \(j\) be the least coordinate missing from \(S\). The parity is exactly
\[
t_j\prod_{i\in S,\ i>j}t_i.
\]
Indeed the binary prefix \([0,t)\) consists of one dyadic cube for each one-bit \(j\) of \(t\). In that cube the bit \(j\) is set to zero and all lower bits are free. A monomial's sum on a cube vanishes unless its support contains all free bits and omits the fixed-zero bit \(j\). Only the least missing bit can qualify. Equivalently, pair consecutive addresses. A marked low bit removes the low bit from the monomial and recurses on the number of complete pairs. An unmarked low bit cancels every complete pair and contributes exactly the possible last unpaired address.

Thus the prefix parity needs at most \(s\) monomials. Computing each of them needs at most \(d\) AND gates, and an XOR costs four AND/OR/NOT gates. With the two state bits the cut uses at most \(s(d+4)+O(1)\) gates, independent of the unary horizon. The compiler scans the supplied supports. Under the terminal promise it computes the initial bit by the same polynomial at the one constant endpoint \(L\). Otherwise the proof uses one advised bit per graph, determined by the first active map, which for arbitrary succinct words may require a search. There is no advice indexed by \(t\). If the input decoder only has \(k-1\) bits because the horizon is a power of two, guarding its polynomial by a zero leading bit extends it to the layer arity with at most twice as many monomials.

For a dense switching example of sharp ordinary gate order, take \(n\ge1\), and use the first \(2^{n+1}\) edge slots as pairs whose addresses are \((0,x,j)\) with \(x\) an \(n\)-bit field and \(j\in\{0,1\}\). When the parity of \(x\) is one, use \(122\) then \(001\) in that pair. Otherwise use two identities. Append a single \(122\) edge, at address \((1,0^n,0)\). The switch indicator on every actual edge is the affine bit \(t_{n+1}\oplus\bigoplus_i x_i\). There are \(2^n+1\) switches. The terminal upper point is 2, and at the fixed state-1 probe just after the first edge of each pair, every cut computes parity of \(x\). Prior to the first switch the first active letter is \(122\), so the early zero probe is also forced by its forbidden suffix. The graph at each length is common to all \(x\), and the probe only wires \(x\) to its address field. The algebraic upper bound gives \(O(n)\) gates. Each of the \(n\) inputs is essential to the probe, so any fan-in-two circuit uses at least \(n-1\) binary gates in its output cone. This proves linear ordinary cut size despite exponentially many switches.

## Application 2. A local oracle obstruction for independent OR queries

Suppose each letter is selected by a deterministic decision tree of depth at most \(d\) on an independent raw flag table \(z\). Reads may be adaptive. Suppose *every* raw table gives a word in the stated rank and alphabet class, using the same horizon. For any fixed position its switch indicator has multilinear degree at most \(d\) over \(\mathbf F_2\). Thus for any two fixed probe addresses, the canonical labels' XOR has degree at most \(d\). The shared bit cancels, even if the bit may depend arbitrarily on the full raw table. The result does not need the terminal-trajectory promise. With that additional promise the advice-free formula \(c(t,1)=1\oplus P(L)\oplus P(t)\) gives the same degree bound for a single forced probe.

In particular no such construction with \(d<N\) can force two state-1 probes to output OR on two independent blocks of \(N\) flags each. If all cuts are correct at the proposed probes, the parity cut is correct too, including on tables for which a probe precedes the first switch. Over \(\mathbf F_2\), OR has the full-degree term in \(1\oplus\prod_{i=1}^N(1\oplus z_i)\), and the two disjoint full-degree terms cannot cancel in their XOR. The construction may not move the two probe addresses with the raw table. The full-cube promise is essential: with at most one mark per block, OR already has the degree-one extension given by parity. This is an oracle-locality obstruction and makes no claim on ordinary unrestricted decoders for SAT.

## Verification and relation to prior work

[ThreeStatePairParity.lean](ThreeStatePairParity.lean) verifies the alphabet classification, adjacent pair transport, coherent cut, the terminal normalization, both forced cases after activation, cancellation of the common bit, and the free preactivation example. [BinaryPrefixParity.lean](BinaryPrefixParity.lean) verifies the exact monomial prefix formula in its recursive form, including all addresses. The degree and size consequences are written arguments. The earlier three-state endpoint algorithm handles arbitrary three-state tables for an affine-profile decoder with a single quadratic channel. The adjacent-image restriction gives the parity identity for arbitrary decoder circuits and a gate bound from just the middle-state output bit. [Earlier endpoint algorithm](three-state-log-profile-polynomial.md)
