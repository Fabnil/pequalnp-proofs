# Evaluating polynomial-width signed clock arithmetic

The [signed carry packets](dense-cubic-bidirectional-arithmetic.md) implement additions and subtractions of a supplied clock bit in a common logical work range. When the guard is independent of work, signed motion still has a deterministic polynomial-time evaluator at polynomial physical width, even when upward and downward moves cancel across an exponentially long word.

Let \([L,R)\subseteq[0,2^n)\) be a literal binary interval. The work value \(u_t\in[0,W]\) obeys
\[
u_{t+1}=u_t+(-1)^{s(t)}q_t,
\]
where \(s\) is affine in the address and \(q_t\) is given by an explicit Boolean polynomial of fixed degree \(D\). The guard can be fresh or written at the previous address. For the delayed convention supply the initial bit. The range is promised at every visited boundary. The input includes both polynomials, the interval, the initial work and the work bound. Every requested prefix's endpoint is computable in time polynomial in the description and in \(W+1\).

Compute the signed displacement modulo the least power of two \(2^h>2W\). The actual displacement has a unique representative between \(-W\) and \(W\). In the delayed convention first evaluate the initial contribution explicitly. The other plus and minus indicators are products of the feed and one sign literal. Reindex a delayed feed by its writing address and partition the increment of that address by the position of its least zero bit. On each part all the shifted coordinates are fixed, unchanged or complemented. Combine with an aligned dyadic cover of the interval. The number of resulting subcubes is polynomial, and on each the event indicators have degree at most \(E=D+1\).

The weight of a degree-at-most-\(E\) Boolean polynomial on \(q\ge1\) free bits is divisible by \(2^{\lceil q/E\rceil-1}\). Expand the integer sign \((-1)^f\) as a product of the factors \(1-2M\) for monomials \(M\) of its ANF. In the weight \((2^q-\sum(-1)^f)/2\), a choice of \(j\ge1\) monomials with union of size \(a\) contributes a signed power of two with exponent \(j-1+q-a\). Since \(a\le\min(q,Ej)\), this is at least \(\lceil q/E\rceil-1\). The same argument includes the constant monomial. [Reed–Muller divisibility and stack replay](streamed-cubic-comparison.md#exact-replay-bound-for-fixed-degree-stack-commands)

For each subcube with \(q\ge E(h+1)\) both weights vanish modulo \(2^h\). Otherwise directly evaluate up to \(2^{E(h+1)}=O_E((W+1)^E)\) addresses. Subtract the resulting residues, recover the signed displacement, and add the initial work. This gives the exact endpoint without following each move.

For the cubic signed carry packets the consumed guard is a polynomial on the preceding packet address with its last slot bits fixed. The alternating sign is affine. At a micro-address the full state is reconstructed by decoding its preceding boundary and directly replaying at most one packet. For a polynomial-width safe layered graph whose starts satisfy the compact-code promise, enumeration of starts and prefix evaluation yield the reachable-set cut in deterministic polynomial time. Fixing the graph description in the evaluator gives a polynomial-size circuit across its indexed layer and state addresses.

## One fixed threshold of the work value

The signed packet can also XOR its delayed guard with a fixed output work bit. Suppose this bit is one threshold \([u\ge T]\) on the entire legal range. In each sign the clock then selects one of the two half-chains whose states move in that direction. In this restricted state-dependent model the endpoint for polynomial work width is in \(\mathsf{FP}^{\mathsf{NP}}\), for an explicit fixed-degree clock control.

Group the logical moves into pairs with minus first and plus second. Up to the initial and terminal partial pairs, both guards in a pair are written at the two slots of a single binary writer block. Thus the two side selectors are degree-bounded ANFs on the pair index, obtained by fixing the low slot bit. Describe a work value by its side of the threshold and its distance \(d\) to the nearest of the two middle states \(T-1,T\). Four paired operations are possible, as is seen by composing the two conditional unit shifts:

* Minus in the lower half and plus in the upper half increases \(d\) by one and retains the side.
* Minus in the upper half and plus in the lower half decreases positive \(d\) by one. At \(d=0\) it keeps distance zero and sets the side to upper.
* Minus and plus both in the upper half change the side from upper to lower at \(d=0\), leaving all other values fixed.
* Minus and plus both in the lower half give the identity.

These identities concern the unbounded two-sided walk and agree with the packet under its promised in-range trajectories. In particular, the third pair implements the single downward move \(T\mapsto T-1\). With the opposite pairing, the single upward move is \(T-1\mapsto T\). Pairing minus first is used for the following algorithm so that the writing addresses share a binary block.

Let \(E\ge1\) bound the degrees of the outward and inward pair indicators, at most twice the control degree if it is positive. Choose \(h\) with \(2^h>W\) and tile the pair clock with aligned blocks of size \(2^{E(h+1)}\). Each full tile has net outward-minus-inward weight \(\Delta\) divisible by \(2^h\), by the same weight calculation. Each partial tile and any individual full tile can be replayed in polynomial time. A tile with \(\Delta>0\) would raise distance by more than the range bound, since clipping an inward step at zero can only increase the final distance over its signed sum. Hence the legal full tiles have \(\Delta=0\) or \(\Delta<-W\).

A negative tile produces the same exit state for all admissible entering states. Replay the unbounded distance process from \(d=W\). Its net attempted displacement is below \(-W\), so an inward step clips at zero. Every smaller entering distance is also zero at that clipping, by order of the distance maps, and all sides are overwritten to upper. The result of the last negative tile can be found with NP queries for a tile in a given range with \(\Delta<0\). A candidate tile is checked by its direct replay. The initial partial tile is replayed if there is no negative tile.

On every zero-net tile the distance is nondecreasing from entry to exit. If the distance stays the same, no inward step clipped, and the side can only be overwritten to lower. Thus after the last negative tile there are at most \(W\) strict distance rises and at most \(W+1\) constant-distance stretches with a side change. Ask by NP search for the first tile that changes the current pair of distance and side. Replay it and continue, then replay the terminal partial tile. This proves the oracle bound. The argument applies to exactly one work threshold. A work tap with several thresholds or changing comparison direction need not have this distance recurrence.
