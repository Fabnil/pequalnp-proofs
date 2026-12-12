# Polynomial coherent cuts for full-rank-one reflected carry packets

Consider the [positive wide cubic carry packet](wide-cubic-ordered-compiler.md) and its reflected reversal. A word can interleave these packets in exponentially many blocks, using a bounded-degree Boolean polynomial of the binary packet index to select their types. Either fixed phase order is allowed. If the full product has rank one and the instance is safe, a coherent cut is uniformly computable in time polynomial in the binary state and clock lengths and the explicit decoder size. This holds for any nonempty start set, including the full raw chain, and any terminal forbidden set. In the empty-start case the constant-zero cut suffices.

For selectors that are raw clock bits below the phase bit, the same conclusion follows by a full-state reset in a whole phase block. This covers both polarities and the two phase orientations for \(P\ge8\). The order and work hypotheses include the original two-mode decoder with arbitrary test pads satisfying the scratch conditions below. The theorem also applies if the horizon ends inside a packet.

## State, letters and the interval cut

Write \(P\) for the phase length, \(2^P=4M\), \(M=m2^e\ge4\), and \(N=16mM\). The work is \(X=2mV+mB+T\) with \(0\le V<8M\), \(B\) Boolean and \(0\le T<m\). The full state consists of the work and the scratch suffix. Let \(Q=2M\), so the upper word lies in \([0,4Q)\).

At an ordinary left letter the work is \(\min(2X+y_0,N-1)\), where \(y_0\) is the largest scratch bit. When the input work is at least \(N/2\), the full output is fixed by the clock address. At an ordinary right letter the upper word is
\[
R(V)=
\begin{cases}
V-Q& V\ge 2Q,\\
\lfloor V/2\rfloor& V<2Q .
\end{cases}
\]
The new carry is \(AB\) for \(A=V\bmod2\). The new tail is \((m/2)(A\oplus B)+(1-B)\lfloor T/2\rfloor\). For an ordinary division step the potential \(m(V+B)+(1-B)T\) divides by two with floor. When the output work of a right letter is zero, its scratch output is fixed by that address. This holds in the original right register because a zero work output forces the old \(V=A=B=0\) and \(T\mathbin{\mathrm{div}}2=0\). In particular the active test pads read a fixed tuple and the inactive shadows are not used. These statements permit different test rows and pads at every address.

The reflected letters \(\bar L,\bar R\) use numerical reflection of the whole state, so \(X\) reflects to \(N-1-X\). They may use different test rows at their corresponding addresses. Their upper transitions and fixed-output cases follow from reflection. In particular \(\bar L\) resets the entire state whenever the actual work is below \(N/2\). The locally evaluable state produced by an ordinary right letter with zero output work can be computed by feeding that letter raw zero. The analogous state after a reflected right letter with maximal output work can be computed by feeding it the greatest raw state.

For any ordered word write \(\ell_t,u_t\) for the trajectories of the least and greatest raw starts. Define \(C(t,x)=[\ell_t\le x\le u_t]\). Order preservation implies
\[
\ell_t\le x\le u_t\quad\Longrightarrow\quad
\ell_{t+1}\le F_t(x)\le u_{t+1}.
\]
The cut includes every start. At rank one the two terminal extremes agree. If some start is safe, their common terminal state is allowed, so the cut excludes every terminal forbidden state. The problem is therefore to evaluate just the two extreme trajectories. [Lean interval-cut lemma](PacketEndpointHull.lean)

## The two ordinary phase sweeps

The following work ranges hold independently of the scratch choices inside a phase.

* \(R^P\) sends the full chain to \(V\le3\), hence \(X<8m\). Indeed two right steps put \(V<4M\), and the remaining \(P-2\) steps divide by \(M\). From \(X\ge N-8m\) the initial \(V\ge 8M-4\) takes two high subtractions, leaving \(V\ge4M-4\ge3M\) and consequently \(V=3\) at the exit.
* \(R^P\) sends \(X<4M\) to \(X=0\). The initial \(V<2M/m\) uses only ordinary divisions; the entering potential is at most \(2M<2^P\). Thus the final potential, upper word and work are zero.
* \(L^P\) sends \(X=0\) to \(X<4M\). It saturates from \(X\ge6m\): after \(P-1\) steps the work is at least \(\min(2^{P-1}\cdot6m,N-1)\ge N/2\). Its last letter then has a full output determined by the address.

Thus an ordinary \(L^P R^P\) packet maps zero work to zero work with locally computable final scratch. It maps work at least \(6m\) into that same upper region and its full output is computable by evaluating the last saturated left letter followed by \(P\) right letters. An ordinary \(R^P L^P\) packet maps the region \(X<4M\) to itself, with a canonical reset in the middle, and maps \(X\ge N-8m\) to the fixed last-left output. The largest raw start is in the latter region.

## Packet-level interleaving

First take ordinary type \(L^P R^P\), reflected type \(\bar R^P\bar L^P\). At every packet boundary the least trajectory has work zero and its full state is given by the last letter of the preceding packet. This uses ordinary zero preservation above. In a reflected packet starting at work zero, the complemented input has maximal work; the two high steps and following divisions give \(V=3\), and the final left sweep saturates.

Before any adjacent ordinary-to-reflected pair has been completed, the sequence of completed packets consists of a reflected run followed by an ordinary run, with either run possibly empty. On the initial reflected run the greatest trajectory is the complement of the \(R^P L^P\) trajectory starting at work zero. Its ordinary right sweep reaches a locally specified zero, after which the current left sweep is evaluated explicitly. The corresponding greatest actual work is at least \(N-4M\), above \(6m\). Thus the first ordinary packet of the run maps the greatest trajectory into the upper region, and every later ordinary packet does the same from a saturated last-left input.

The first reflected packet immediately after an ordinary one resets the entire image. All actual work values entering it are below \(8m\). The complemented work values are at least \(N-8m\), so the same \(R^P L^P\) calculation reaches the fixed saturated point. Once the extremes agree they continue to agree. Hence the greatest boundary trajectory is either given by its initial reflected or ordinary formula, or equals the locally specified least trajectory.

Now take ordinary type \(R^P L^P\), reflected type \(\bar L^P\bar R^P\). The greatest boundary trajectory always has work \(N-1\). In the ordinary packet it saturates at the end; in the reflected one the complemented work zero first expands below \(4M\), then returns to zero. In both cases its full boundary state is locally computable. Before any adjacent reflected-to-ordinary pair has completed, the least trajectory runs first through ordinary packets preserving \(X<4M\), then reflected packets. The first reflected packet sees complemented input work at least \(N-4M\), so its normal-coordinate left sweep saturates and its right sweep ends with \(V=3\). The complement is in the region \(N-8m\le X\le N-1-6m\). Later reflected packets remain in that region, since their normal-coordinate left sweeps start with work at least \(6m\). This gives the least full boundary state by local simulation. The first ordinary packet following a reflected one starts with all work at least \(N-8m\), gives \(V=3\) on the right sweep and saturates on the left. After that, the least trajectory equals the locally specified greatest trajectory.

For either orientation a query inside a packet first obtains the two preceding boundary states, then simulates fewer than \(2P\) more steps. To detect a completed pair of the synchronizing types, let \(c(j)\) be the bounded-degree Boolean type bit of packet \(j\). The adjacent-pair predicate is either \(c(j)(1-c(j+1))\) or \((1-c(j))c(j+1)\). On each binary carry case for \(j+1\) it is a polynomial of bounded degree in copies of the free bits. Intersect the carry cases with the queried interval using aligned subcubes. On each resulting cube a bounded-degree multilinear polynomial is nonzero somewhere if and only if it is nonzero at a point whose free support has size at most its degree. Thus detection and the whole cut computation use polynomially many bit and field operations, even with exponentially many packets.

In particular, at any layer of a normal word followed by its reflected reversal, if a whole ordinary packet remains before the first complete reflected packet, every raw state at that layer has the safe terminal suffix. A negative probe placed there cannot force a label.

## Raw selector below phase

Suppose the choice of mode is a literal of a raw slot bit below the phase bit. In each right-phase block the upper letters are \(R\) and \(\bar L\) in alternating runs of a common power-of-two length \(b\le P/2\). Their upper updates are both weakly decreasing. The upper update of \(\bar L\) is zero on \(V<2Q\) and is \(2(V-2Q)+B\) on \(V\ge2Q\). In the former case the full output is fixed by the address.

If \(b\ge2\), two ordinary rights followed by any later reflected left within the block are sufficient for a full-state reset. Two ordinary rights put \(V<2Q\), and this bound survives intervening decreasing steps. Such a pattern occurs unless the entire block is \(\bar L^{P/2}R^{P/2}\). If \(b=1\), the first ordinary right puts \(V\le3Q-1\), the next reflected left gives \(V\le2Q-1\), and the following reflected left resets. For \(P\ge8\) both choices of the first letter have those occurrences. [Lean upper inequalities](PacketEndpointHull.lean)

In the single exceptional arrangement \(\bar L^{P/2}R^{P/2}\), each left block is \(\bar R^{P/2}L^{P/2}\). The first two reflected rights put \(V\ge 2Q\), by complementing the two-step ordinary upper bound. The following reflected rights preserve this inequality because they weakly increase the upper word. The first subsequent ordinary left sees work at least \(N/2\) and saturates, making its complete output independent of the incoming state. The rest of the block applies a fixed word to that output. Thus either every completed right block or every completed left block is a full-state reset, depending on the case.

For a given time query, pick the most recent completed resetting block. Evaluate its at most \(P\) letters from raw zero, since its boundary output is independent of its input. From that boundary evaluate the remaining letters through the queried layer, a distance less than \(2P\). For earlier queries evaluate the actual extrema from layer zero, again at a distance at most \(2P\). This computes the hull cut by polynomial local simulation. The same method computes the full trajectory for arbitrary starts in this case.

Lean proves the [interval-cut property and upper inequalities](PacketEndpointHull.lean) and the [induction for the abstract packet bands](PacketSwitchState.lean). The work-sweep arguments establishing those bands, exact scratch reconstruction and binary-address algorithm are written proofs. [Hull and inequality audit](packet-endpoint-hull-audit.log) · [Packet-band audit](packet-switch-state-audit.log)
