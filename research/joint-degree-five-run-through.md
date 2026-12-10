# PSPACE-complete forced reads at joint degree five and polynomial width

Every succinct total nondecreasing word on \(m\) explicitly bounded logical states has a polynomial-time compiler to a full binary numerical chain of width \(m^{O(1)}\), with an explicit joint-degree-five decoder over \(\mathbb F_2\). A binary old layer address is extended by a fixed number of zero clock bits. At these block boundaries the transition product agrees with the old word on fixed encodings of all logical states. Every physical letter preserves numerical order on the **whole** physical chain.

Consequently the [shared quantified-truth construction](./ordered-quantified-probes.md) gives one safe graph per raw input length whose forced readout is PSPACE-complete at this degree and width. The raw input appears unchanged in the read address. The result also gives PSPACE-complete exact endpoint evaluation. In the construction the same arithmetic runs for verification and execution, with the entering scratch bit controlling whether any arithmetic change takes place.

## Work code and simultaneous shifts

Choose a power of two \(p\ge4\) with \(2^{p-2}\ge2m+2\), and take \(W=2p+2\) physical bits. Encode a working level \(z=2w+b\) and an arithmetic scratch bit \(s\) by \(x=2z+s=4w+2b+s\). A canonical logical state is \(4w+2\). Let \(\beta=0\) designate an upward move and \(\beta=1\) a downward move. A matched marker is \(b=1-\beta\), and the unmatched marker is \(b=\beta\).

The [periodic binary carry cells](./joint-degree-pspace-binary.md) give an ordered carry/restore sequence whose entering scratch \(s\) causes an upward addition of \(s\), or a downward subtraction of \(1-s\). Its restored scratch is \(\beta\) when there is room for the requested arithmetic. In detail, first do \(p\) saturating left shifts \(L(x)=\min(2x,2^W-1)\). Next do \(p\) iterations of the carry cell \(C_\beta\) followed by \(R(x)=\lfloor x/2\rfloor\), and \(p\) iterations of the copy cell \(P_\beta\) followed by \(L\). Finish with \(p\) right shifts. The carry plane is at physical bits \((p+1,p)\) and the restore plane at \((p,p-1)\), numbered from zero at the bottom. Addition with carry zero or subtraction with borrow zero leaves all level bits unchanged. The copy step uses the same restored scratch on both branches, so it applies to these neutral arithmetic operations as well.

The final right shifts may write any fresh bit at the bottom after each shift. The next right shift drops the bit that was just written. Thus all digits above the bottom at the end are still exactly the restored level \(z\), and the final bottom bit is the last fresh bit. To see this directly, let \(F_c(x)=2\lfloor x/4\rfloor+c\). Then \(\lfloor F_c(x)/2\rfloor=\lfloor x/4\rfloor\), independently of \(c\), so \(n\ge1\) consecutive fresh shifts send \(x\) to \(2\lfloor x/2^{n+1}\rfloor+c_{n-1}\).

## The phase code

Factor each old letter into \(O(m^2)\) elementary adjacent moves and pad the list to a power of two. A polynomial-size Boolean circuit for a supplied old address, factor slot and direction verifies that the factor exists in that direction and gives its target. This uses the [ordered factorization](./joint-degree-pspace-binary.md) by collapsing fibres and moving their representatives in increasing order for left moves and decreasing order for right moves. Prohibit outward moves at the endpoints. List the quadratic gate and acceptance equations \(P_i(a)=0\) for the proposed trace \(a\). Write the reported target bits as \(a'_j\). For the challenge use a common reference \(r_0\), one bit \(r_i\) for each trace equation and a disjoint bit \(r'_j\) for each work equality. Define

\[
 Q=\sum_i(r_i+r_0)P_i(a),\qquad S_w=\sum_j (r'_j+r_0)(w_j+a'_j).
\]

The scalar \(Q\) is clock-only of degree at most three. The joint degree of \(S_w\) is at most two. Both vanish at the all-zero and all-one challenges. At a fixed trace and work state they both vanish for all challenges exactly when the trace is legitimate and its target equals the work state. Unit challenges can test either kind of equation separately.

The clock fields in decreasing significance are old address, factor slot, trace, direction \(\beta\), mode \(u\), challenge, three phase bits, repetition, and slot \(\ell\). Each direction runs the full validation mode \(u=0\), then the full execution mode \(u=1\). A challenge runs all eight phases. Each phase repeats its two slots exactly \(p\) times. Within a phase no polynomial depends on the repetition bits. Let \(f=1+\beta+Q\), taken in \(\mathbb F_2\). The local letters are as follows.

| Phase | Slot 0 | Slot 1 |
|---|---|---|
| 000 | Set \(s\leftarrow\beta+u(b+\beta)\) | Same |
| 001 | \(L\) | Identity |
| 010 | \(C_\beta\) | \(R\) |
| 011 | \(P_\beta\) | \(L\) |
| 100 | \(R\), then set \(s\leftarrow f\) | Set \(s\leftarrow f\) |
| 101 | \(b\leftarrow bs+\beta(b+s),\ s\leftarrow f+S_w\) | Same |
| 110 | \(M_\beta\) | Identity |
| 111 | \(N_\beta\) | Identity |

Assignments in phase 101 are simultaneous, using the entering \(s\) for the new \(b\). The pads \(M,N\) are the [degree-six construction's quadratic compensators](./joint-degree-six-pspace.md#cancel-the-highest-mixed-scheduler-term). They fix every state whose three plane bits at \((p+1,p,p-1)\) are zero, including its low tail. All intended levels after the restore satisfy \(z<2^{p-2}\), hence the plane is zero at the two pad phases.

For global order, the arithmetic cells and pads have their existing proofs on the full raw chain. In phase 000 the upper bits are unchanged and the new low bit is constant on each block of common upper bits. In each slot of phase 100 the upper output is the high projection of an ordered map and its bottom bit is fresh and clock-only. In phase 101, work \(w\) is retained. Within any fixed work block \(b'\) is AND of the adjacent bits \(b,s\) when \(\beta=0\) and OR when \(\beta=1\), both nondecreasing on their two-bit numerical order. The new \(s\) is constant within that work block. This proves order for every state and clock input.

## What a trace does

At validation \(u=0\) the entering scratch is \(\beta\). The arithmetic therefore preserves all of \(z\), including the old marker. It reaches phase 101 with scratch \(f\). The first guard tests the trace mismatch \(Q\). Every later guard in the phase tests \(Q+S_w\), because \(w\) is fixed and the preceding guard set the scratch to \(f+S_w\). In either direction a zero test preserves the marker and a one test sends it to \(\beta\), where it remains. Each phase has at least two slots. Since the challenge visits the entire cube and the equations use disjoint challenge bits, the marker remains matched exactly for a legitimate trace with matching work state.

At execution \(u=1\) the entering scratch is \(b\). For \(\beta=0\) the arithmetic keeps \(2w\) fixed and sends \(2w+1\) to \(2(w+1)\). For \(\beta=1\) it keeps \(2w+1\) fixed and sends \(2w\) to \(2(w-1)+1\). A matched outward move has already been rejected by the verifier. In both directions the result has marker \(\beta\), which is absorbing through the guard. Accordingly each subsequent execution challenge leaves the work state fixed. The execution mode applies the move at most once.

Each direction ends with marker \(\beta\), which is the next opposite direction's matched value. The first upward direction starts at marker one from the canonical embedding. At the end of a complete trace the most recent direction is downward and the challenge is all ones, so the resulting marker and scratch are \((1,0)\), exactly canonical. A deterministic accepting circuit has at most one valid trace for a direction and factor slot, so the whole factor block executes precisely its elementary move. All other traces preserve the work state.

## Joint-degree audit

Subtract the term \([\text{phase starts in }10]Q\) from the low output row. The remaining function at each of the sixteen phase/slot values has degree at most two in **all other** state and clock variables, including \(u,\beta\) and the challenge bits. For a fixed quadratic monomial in those variables, its coefficient as a function of the four phase bits has no degree-four term. Indeed that term is the sum of its values in the sixteen slots. The two \(L\) entries cancel, and the sum of the quadratic parts of \(C_\beta,P_\beta,M_\beta,N_\beta\) vanishes by the [checked pad identity](./DegreeSixArithmeticPads.lean). Phase 000 contributes each quadratic monomial twice. Phase 101 does the same. The modified right-shift and identity slots in phase 100 are affine after the common \(Q\) term is removed. All other contributions are affine.

Thus each quadratic monomial has phase degree at most three, and other monomials have phase degree at most four. This part has joint degree at most five. The removed term also has joint degree at most five because its phase mask has degree two and \(Q\) has degree at most three. No arithmetic row is multiplied by a validation-mode mask. The formulas give an explicit polynomial-size algebraic normal form, either by expanding the fixed phase table or by enumerating all degree-at-most-five monomials and canceling duplicates.

## Transfer and verification

The minimum such \(p\) is \(O(\log(m+2))\), so the physical width is polynomial in \(m\). The old letter table and elementary factor circuit can be built in time polynomial in the old decoder description, the number of old address bits, and \(m\). The new binary horizon is the old horizon multiplied by the common power-of-two block length. The trace, challenge and all padding fields have polynomial bit length. Computing a local letter never evaluates the old exponential trajectory.

Boundaries preserve each embedded trajectory, so positive forcing keeps a path from an allowed start to the encoded probe and negative forcing keeps a path from that probe to a forbidden finish. Safety also survives. PSPACE membership holds by simulating a suffix while storing its binary address and current state. The suffix-safe cut gives the promised forced value. A common polynomial bound on ordinary indexed cut sizes for this family is therefore equivalent to \(\mathsf{PSPACE}\subseteq\mathsf{P/poly}\), and uniform polynomial-time cut synthesis is equivalent to \(\mathsf P=\mathsf{PSPACE}\). For the forward directions specialize the shared graph at its fixed probe address fields. For the converses compute the suffix-safe cut with the graph and probe given as input and specialize the graph in the resulting circuits.

Lean checks the fresh-bit shift identity, global order of the new preparation and guard, validation and execution level identities, the guard scan for any finite list of challenge outcomes, and the scheduler coefficient cancellation. The older carry/copy cells and pad identities have their own audits. The compiled clock and complexity transfers are proved in the text. The replay checks 384 letter tables on the whole 1024-state chain, 3280 arithmetic and validation packets and 120 multi-trace factor blocks. [Lean](./DegreeFiveRunThrough.lean) · [Axiom audit](./degree-five-run-through-audit.log) · [Replay](./check-degree-five-run-through.py) · [Replay output](./degree-five-run-through-replay.log)
