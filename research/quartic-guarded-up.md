# Quartic ordered packets for guarded upward moves

A guard and a subsequent upward elementary move are possible at joint degree four with a full numerical binary state chain. The packet also resets its own guard for the next proposed gate trace. It can operate at any work width by using a linear number of physical state bits. This note proves the packet and its global order. A compiler with time-dependent work codes can use these packets without a downward move. [Upward factorization](./quartic-upward-arithmetic.md)

## Exact decoder and its degree

Choose a power of two \(p\ge4\), with \(w+1<2^{p-4}\) for all intended work values, and use \(W=2p+2\) physical bits. A raw state is \(x=8w+4v+2b+s\). At ordinary packet boundaries \(b=s=0\). The real trajectory uses \(v=1\) to mark a candidate still passing validation. The Boolean clock bits \(u,\rho\) select execution versus validation and dummy reset versus real processing, respectively. For each challenge, \(q=Q\) is the degree-at-most-three clock-only trace check. Write \(S_w\) for the degree-at-most-two equality check on work. These use disjoint challenge entries and one common reference, as in the [degree-five decoder](./joint-degree-five-run-through.md).

Use the schedule \((L',P'),(C',R'),(P',L'),(R',C')\), with \(p\) repetitions of each two-letter phase. Neither map in a phase depends on the repetition bits. The higher rows of \(L'\) and \(R'\) at raw bit positions at least three are the corresponding rows of the saturated left shift and plain right shift. The bit-2 row of \(L'\) is its usual \(A_\mathrm{sat}\lor b\), where \(A_\mathrm{sat}\) is the highest raw input bit. The bit-1 row is \(q+(v\lor A_\mathrm{sat})\), and the bit-0 row is zero.

In \(R'\), put \(w'=\lfloor x/16\rfloor\) and let \(a\) be input bit 3. Write \(v'=a\lor\rho\), \(b'=q+v'+S_{w'}\) and \(s'=0\). In \(C'\) and \(P'\), retain the higher rows of the original upward carry and known-zero copy cells. Replace their raw low triple by
\[
(1+B)\bigl(vb,\;v(1+b+u)+u\rho,\;0\bigr)
\]
in decreasing order. Here \(B=x_p\), the same physical tap gating the unmodified lower rows of both cells. Write \(K(v,b)=(vb,v(1+b+u)+u\rho)\) for the shared pair update when \(B=0\).

In terms of the two stage bits \(s_1,s_0\) and slot bit \(\ell\), the pair \((s_0,s_1+\ell)\) picks the primitive. Each primitive selection thus has degree two. The union of \(L',R'\) is the affine selection \(1+s_0+s_1+\ell\), and the union of \(P',C'\) is its complement. All primitive rows except the shared cubic terms have degree at most two outside the phase. The cubic \(q\) term is identical in the bit-1 rows of \(L',R'\). The possibly cubic contributions of \((1+B)K\) are identical in the two low rows of \(P',C'\). Their affine phase selectors give total degree at most four, including \(u,\rho\), old clock, challenge and state bits.

## Numerical order on the complete raw domain

For \(L'\) on the unsaturated half, fix the output prefix above bits 1 and 0. The unsaturated shift projection retains the whole raw input except bit 0, so \(v\) is fixed within each such fibre. More directly the prefix is the value of \(\lfloor x/2\rfloor\) and includes \(v\). The new lower two bits are therefore constant within each fibre. In the saturated half all output bits at positions at least two equal one and the low pair is constant. The greatest unsaturated prefix already has all ones and \(v=1\), so its low pair agrees with the saturated one. This proves monotonicity independently of \(q\).

For \(R'\) fix \(w'=\lfloor x/16\rfloor\). The highest remaining raw input bit is \(a=x_3\), so \(v'=a\lor\rho\) is nondecreasing. Within each common \((w',v')\) fibre, \(q+v'+S_{w'}\) is constant. The top work prefix is nondecreasing across distinct input work blocks. This proves global order, including when dummy reset collapses the two values of \(a\).

The low pair kernel \(K\), treated as a numerical two-bit output, has tables \((0,0,1,2)\) when \(u=0\), \((0,0,0,3)\) when \(u=1,\rho=0\), and \((1,1,1,2)\) when \(u=\rho=1\). Each is nondecreasing. At \(B=0\), \(P',C'\) keep the unmodified intermediate tail rows and apply this ordered map to the bottom, ignoring \(s\). At \(B=1\) both still clear the entire tail. The ordered primitive's existing cross-prefix proof therefore applies without changing any case with equal upper outputs.

## Deleting the alignment holes

The copy plane is \((x_p,x_{p-1})\). In the first phase \((L',P')^p\), start with a zero at position \(p-1\); after each pair it returns to that position. The left shift moves the hole to position \(p\), so the copy sees \(B=0\) and moves the following bit into the hole. Ignore that hole when reading the rest of the state. In this compressed word each phase pair appends the old \(v_i\) bit to the high work integer, and the new low pair is \(K(b_i,q+v_i)\). Thus after \(p\) pairs the compressed high field is \(2^p w + (v_0\cdots v_{p-1})_2\), and there are still three scratch/marker bits below it.

Here is the carry recurrence needed to read the result of the second phase. At a carry step put \(x=2M V+M B+T\), \(M=2^p\), \(0\le T<M\). The upper integer \(V\) contains the next current bit \(A=V\bmod2\). A pair \((C',R')\) replaces \(V\) by \(\lfloor V/2\rfloor\), replaces \(B\) by \(AB\), and writes sum bit \(A+B\) at position \(p-1\). When \(B=1\), all previously emitted sum bits are zero, so clearing them loses no data. When \(B=0\) they are retained. Any change of a bit at positions zero, one or two stays below the eventual work register during this right-moving phase. Moreover the bit-2 row of the final frame is the original sum bit when \(\rho=0\), or one when \(\rho=1\). To see this, a low edit in \(C'\) alters a position at most two and the next shift drops it below position two. Any earlier \(R'\) edit shifts further down before the final read. The arithmetic therefore reads \(V+B=8w+4v_0+2v_1+v_2+v_3\) at the end of phase 01, with the designated final replacement of \(v,b,s\). Here \(v_3\) is the carry at the beginning of the phase. The bound on work ensures the addition fits before and after the move.

In phase 10, \((P',L')^p\), the gap is instead at bit \(p\). Both this bit and the preceding phase's upper carry positions are zero at its entry. Each copy followed by left shift restores the gap there. A low pair \((a_i,b_i)\) first becomes \((A_i,D_i)=K(a_i,b_i)\); the following shift emits \(A_i\) at bit 3 and leaves low pair \((D_i,q+A_i)\). Phase 11 is chronologically one \(R'\), then \(p-1\) pairs \((C',R')\), then one \(C'\). After its initial right shift, the effective carry inputs are \(V=4w+2A_1+A_2\), \(B=A_3\). The hole leaves the low plane bit at zero. The same recurrence emits the bits of \(V+B\), now with a factor of two for the one fewer carry-and-shift pair. Before the final \(C'\), therefore, the work index is
\[
 w+\mathbf 1[A_1=A_2=A_3=1].
\]
The marker before the final \(R'\) edit is read at bit 1 of \(V+B\). That \(R'\) puts \(b=q+v+S_{w'}\) at the right position for the final \(C'\). The final \(C'\) has zero carry and a zero upper carry bit, so its only relevant action is \(K\) on the adjacent low pair. This analysis permits arbitrary values for the work challenge at earlier intermediate \(R'\) calls.

## Real validation and execution

For \(\rho=0\), start with \(b=0\). Phase 00 emits \(v_0=v\) and then all zeros, since \(K(0,q+v)=(0,0)\) in both modes. Thus phase 01 restores \(w,v\) and sets \(b=v+q+S_w\). If \(v=0\), phase 10 emits only zeros in both modes and phase 11 returns \((w,0,0)\) regardless of \(q,S_w\).

For \(v=1\) in validation, when \(q+S_w=0\) the first three emitted bits in phase 10 are 100. The marker after the final carry and guard stays one. When \(q+S_w=1\), they are 000 if \(q=0\) or 010 if \(q=1\). Both recover marker zero without increasing work. In all cases final \(b=s=0\). Visiting the full challenge cube preserves a matched marker exactly when the trace is legitimate and the actual work equals the reported target, because single unit challenges test all failed equations individually. Cancellation between \(Q\) and \(S_w\) at some challenges cannot hide a failure for the full scan.

Execution with \(v=1\) occurs only after a successful full scan. Hence \(q=S_w=0\) for each challenge until the move, and phase 10 emits 111 at the first execution challenge. The final result is \((w+1,0,0)\). Later challenges enter with marker zero and leave it and the work unchanged, even with a different post-move work test. Execution with \(v=0\) always preserves the work. The real section therefore ends at \((v,b,s)=(0,0,0)\).

## Dummy reset without moving work

For \(\rho=1\), a packet enters with either \((v,b)=(0,0)\) or a complementary pair. Its first four emitted bits cannot all be one. If \(v_0=0\) this is immediate. If \(v_0=1\) the entering \(b_0=0\), and the first kernel call has high output \(b_0(q+v_0)=0\). Phase 01 therefore preserves work. The final \(R'\) forces \((v,b)=(1,d)\), where \(d=1+q+S_w\).

In phase 10, when \(d=0\), the first emitted bit is zero. When \(d=1\), the first output is \(K(1,1)=(1,0)\) in both modes, so the second emitted bit is zero. Phase 11 therefore also preserves work. At its last \(R'\) the low pair is again \((1,d)\), which the last \(C'\) sends to \((d,1+d)\) in both modes. The scratch stays zero. This maintains the complementary invariant on every challenge. The all-ones final challenge has \(q=S_w=0\), restoring \((v,b,s)=(1,0,0)\). Thus arbitrary rejected traces cannot prevent the next proposed trace from starting with a matched guard.

Use real validation, real execution, and then the dummy reset. A direction bit representing \(\rho\) can enclose the entire mode and challenge scan, so this sequence is a full block of raw binary addresses. A polynomial-time gate-trace checker has a unique accepting trace, or none when the factor is identity. The combined trace scan therefore realizes precisely the intended guarded upward elementary move. The effect is proved here on live encodings. Globally every individual letter is ordered and the decoder has joint degree four.

Lean checks the global order lemmas for the fresh shifts and low kernel, all emitted-bit cases needed by the proof, the dummy reset identity and the affine phase-mask identity. The alignment and carry recurrences are proved above using the existing carry and copy cells. The replay checks 192 letter tables on all 1024 raw states and 5912 real or dummy packets. [Lean proof](./QuarticGuardedUp.lean) · [Axiom audit](./quartic-guarded-up-audit.log) · [Replay](./check-quartic-guarded-up.py) · [Replay output](./quartic-guarded-up-replay.log)
