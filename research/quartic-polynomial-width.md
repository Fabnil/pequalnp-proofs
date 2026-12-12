# A polynomial-width quartic compiler for ordered words

Let the source be a binary-indexed word of nondecreasing maps of a chain of size \(m\ge1\). Assume a Boolean circuit specifies the letter at a supplied old layer and state. A compiler running in time polynomial in \(m\) and the source description length produces a word of ordered maps of a full binary chain with \(O(m^4)\) physical states. Every output coordinate is an explicit polynomial over \(\mathbb F_2\) of joint total degree at most four in the raw state and clock bits. With one fixed encoding of old states, each old layer boundary reproduces the source trajectory. The same encoding works at every old layer, independently of the old horizon.

The compiler alternates the [guarded quartic rising packet](./quartic-guarded-up.md) with its reflection. The common boundary is at the expanded end of a left sweep, which puts the work value in a high prefix and exposes two padding patterns. The following right sweep decodes both patterns to the same marked work value.

## A rotated packet and a tight physical register

Use the existing letters \(L',R',P',C'\), with a power of two \(p\ge4\), and set the register width to \(W=2p\) bits. Put \(J=2^p\), \(H=2^{p-4}\), \(K=16J\), and \(N=2^W=KH\). The width available for work is \(H\). The original phase indices \(0,1,2,3\) denote the pairs \((L',P'),(C',R'),(P',L'),(R',C')\), each repeated \(p\) times. Read them instead in order \(1,2,3,0\). On a two-bit phase field \((s_1,s_0)\) the change adds one modulo four, so the original phase inputs are the affine pair \((s_1+s_0,1+s_0)\).

An unexpanded live state has the form \(8w+4v+2b+s\). Both left sweeps still run below saturation whenever their entering work satisfies \(w<H\). In phase 0 the hole is initially at \(p-1\) and each \(L',P'\) pair returns it there. In phase 2 it is at \(p\) and each \(P',L'\) pair returns it there. Delete the hole and write the compressed value as \(8g+d\), with \(0\le d<8\). Each pair sends \(g\) to \(2g+e\) for one emitted bit \(e\). Just before pair \(i\), indexed from zero, \(g<2^{p-4+i}\). Reinserting the zero increases this compressed value by at most a factor of two, giving a raw input below \(2^{p+i}\le 2^{2p-1}\) for \(i<p\). The leading bit also stays zero through the initial \(P'\) in each phase-2 pair, because \(P'\) changes no row above \(p\). Thus every live call of \(L'\) uses its unsaturated branch. The global order proof for the four letters uses the same fibres and the same carry and copy planes at width \(2p\), including raw inputs outside this range.

## Decoding an expanded boundary

Write any expanded raw value as
\[
x=2J(8w+r)+JB+T,\qquad 0\le r<8,\quad B\in\{0,1\},\quad 0\le T<J.
\]
The initial \((C',R')^p\) sweep reads \(8w+r+B\). In one pair, with \(V=8w+r\) at the start of the sweep and \(A=V\bmod2\), the upper word becomes \(\lfloor V/2\rfloor\), the carry becomes \(AB\), and the newly emitted bit is \(A+B\) over \(\mathbb F_2\). These are the low bit and remaining quotient of \(V+B\). Any original tail \(T\) is discarded after \(p\) right shifts. If the carry is one, each earlier emitted bit is zero, because a step that preserves carry one emits zero. In this case \(C'\) may clear the entire tail without losing emitted data. This includes a first step with \(B=1\) and an arbitrary initial \(T\). Edits below raw bit three stay below that bit throughout the right sweep. Hence the final \(R'\) reads the exact work \(\widehat w=\lfloor(8w+r+B)/8\rfloor\) and writes
\[
v=\rho\lor\bigl(\lfloor(8w+r+B)/4\rfloor\bmod2\bigr),\qquad
b=q+v+S_{\widehat w},\qquad s=0.
\]
The formula holds on the full chain because \(V\le J/2-1\), so the sum fits within the \(p\) emitted positions. The expressions \(S_{\widehat w}\) and \(q=Q\) may take any value until the guard tests them. The trace and challenge bits stay fixed during one packet, so its \(q\) is fixed across all four phases.

Define the two boundary codes of work \(w\) by
\[
D(w)=Kw+8J+2,\qquad E(w)=Kw+8J-3.
\]
The first has \((r,B,T)=(4,0,2)\). The second has \((r,B,T)=(3,1,J-3)\). Both have \(r+B=4\), and both read as work \(w\) with marker one. Bitwise reflection of all \(W\) coordinates sends \(D(w)\) to \(E(H-1-w)\) and \(E(w)\) to \(D(H-1-w)\), since reflection on raw integers is \(x\mapsto N-1-x\). In particular the reflected padding, which has carry one, gives the needed marker through the ordinary carry computation.

## Guard behavior when the challenge advances

The middle phases \((P',L')^p,(R',C')^p\) are the original work and marker update. Their exact arithmetic does not require extra high padding. In phase 2 the low pair \((a_i,b_i)\) first becomes \((A_i,D_i)=K_u(a_i,b_i)\), where
\[
K_u(a,b)=\bigl(ab,\ a(1+b+u)+u\rho\bigr).
\]
The left shift emits \(A_i\) and leaves the pair \((D_i,q+A_i)\). The first \(R'\) of phase 3 takes the prefixes \(V=4\widehat w+2A_1+A_2\) and \(B=A_3\). The hole at \(p\) shifts to \(p-1\), so the initial physical tail vanishes after the remaining \(p-1\) right shifts. These shifts read \(V+B\) by the carry calculation above. This integer is at most \(4H<2^{p-1}\) for \(\widehat w<H\), and the work increments exactly when \(A_1A_2A_3=111\). The last \(R'\) reads the marker from bit one of \(V+B\), or forces one when \(\rho=1\), and the last \(C'\) applies the low kernel with zero carry.

- In real validation, \(u=\rho=0\). With entering marker one, \(q+S_{\widehat w}=0\) gives first emitted bits \(100\). With a failed test the first bits are \(000\) if \(q=0\) or \(010\) if \(q=1\). These follow by applying the displayed two-bit recurrence from \((1,1+q+S_{\widehat w})\). Entering marker zero gives all zeros. Thus the work is fixed, the outgoing marker is \(v(1+q+S_{\widehat w})\), and its scratch is zero.
- In real execution, \(u=1,\rho=0\). Entering marker one occurs after the complete validation scan only for a valid trace and matching work. Then \(q=S_{\widehat w}=0\) throughout the execution scan until the first move, the entering low pair is \((1,1)\), and the emitted bits are \(111\). The work advances by one and the final marker and scratch are zero. All later execution packets with marker zero leave work fixed regardless of their check values.
- In a dummy packet, \(\rho=1\). The initial right sweep forces marker one. If its scratch is zero, \(A_1=0\). If its scratch is one, \(K_u(1,1)=(1,0)\) in both modes, so \(A_2=0\). Work therefore stays at \(\widehat w\). The final pair is \((d,1+d)\), with \(d=1+q+S_{\widehat w}\).

Now apply the final phase 0. If its entering pair is \((v_0,b_0)\), the compressed high field emits \(v_0\) first, and the next pair is \(K_u(b_0,q+v_0)\). The expanded residual satisfies
\[
r=4v_0+2v_1+v_2,\qquad B=v_3.
\]
After a real packet \(b_0=0\) and \(\rho=0\), so the next pair is zero for every \(q,u\). Thus \(r+B=4v_0\), which preserves work and the marker even when the next packet uses a different challenge. After a dummy, the two flags are complementary. If \(v_0=1\) then \(b_0=0\) and \(v_1=0\), while if \(v_0=0\) the leading emitted bit itself is zero. In either case \(r+B\le6\), so the next dummy preserves work before it forces marker one. At its final all-ones challenge both tests vanish, \(u=\rho=1\), and the entering pair of phase 0 is \((1,0)\). Its next pair is \((0,1)\), which repeats. Hence the first emitted bit is one and all later ones are zero, and the complete expanded output is exactly \(D(w)\).

## One decoder for both directions

Write \(F(x,t)\) for the rotated packet decoder. The reflected selector is a raw clock bit \(\delta\). Use
\[
F_\delta(x,t)=F(x+\delta\mathbf 1,t)+\delta\mathbf 1 .
\]
This is affine substitution on the old decoder, including when the trace equations also use \(\delta\). The old control change is affine too. The degree bound stays four. Each selected decoder is globally ordered because identity and full reflection conjugation preserve order of a monotone letter.

In the local orientation, use a deterministic polynomial-size factor circuit with a validity bit and a target work address. Enumerate all proposed gate traces. A trace test \(Q\) is a linear combination of the quadratic gate equations using challenge coefficients \(r_i+r_0\). Compare each local work bit to the corresponding target bit with a separate challenge coordinate in \(S_w\). Thus \(Q\) has joint degree at most three and \(S_w\) has joint degree at most two. Both vanish at the last all-ones challenge. Any failure is found by a unit challenge, so cancellation at other challenges cannot keep a failed marker matched throughout validation.

For each trace, the clock runs the full real validation and execution scans, then the full dummy scans. A unique valid proposed trace advances exactly the target work by one in the local orientation. A padding factor rejects every trace. Independent of the trace values, the last dummy restores \(D\) in that orientation. In physical coordinates this factor is an upward elementary move if \(\delta=0\), or a downward elementary move if \(\delta=1\) and the factor uses the bitwise complemented target of the physical work value. At an orientation change either boundary code yields the correct next local work and a matched marker. These statements are for live work values and for elementary moves whose output stays in the live interval.

## Polynomial width and forced probes

Let \(M\ge m\) be the least power of two, and choose the least admissible power of two \(p\) with \(H\ge4M\). Keep old state \(i\) at work \(M+i\). On old letter \(f_t\) first send \(M+i\) upward to \(2M+f_t(i)\) in direction zero. Process the sources in descending order. Unprocessed sources are lower, and already processed targets are at least the current target. Each path can therefore use adjacent upward moves, merging only at the intended common endpoint. Next, in direction one, translate every high code \(2M+j\) back to \(M+j\) by adjacent downward moves, in ascending source order. A downward move at \(j\) sends \(j\) to \(j-1\) and fixes the other work values. Both lists use at most \(2mM\) factors and can be padded with identity factors to the same power of two. The live interval lies in \([M,3M)\), so both local orientations have at least one free work value above every live code. Every old layer ends with direction one and the fixed canonical encoding \(E(M+i)\).

The clock fields are old layer, direction, factor index, proposed trace, dummy bit, execution bit, challenge bits, phase, repetition, and slot. All supplementary fields have fixed binary widths. The deterministic factor circuit evaluates the source table only at the supplied old layer and indexes its explicitly bounded factor list, both in polynomial time. Its trace-check equations and the work check expand to polynomially many coefficients. The single decoder is defined on the whole raw cube, and the horizon multiplies by one power of two. The state width is \(2^{2p}=O(M^4)\), since \(p\) is the first power of two at least \(\log_2 M+6\).

At old boundaries the physical start and taboo sets can be the images of the source sets under \(i\mapsto E(M+i)\). This preserves safety and both forcing witnesses. A positive probe is reached from a start and a negative probe has a suffix into a taboo state. The state address of an old probe concatenates the raw bits of \(i\) with fixed work prefix and padding bits, since \(M\) is a power of two. The time address appends a fixed macro-boundary suffix to the old address. Hence the probe remains a literal projection with constants. Applied to the [shared quantified-truth source words](./ordered-quantified-probes.md), this gives PSPACE-complete forced labels at degree four and polynomial physical width. The same compiler transfers the ordered threshold-endpoint problem. Simulation with a binary layer counter and one physical state uses polynomial space. For a forced probe the backward-safety cut gives its label.

For this model, a common polynomial bound on the sizes of ordinary Boolean circuits for coherent cuts of all safe descriptions is equivalent to \(\mathsf{PSPACE}\subseteq\mathsf{P/poly}\). One direction fixes the shared graph and wires its forced probes. The other specializes a circuit for backward safety to the description of the graph. A uniform polynomial-time compiler for cuts of all such safe graphs exists exactly when \(\mathsf{P}=\mathsf{PSPACE}\).

Lean checks the carry-word identities, the two padding decodes and their reflection, the carry digit calculation, the real and dummy expansion cases, the unsaturated input bound, the margin, and the affine phase rotation. The composition of the guarded rounds, the clock assembly, and the complexity transfer are proved above. The replay checks full-chain ordered letter tables, arbitrary initial padding in the right sweep, both polarities of the expanded code, and factors with full challenge scans in a compiled word. [Lean](./QuarticRotatedCompiler.lean) · [Axiom audit](./quartic-rotated-compiler-audit.log) · [Replay](./check-quartic-rotated-compiler.py) · [Replay output](./quartic-rotated-compiler-replay.log)
