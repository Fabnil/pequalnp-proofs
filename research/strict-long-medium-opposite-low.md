# An opposite low rank for long-medium overwrite packets

Consider a canonical independent-overwrite register with raw queue length \(w\) and control bit \(c\). For a sign \(e\), if the head equals \(e\) the letter shifts the queue, retains \(c\), and appends feedback. At a failed head it writes control \(1-e\) and first \(w-1\) queue bits equal to the old control. The appended bit is a function of those upper output bits and the address. In particular, a failure of old control \(e\) has exactly the same raw output as the active input with control \(1-e\) and uniform queue \(e^w\) at that address. Form the complementary packet by changing the appended bit at every upper-output value and every slot, keeping all other outputs unchanged.

**Theorem.** If \(w<M<2w\), the packet with \(M\) copies of sign \(e\) followed by \(M\) copies of sign \(f=1-e\) has rank at most four, as does its complement. If one copy has rank four, the other has rank at most two. The bounds already hold after the first letter of sign \(f\). This statement concerns actual raw queue states, including the low feedback bit. It places no degree condition on the feedback for the local rank estimate.

## Four routes after the first sign change

Set \(\delta=M-w\), so \(0<\delta<w\). Use zero-based physical slots and denote by layer \(\tau\) the state immediately before slot \(\tau\). During the first run, a failed head with control \(f\) locks the trajectory in control \(f\) and head \(f\). It remains inactive until the end of that run, and all those trajectories coalesce at its final letter. Call their route \(L\).

A failed head with control \(e\) at slot \(\tau\) changes the control to \(f\). Because of the common upper-output fibre, its continuation from that slot is exactly the active continuation begun at layer \(\tau\) from \((f,e^w)\). Call this a retry at slot \(\tau\). An initial state \((f,e^w)\) is itself a retry at slot zero. The other initial states of control \(f\) fail during the first \(w\) original heads and follow \(L\).

If \(\tau>\delta\), fewer than \(w\) virtual active steps remain before the sign change. The first tested heads are therefore original uniform bits of \(e^w\); the entering head to the next run is still \(e\). Every such trajectory has entering control \(f\), so the first step of the second run resets them all to one raw state independent of earlier feedback. Call this route \(K\).

If \(\tau\le\delta\), every virtual emission before slot \(\delta\) reaches the head by slot \(M-1\), because the raw lag is \(w\). An emission unequal to \(e\) in that range forces a failure with control \(f\) and hence route \(L\). In every retry avoiding \(L\), the queue at layer \(\delta\) is uniform \(e^w\), with control \(f\). This includes a retry at \(\delta\) by the virtual-input equality. The trajectories therefore have at most one remaining common route \(E\). Its head when entering the second run is the feedback emitted by \((f,e^w)\) at slot \(\delta\), since exactly \(w\) shifts from layer \(\delta\) consume its original queue. If this head is \(e\), route \(E\) joins \(K\) at the sign change.

An initial state with control \(e\) either fails and is a retry, or stays active through the whole first run. In the latter case its initial queue was necessarily uniform \(e^w\), so there is at most one additional route \(D\). Any failure of that uniform initial state occurs at or after slot \(w\), and therefore is a late retry. This proves the rank-four bound after the first letter of the second run.

## Both necessary tests reverse

Suppose the original packet has rank four after the first opposite-sign letter. All four routes must then occur distinctly. In particular \(D\) stayed active, so its first emission was \(e\): the emission at slot zero is tested at slot \(w<M\). Also the emission of the uniform \(E\) input at slot \(\delta\) was \(f\); otherwise its output after the sign change would coincide with \(K\).

Both tests concern fixed upper outputs at fixed addresses. In the complementary packet, the uniform old-control-\(e\) input emits \(f\) at slot zero. It fails at slot \(w>\delta\) and takes route \(K\). The uniform \(E\) input at slot \(\delta\) emits \(e\), so \(E\) is either absent or joins \(K\). Only \(L,K\) remain. Additional steps cannot increase rank. The argument is symmetric in the two packet copies.

## Binary clocks and the full fixed-width consequence

When \(M\) is the least supported weight of an affine sign, every aligned \(2M\)-slot packet has this two-run pattern. Indeed all smaller weights are absent, the bit of weight \(M\) flips halfway through, and all higher bits are fixed for the duration of the packet. This includes either choice of the sign coefficient at weight \(2M\).

For a jointly quadratic canonical feedback clock, write the address as high packet index \(H\) and low slot \(u\). The affine profile consists of the initial sign and the \(\log_2(2M)\) high-low coefficient forms. The fixed terms in \(u\) are part of the packet formula. The remaining scalar \(Q(H)\) has degree at most two and its two choices give the complementary raw packets above. Each concrete packet is evaluable in \(O(M)\) letters. Its at most four images can be listed by monotonicity and binary search on the raw chain. Process clipped packet ends directly. The [opposite-low product theorem](opposite-low-rank-alternative.md) then gives deterministic polynomial time at fixed \(w\), with binary interval and horizon. For variable \(w\), the number of profiles is polynomial because \(M<2w\); using the union of their at most four images plus the initial raw state gives a polynomial-size explicit chain for the packet word. However, its profile dimension is \(O(\log w)\), so the cited algorithm gives a quasipolynomial bound for this range.

Together with the other scales, this gives the [full fixed-width theorem](fixed-width-quadratic-trajectories.md). In particular it covers the previously unresolved 2,048-state scale with raw queue length ten and sign weight sixteen.

## Sharp examples on 2,048 states

Take \(w=10\), \(M=16\), phase zero and zero taps. On the five low time bits let
\[
J_{42}=t_3+t_4+t_1t_2,\qquad J_{33}=t_4+t_2t_3.
\]
For \(J_{42}\) and its complement, the packet images are \(\{1,3,771,899\}\) and \(\{0,1020\}\). For \(J_{33}\) and its complement, they are \(\{0,1008,2032\}\) and \(\{1,15,911\}\). Each of the latter two packets fixes all three points in its own image. Repeating their local quadratic formulas on any number of aligned packets therefore keeps both ranks three. A longer packet cannot force one rank to be at most two in this regime without further conditions.

[Lean](LongMediumExamples.lean) checks both exact pairs of raw images and that both rank-three packets fix their images, by kernel reduction. [Axiom audit](long-medium-lean-audit.log) [Finite replay](check-long-medium.py) also evaluates all 2,048 raw inputs and checks the local rank theorem on a small deterministic sample of arbitrary scalar words and taps. [Replay output](long-medium-replay.log) The four-route argument and the compiler implication are textual.
