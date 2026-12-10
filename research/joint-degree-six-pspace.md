# PSPACE-complete forced readout at joint degree six

A succinct ordered word on a chain of polynomial width \(m\) can be compiled to a word on a full binary chain of width \(m^{O(1)}\). Each physical transition is numerically nondecreasing on the entire chain and each output bit has joint Boolean degree at most six over \(\mathbb F_2\). The description is explicit in algebraic normal form and takes polynomial time to construct. The binary clock expands each original step into the same power-of-two number of steps. At block boundaries the compiler preserves the original ordered transition on fixed raw encodings of all \(m\) logical states. Thus it preserves safety and both witnesses forcing a label. Applied to the [shared quantified words](./ordered-quantified-probes.md), this gives PSPACE-complete forced readout at degree six, including one graph for all inputs of a given length.

The same degree suffices to preserve exact product rank on the entire physical chain. The rank-at-most-\(r\) problem is PSPACE-complete for every fixed \(r\ge1\), and PSPACE-complete endpoint decisions and shared forced readouts are possible at exact product rank one.

Only one newly written lowest bit contains the cubic polynomial testing a proposed gate trace. Its row is independent of the entire raw input state during the compiled part of the word. The other high-degree terms implement local order-preserving arithmetic and clock selection. The method uses one increment or decrement, avoids both preparation and cleanup phases, and balances quadratic coefficients of the periodic arithmetic scheduler.

## Codes and a guarded round

Factor each original ordered map on \(m\) states into elementary moves that send one logical state \(j\) to an immediate neighbor and fix every other state. First collapse each fibre to its least point, in decreasing order within the fibre. Move the representatives left to their targets in increasing order, and then move them right in decreasing order. Each moving representative avoids the others, by order of the targets. There are \(O(m^2)\) moves per letter. An explicit polynomial-time decoder on the old time and a padded factor index returns its direction and target, or reports identity. Since \(m\) is polynomial, it can evaluate the entire old letter table. These are the [ordered factorization and elementary protocol](./joint-degree-pspace-binary.md).

Use \(p\) a power of two with \(2^{p-2}\ge 2m+2\), and \(S=2p+2\) arithmetic bits. Write \(z=2w+b\), where \(w\) is the work state and \(b\) is a marker. The arithmetic word stores \(x=2z\) at its boundaries, with raw bit zero as scratch. The whole physical state adds a lowest bit \(\chi\) below these \(S\) bits. At an old layer boundary the work code is \((4w+2,1)\) in the notation \((x,\chi)\), with marker one and \(\chi=1\).

For each candidate trace the factor is tried upward then downward, in directions \(\beta=0,1\). For the current direction marker \(1-\beta\) means matched and marker \(\beta\) means unmatched. The previous direction leaves its own unmatched marker, which is already the current matched marker. The first upward direction uses the canonical input marker one. The verification scan changes the marker to \(\beta\) if the factor is absent in the chosen direction, the proposed gate trace is invalid, or \(w\) differs from the reported target.

The one arithmetic operation is
\[
z\longmapsto
\begin{cases}
 2\lfloor(z+1)/2\rfloor & \beta=0,\\
 2\lfloor(z-1)/2\rfloor+1 & \beta=1 .
\end{cases}
\tag{1}
\]
For upward moves, increment once and set the new marker to zero. A level \(2w+1\) moves to \(2(w+1)\); a level \(2w\) stays there. For downward moves, decrement once and set the new marker to one. A level \(2w\) moves to \(2(w-1)+1\); a level \(2w+1\) stays there. Only a verified elementary move can target a matching boundary where range would be threatened: the decoder rejects up at the last work state and down at work state zero. In the unmatched downward case the odd level is always positive. All intended intermediate integers have room for the arithmetic. Every result of (1) has marker \(\beta\). Repeating it any positive number of times has the same effect on the work state. In particular the second direction, even when invalid, restores marker one.

## One scan and one repeating arithmetic phase

Use decreasing-significance clock fields
\[
(\text{old address},\,\text{factor},\,a,\,\beta,\,u,\,r,\,s_2,s_1,s_0,\,\text{rep},\,\ell).
\]
Here \(a\) is a proposed trace of the deterministic circuit for the factor decoder (including its decoded target), \(u\) selects validation or arithmetic, \(r\) is the challenge, \(s_2,s_1,s_0\) select an arithmetic stage, the repetition field runs for exactly \(p\) values, and \(\ell\) is a low slot bit. For a given original address, factor and direction, at most one trace passes all gate tests and acceptance. All direction and factor counts and all clock fields are padded to fixed powers of two. Invalid factor slots reject both directions, and the circuit rejects attempted outward boundary moves.

Use one common challenge reference bit \(r_0\), one bit for each gate and acceptance equation \(P_i(a)=0\), and one bit for each work equality \(w_j=a_j'\) with the reported target bits. Write
\[
 Q=\sum_i (r_i+r_0) P_i(a),\qquad
 S_w=\sum_j (r'_j+r_0)(w_j+a_j').
\]
The \(P_i\) are quadratic in the original clock fields and the proposed trace (write a gate equality separately using its trace inputs and output). Thus \(Q\) has degree at most three and involves clock bits only. It has zero value at both ends of the challenge cube. The polynomial \(S_w\) has joint degree at most two in the clock and state. For all challenges both tests vanish if and only if all trace and target constraints hold, as follows by setting \(r_0=0\) and using single unit responses.

At every physical letter set \(\chi'=1+\beta+u+Q\). The other outputs are independent of the new \(\chi'\). Use these modes on the arithmetic state:
- In \(u=0\), keep work bits and clear arithmetic scratch \(s\), which is the input bit between \(b\) and \(\chi\). Use the low slot \(\ell=0\) for the trace check and \(\ell=1\) for the work check, with marker outputs
\[
 T=b\widehat\chi+\beta(b+\widehat\chi),\quad \widehat\chi=s\lor\chi
 \qquad\text{and}\qquad b+(b+\beta)S_w
\]
respectively. The map \(T\) is AND of \(b,\widehat\chi\) for the upward direction and OR for the downward direction. The OR defining \(\widehat\chi\) is ordered on the two-bit tail \((s,\chi)\); it coincides with \(\chi\) on the intended scratch-zero states. The work check is identity or constant unmatched on \(b\), since its \(S_w\) is fixed at each work prefix and clock. Thus both physical tests are nondecreasing on all lower raw bits, including arbitrary scratch. Their two lowest outputs, the cleared scratch and the freshly written \(\chi'\), are constants at each clock.
- In \(u=1\), perform the arithmetic rounding (1). For each challenge the same complete arithmetic word is executed, and repetition is harmless by idempotence.

The verification scan starts with neutral trace flag \(\chi=1+\beta\). At the end of the preceding opposite direction, the last challenge satisfies \(Q=0\) and \(u=1\), so that direction outputs its own polarity, which is the required neutral flag. The canonical input flag one supplies the first upward neutral. Every challenge address is repeated at least twice in this mode, and after the first repetition the lagged flag is the current value \(1+\beta+Q\). For a failed trace equation, a unit challenge gives \(Q=1\). A later trace-check slot of the same challenge then sees the correct lagged flag and rejects. There are at least two trace-check slots for each challenge. For a failed work equation, a unit challenge gives \(S_w=1\) and its work-check slot rejects. Once unmatched, the marker stays unmatched under both gates and under rejection. Conversely a valid match never sees a mismatch or nonneutral trace flag in this entire mode. Each test has degree at most three before selecting the low slot and the single mode bit, hence at most five. The fresh row has degree at most three. There is no phase multiplier on \(Q\) itself.

The gate trace refers to a single fixed old address, factor and direction, so exactly one trace-direction block can effect the specified elementary move. At every other block the verification rejects or the work-state equality fails. Each candidate has the two public direction blocks in order. The final direction uses marker one after its arithmetic. Its last challenge has \(Q=0\), so \(\chi'=1+1+1+0=1\), also canonical.

## Periodic arithmetic on the binary register

Use the [periodic binary carry cells](./joint-degree-pspace-binary.md).
The left shift \(L(x)=\min(2x,2^S-1)\) and right shift \(R(x)=\lfloor x/2\rfloor\) are ordered and of state degree two and one, respectively. For a selected adjacent upper pair \(u_0,b_0\), and each raw bit \(x_h\) below that pair, the increment carry and known-zero copy cells are
\[
\begin{array}{c|c|c}
 & (\text{new upper pair}) & \text{lower bit }h\\\hline
 C_+ &(u_0b_0,\ u_0+b_0)& (1+b_0)x_h\\
 P_0 &(u_0+b_0+u_0b_0,\ u_0)&(1+u_0)x_h .
\end{array}
\]
All bits above the pair are unchanged. Conjugate both cells on the pair and its entire lower block by complementing all those bits when \(\beta=1\). Denote the results by \(C_\beta,P_\beta\) and use the fixed carry plane \((p+1,p)\) and copy plane \((p,p-1)\), indexing raw arithmetic bits from zero at the bottom. Reflection preserves order on each high-prefix block. Substituting \(x_i+\beta\) at the inputs and adding \(\beta\) at the affected outputs is affine substitution in all state and direction variables, so both cells have degree at most two jointly in those variables. No degree is spent on selecting a direction.

The eight stages, with the two low slots executed in order for each of the \(p\) repetitions, are
\[
\begin{array}{c|cc}
 s_2s_1s_0 & \ell=0 & \ell=1\\\hline
000 & \text{set scratch }1-\beta & I\\
001 & L & I\\
010 & C_\beta & R\\
011 & P_\beta & L\\
100 & R & I\\
101 & \text{set level parity }\beta\text{ and clear scratch} & I\\
110 & M_\beta & I\\
111 & N_\beta & I
\end{array}
\tag{2}
\]
The two pads \(M,N\) are given below. The first stage is idempotent. After \(p\) left shifts the working pair for the first carry is at plane \((p+1,p)\). Each \(R\) aligns the next, higher virtual pair with that plane while retaining the updated virtual carry and sum bits. The copy phase restores the data from high to low, with each \(L\) bringing the next pair to plane \((p,p-1)\). The final \(p\) right shifts restore the offset. On an increment no final carry means the restored scratch is zero; on a decrement no final borrow means it is one. The parity stage clears it and sets the required marker independently. Throughout all intended shifts the spare \(p\) workspace positions prevent saturation. In the right shifts, any filler below the current virtual register remains below it and is discarded upon restoration, so it never changes a data read.

The value after parity normalization is \(x=2z\) with \(z<2^{p-2}\). The three bits at \((p+1,p,p-1)\) are therefore all zero. The pads preserve all states having these three bits zero at their plane, including all lower bits. Thus both extra stages are exact identities on the intended arithmetic trajectories.

## Cancel the highest mixed scheduler term

Let \((A,B,C)=(x_{p+1},x_p,x_{p-1})\). The pads preserve all higher raw bits. Their outputs on these three bits, as three-bit integers in input order \(000,\ldots,111\), are
\[
\begin{array}{c|rrrrrrrr}
 & 0&1&2&3&4&5&6&7\\\hline
 M_0 &0&1&5&5&6&7&7&7\\
 M_1 &0&1&1&1&2&3&7&7\\
 N_0 &0&2&2&2&4&6&6&6\\
 N_1 &0&1&1&2&4&5&5&6
\end{array}
\]
For every lower row use \((1+B+C)x_h\), independent of \(\beta\). Thus the lower word is retained at three-bit inputs \(0,3,4,7\) and cleared elsewhere. The upper lists are increasing. At every repeated adjacent upper value the earlier input has cleared lower word. This proves order on arbitrary raw inputs, including arbitrary tails. At input \(000\) each pad keeps its three bits zero and retains the full lower word.

The upper pad tables are jointly quadratic in \((A,B,C,\beta)\). On \((A,B,C,x_h,\beta)\), compare the homogeneous quadratic parts of \(M_\beta+N_\beta\) and \(C_\beta+P_\beta\), in every output row. They agree. The four tables and this coefficient equality are exact finite computations on a five-bit cube. The tail coefficient check can also be read directly from the formulas: the carry and copy tails share their physical tap \(B\), so all terms on an arbitrary row below the three-bit plane cancel. [Lean coefficient and order checks](DegreeSixArithmeticPads.lean) · [Axiom audit](degree-six-arithmetic-pads-audit.log)

For completeness, view the transition (2) as a polynomial in its four phase coordinates \(s_2,s_1,s_0,\ell\) with coefficients in the joint state-and-direction polynomials of degree at most two. The coefficient of the full degree-four phase monomial is the xor of all 16 values. Its homogeneous quadratic part is zero. Indeed \(L\) occurs twice, \(C_\beta+P_\beta+M_\beta+N_\beta\) has zero homogeneous quadratic part, and the other choices are affine. Consequently every state-and-direction monomial of degree two has a phase coefficient of degree at most three. Those of degree at most one can have degree four. The full periodic arithmetic has joint degree at most five. Selecting it with the single high mode bit \(u\) gives at most six. Together with the validation mode this establishes the claimed total degree without relying on a sparse address predicate or on legality of the arithmetic inputs for order.

## Width and transfer

Both \(S+1=O(\log(m+2))\) and the number of phase and repetition bits are polynomially bounded; the physical width is \(2^{S+1}=m^{O(1)}\) for \(m\ge2\), with the singleton case immediate. Gate traces and challenges have polynomial lengths in the old description and width; no clock field has an explicit exponential table. Each output polynomial has polynomial length because its joint degree is at most six, with a fixed-size table for the phase selector. The extra raw bit is updated independently as described. Every individual letter is ordered on the entire physical binary chain. The correctness and size claims are uniform.

Encode the original starts and forbidden finishes at canonical boundaries and place the probe at the encoded original layer and state. Induction over the factors and old slots gives exact raw encoded trajectories there. Positive forcing still has its reached probe, negative forcing still has its suffix to a taboo, and safety survives. Ordered old cut boundary labels extend through each macro by forward images of its selected entering states. PSPACE membership follows by maintaining the binary address and current state and simulating the suffix; the canonical backward cut gives the promised forced label on safe inputs. For shared source families, prefixing the original binary address by its input bits and appending the same zero fields preserves the direct projection at the probe.

## Retract the full state chain at the same degree

Pad the logical chain to \(M=2^b\) states. If padding is required, prepend a logical letter fixing the original states and sending every added state to the last original state. Extend each subsequent old letter on the added states by its last original value. The padded logical product has exactly the old rank, including for an empty old word.

Choose \(p\) for the padded width and use a full raw register of \(W=b+3+2p\) bits, including \(\chi\). The old arithmetic can use this larger register. Its local carry and copy planes and pads are unchanged, and each intended shift still stays below saturation. A canonical old-layer state is \(8w+5\) in the full raw register. Let \(H=2p\), and put
\[
 L_*(y)=\min(2y,2^W-1),\qquad
 R_*(y)=\lfloor y/2\rfloor,\qquad
 N_\beta(y)=8\lfloor y/8\rfloor+5\beta .
\]
These maps preserve numerical order. Each bit of \(L_*\) is the OR of the original highest bit and a shifted input bit, or just the highest bit for the lowest output. Thus \(L_*\) has degree at most two. The other two maps are affine jointly in the state and \(\beta\). The composed clamp satisfies
\[
 R_*^H L_*^H(y)=\min(y,2^{b+3}-1).
\]
The unsaturated branch shifts \(y\) up and back, and the saturated branch shifts \(2^W-1\) down to \(2^{b+3}-1\). Applying \(N_\beta\) afterward yields exactly the range \(8w+5\beta\) for \(0\le w<M\), with each such code fixed. [Lean retraction](OrderedRankRetraction.lean)

Prepend one binary clock sector, using a new leading bit \(v\). On \(v=1\) execute the original compiled word at the old clock address. On \(v=0\) keep the \(u=1\) arithmetic mode **exactly as before**. Replace only the \(u=0\) validation mode by the clamp and normalization. The two low arithmetic stage bits select \(L_*\), then \(R_*\), then \(N_\beta\), then identity, regardless of the third stage bit. Each choice occupies \(p\) repetitions of both low slots, giving \(H=2p\) applications. The resulting cycle repeats twice for every challenge. The normalization is idempotent for a fixed direction. At each arithmetic entry the marker is \(\beta\) and the scratch is zero, so the arithmetic preserves \(w\). The end of the sector is at the end of a downward direction with all challenge bits one. It leaves marker one, scratch zero and \(\chi=1\), so it yields exactly \(8w+5\). Every canonical code at the start of the sector returns to itself. All intermediate physical letters preserve order on the full state domain.

The retraction mode has degree at most four before selection by \(u,v\). The old validation mode also has degree at most four before these selections. Each is multiplied by a degree-two selector, while the old degree-five arithmetic mode still has only its original single selector \(u\). The fresh flag row can be overridden on \(u=v=0\) with the same degree-two selector. Thus **the full decoder still has joint degree at most six**. The bit count \(W=O(\log(m+2))\) gives polynomial physical width. The prefix has power-of-two length and runs complete repetitions of all lower fields. For power-of-two padding of the old logical width without disturbing a shared probe, use a leading old clock field for a full aligned prefix of the idempotent logical padding-collapse letter. Old probe addresses occupy the sector \(v=1\) with their original literal fields. The finite projection and the boundary simulation prove exact product rank on the full chain, as well as safety and forcing.

For the rank lower bound use the [ordered rank-one versus rank-two words](./ordered-two-letter-compilation.md), padding by isolated fixed states for any fixed threshold \(r\). The same source provides threshold trajectories and shared safe probes of exact rank one. Equivalently, the shared quantified construction can first reset the old chain to a single start while preserving the reached positive probes and all negative suffixes. On these succinct inputs endpoint simulation uses polynomial space. A rank threshold is checked by enumerating starts and product images in polynomial space. The polynomial-time reductions preserve the stated promises. In particular, a common polynomial bound on ordinary indexed cut sizes for safe degree-six words of rank one is equivalent to \(\mathsf{PSPACE}\subseteq\mathsf{P/poly}\), by fixing the shared graph at each input length and projecting its probe. The reverse direction uses polynomial-space backward safety evaluation with the full description and query as input. This improves the degree-fourteen full-rank test in the [previous binary construction](./joint-degree-pspace-binary.md).

## The obstruction to shortening the arithmetic selector

Validation and retraction can both be restricted to degree five including their mode selectors. In validation, put \(Q+S_w\) into the fresh flag and use the same trace gate at every validation slot. The work field is invariant in this mode, so the new flag is constant on each work block at a fixed layer and preserves order. A failed trace or work equation is still detected by a unit challenge. Any erroneous flag persists through enough repeated slots to be read, and a valid match is never rejected. The validation rows then have degree at most three before the two-bit mode selection.

For the rank prefix, choose \(W=b+3+4p\) bits and replace the local four-stage sequence by \(L_*,L_*,R_*^2,N_\beta\), each for \(H=2p\) slots. The clamp shifts left and back by \(4p\) in total. The two left stages have a single-bit selector and degree two, and the other two maps are affine. This gives degree at most three before the two-bit mode selection. These two changes leave the arithmetic mode as the sole source of joint degree six.

There is a four-stage variant before padding. At the validation exit duplicate the marker into arithmetic scratch \(s=b\). Use AND of \((b,s,\chi)\) for upward trace validation and OR for downward trace validation. These guards are ordered and reduce to the original marker rules on \(s=b\). The carry word then adds \(s\) for the upward scan and subtracts \(1-s\) for the downward one, so it changes the level precisely on a match. It ends with \(b=s=\beta\). This removes both explicit parity stages, leaving \((L,I),(C_\beta,R),(P_\beta,L),(R,I)\) over three scheduler bits. The full degree-six term still occurs.

In this shorter schedule, padding both spare slots with degree-two maps that individually fix the intended states cannot cancel that term. For \(m\ge4\), fix the direction and take unmatched states \(b=s=\beta\) with work \(w=0,1,2,3\). In the spare left slot after \(p-2\) shifts, the four states vary exactly in bits \(x_{p+1},x_p\). The same holds in the spare final right slot after two shifts. In the unmatched case the carry and copy leave the arithmetic value unchanged and restore the offset of \(p\) left shifts with zero low fill. Fixing either two-dimensional subcube forces the \(x_{p+1}x_p\) coefficient of any quadratic pad in row \(p+1\) to vanish. The two copies of \(L\) cancel in that coefficient. The carry contributes one and the copy contributes zero, so the full cubic scheduler coefficient remains one there. A degree-five construction needs a different schedule or compensation that can change these intermediate states.

Lean checks the pad monotonicity, coefficient cancellation and the finite clamp. The arithmetic assembly, clock selection, transfer to complexity classes and the four-stage obstruction are written arguments. [Pad audit](degree-six-arithmetic-pads-audit.log) · [Retraction audit](ordered-rank-retraction-audit.log) · [Finite assembly replay](check-degree-six-assembly.py) · [Replay output](degree-six-assembly-replay.log)
