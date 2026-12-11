# Ordered products at joint degree four over F₃

**Theorem.** A binary-indexed word of ordered self-maps on an \(n\)-state chain, given by a transition circuit and a binary horizon, has a uniform compiler to ordered letters on a full numerical binary chain of \(n^{O(1)}\) states. Each output bit is a polynomial over \(\mathbb F_3\) of total degree at most four jointly in the raw state and clock bits. Each binary clock assignment gives an ordered letter on the full raw chain. At checkpoints the word acts on a fixed increasing encoding of the old states. The checkpoint addresses and encoded state bits are projections with constants.

The construction preserves both certificates for a forced cut label. Endpoint evaluation and the forced label of a safe word are PSPACE-complete at joint degree four and polynomial physical width. The [odd-field product algorithm](odd-prime-ordered-word-products.md) gives a polynomial-time upper bound at joint degree three with this width, using the cubic-unit theorem from the literature. Both results use binary state and clock codes.

## A right sweep with lower degree in characteristic three

Let \(P\) be a power of two. Put \(a=P/2-1\), choose \(k+e=2a\) and \(d=k-a\ge2\), and put \(m=2^k\), \(M=m2^e\), \(K=m-2^d\). The work register ranges over \([0,8mM)\) and is written \(X=2mV+mB+T\). Its scratch suffix has \(e+2\) bits \(y_0,\ldots,y_{e+1}\), in decreasing significance. A packet executes \(P\) left and \(P\) right slots. Its sign \(\sigma\) is the low packet address bit. In the right sweep \(\rho\) is the bit of weight \(P/2\) in the local slot. As usual, the left map saturates \(2X+y_0\) at \(8mM-1\). Below saturation its high scratch rows shift and on saturation they are ones. The lowest scratch row is one common Boolean expression in both phases.

On the right, update \(V\) by subtracting \(M\) when \(V\ge2M\), or halving with floor otherwise. Put \(A=V\bmod2\). The new carry \(B'\), most significant tail bit \(E\), and each lower tail bit \(L\), with incoming shifted bit \(Z\), use this table:

| \((\sigma,\rho)\) | \(B'\) | \(E\) | \(L\) |
| --- | --- | --- | --- |
| \(00\) | AND\((A,B)\) | XOR\((A,B)\) | \((1-B)Z\) |
| \(10\) | OR\((A,B)\) | XNOR\((A,B)\) | \(BZ+1-B\) |
| \(01\) | OR\((A,B)\) | XNOR\((A,B)\) | \((1-B)Z\) |
| \(11\) | \(A\) | \(0\) | \(BZ\) |

For a row with mode values \(F_{ij}\) use its multilinear interpolation
\[
F_{00}+\sigma(F_{10}-F_{00})+\rho(F_{01}-F_{00})
 +\sigma\rho(F_{11}-F_{10}-F_{01}+F_{00}).
\]
The mixed differences of the three displayed rows are \(B-A\), \(1\), and \(B-1\), respectively, in \(\mathbb F_3\). For the carry the quadratic terms make \(3AB\); for the first tail bit they make \(-6AB\). Thus each right work row has degree at most three before selecting the physical phase. The upper-word operation has degree at most two, by selecting the fixed bit wiring on its top input bit and using \(10\mapsto01,11\mapsto10\) in its high branch. Selecting left and right with the phase bit gives degree at most four.

Here are the ranges of \((B',T')\), in the order of the four input pairs \(AB\). Intervals are half-open.

| Mode | \(00\) | \(01\) | \(10\) | \(11\) |
| --- | --- | --- | --- | --- |
| \(00\) | \(0,[0,m/2)\) | \(0,\{m/2\}\) | \(0,[m/2,m)\) | \(1,\{0\}\) |
| \(10\) | \(0,\{m-1\}\) | \(1,[0,m/2)\) | \(1,\{m/2-1\}\) | \(1,[m/2,m)\) |
| \(01\) | \(0,[m/2,m)\) | \(1,\{0\}\) | \(1,[0,m/2)\) | \(1,\{m/2\}\) |
| \(11\) | \(0,\{0\}\) | \(0,[0,m/2)\) | \(1,\{0\}\) | \(1,[0,m/2)\) |

The upper-word map is strictly increasing except when low adjacent even and odd inputs give the same quotient. The displayed table covers all comparisons in these fibres. On the right write \(y_0=\sigma\) and \(y_1=\sigma+\sigma\rho(B-1)\). Call \(B=\sigma\) the active branch. Each other non-bottom scratch row is either a clock-only Boolean value or
\[
    \sigma+(1-B-\sigma)E_i(t,T\mathbin{\gg}1).
\]
Here \(E_i\) is a Boolean polynomial of degree at most two in the writer address and the indicated tail bits. On the inactive branch this row is the constant \(\sigma\); on the active branch it is \(\sigma\) with the test bit flipped in. Its degree is at most three before phase selection.

On a tied work fibre inside one \(AB\)-band, the active tail shift fixes \(T\mathbin{\gg}1\). Within an inactive band the scratch is fixed. In modes \(00,01\), the sole cross-band tie goes from the inactive \(01\) band with all tested rows zero to the active \(10\) band. In mode \(10\) the tie goes from active \(01\) to inactive \(10\) with tested rows one. In mode \(11\) the ties \(00,01\) and \(10,11\) are separated by the marker \(y_1=B\). Pure clock rows are shared across each comparison. This proves numerical order on the whole chain, including all old scratch values. The left order follows from the shift and saturation. The common bottom row has its own degree budget and is never multiplied by the phase bit.

## Alternating adjacent updates

The half-code before the first left letter is \(m+u\) for sign zero and \(m+K/2+u\) for sign one. Its highest scratch bit is \(1-\sigma\), from the previous writer. The first left letter therefore produces \(2m+2u+1\) or \(2m+K+2u\), respectively. Write this as \(2m+w\). The scratch rails \(y_1,\ldots,y_e\) become the \(e\) low pad bits of the expanded upper word \(2^e(2m+w)+P_{\rm pad}\). The old lowest scratch bit becomes the initial physical carry \(B\).

The first right slot subtracts \(M\). It reads the same low digit as the following slot, both with \(\rho=0\). Protect \(y_e\) as a neutral pad. The next \(e\) slots, numbered \(1,\ldots,e\), read the pads from low to high. Pad \(y_i\) is read at slot \(e+1-i\). They all have \(\rho=0\). A neutral pad is the previous writer's sign \(1-\sigma\). On such a digit the early AND or OR retains the physical carry. Flipping a pad makes \(B=\sigma\), which clears the effective move bit \(\delta\) encoded by \(B=\sigma\oplus\delta\). Subsequent pads retain the cleared value. Thus the actual move bit is the nominal one guarded by all pad tests. In particular \(y_1\) is neutral when written at the active end of a live packet.

The next \(d\) processed bits of \(w\) have \(\rho=0\). With sign zero, carry and emission are ordinary addition of \(\delta\). With sign one they are ordinary subtraction of \(\delta\), with \(1-B\) as pending borrow. The inactive fill is the sign bit, so it preserves the already emitted low-digit prefix. This prefix consists entirely of the sign bit while the carry or borrow stays pending. Once it clears, all further tail rows shift. Take \(2u+1+\delta<2^d\) in the positive case and \(\delta\le2u<2^d\) in the negative case. Thus the carry or borrow clears before the high \(a\) bits, at which point the live input has \(A=B=\sigma\). The late positive mode writes ones for the high tail bits and retains \(B=0\). The late negative mode writes zeros and retains \(B=1\). Consequently immediately before the final right slot the tail is
\[
T=K+2u+1+\delta\quad\text{or}\quad T=2u-\delta.
\]
There have been \(k\) data slots, so every old tail bit has been discarded. The final input has \(V=A=1\), \(B=\sigma\). Both late modes give \(V'=0,B'=1,E=0,L=Z\). Thus the output work is \(m+\lfloor T/2\rfloor\), which is exactly the next sign's half-code for \(u+\delta\) or \(u-\delta\). The low \(d-1\) bits of \(T\mathbin{\gg}1\) at this slot are the new logical ordinal; the offset \(K/2\) is divisible by \(2^{d-1}\). The writer can therefore compare the updated ordinal with its next target in the tested scratch rails.

For \(b\) logical work bits and \(O(b)\) tests choose \(P=4D\), with \(D\) a power of two at least \(b+8\) and at least the number of tests plus four. Take \(e=D\), \(k=3D-2\), and \(d=D-1\). Use rows \(2,\ldots,e-1\) for tests. The total raw address has \(8D+1=O(b)\) bits.

## From linear trace checks to signed commands

A fan-in-two AND gate with Boolean inputs \(a,b\) and output \(y\) has the following exact linear verification over \(\mathbb F_3\), with new Boolean slack bits \(u_1,u_2,u_3\):
\[
    a-y=u_1,\qquad b-y=u_2,\qquad a+b-y=u_3.
\]
The first two equations force \(y\le a,b\). Under those inequalities the last equation excludes \(a=b=1,\ y=0\) because its left side is then \(2\). Every correct gate has unique slack values. NOT uses one linear equation. Thus, for a deterministic circuit giving a candidate target \(j\) and an enable bit, there is one passing Boolean gate trace when the factor is enabled and zero otherwise. Include a separate bit required to be zero so that the last all-ones proposal always fails.

For the linear residuals \(L_i\) of a proposed trace let
\[
 R=\sum_i(r_i-r_0)L_i.
\]
The full binary challenge cube includes the all-zero and all-one challenges with \(R=0\). If any residual is nonzero, take its unit challenge and the complement of that challenge. Their images are the two nonzero field elements. Hence an invalid trace sees every field value. A valid trace sees only zero.

Use logical work \(u=2x+f\) with flag \(f\). The requested direction bit is \(d_0\), zero for up. Each proposed trace is followed by four stages \((h,\gamma)=00,01,10,11\), and each stage scans the whole challenge cube. After the challenge bits place two initiation bits \(c_1,c_2\), flag metadata \(p,c,s\), and the physical sign bit \(v\), in that order. Every combination is scanned. The writer's common bottom scratch bit is
\[
B_{\rm next}=
\big(R+(1-\gamma)(1-v)+\gamma v+(1-h)(c_1-c_2)\big)^2 .
\]
It is Boolean of joint degree at most four. The next physical sign is \(1-v\).

Use the following pad tests:

* Pure clock pads block the idle stage \(01\) and require the consuming sign to be \(d_0\oplus h(1-\gamma)\). The pads themselves equal \(v\oplus \gamma(1-h)\) and \(1\oplus d_0\oplus h(1-\gamma)\), respectively, interpreted as Boolean bits with their multilinear polynomials over \(\mathbb F_3\). Both have degree at most three before physical phase selection.
* Two pure pads test \(p+2c=d_0+h\) and \(p+c+s=1\). Each takes \(v\) XOR the square of its linear residual, at degree at most three. The second equation ensures \(p+c\le1\), so the first equation is integer equality on \(\{0,1,2\}\). For either stage input \(d_0,h\) there is exactly one passing triple, with \(p=d_0\oplus h\).
* The state pads test \(f=p\) and every bit of \(x=j\), with XOR errors of degree two and the inactive substitution from the right-sweep formula. The target test is present at all stages.

For \(x\ne j\) all packets of this candidate preserve the ordinal. For \(x=j\) the four stages act as follows.

1. In \(00\), at direction \(d_0\) a move acts on flag \(d_0\), changing it to \(1-d_0\) without changing \(x\). Before this stage ends a move is offered for that direction: \(c_1-c_2\) ranges over all three field elements independently of \(R\), and the sign and metadata checks have a passing slot for each choice. Once armed the flag cannot move again in this stage.
2. Stage \(01\) is masked.
3. In \(10\) the sign is \(1-d_0\) and the allowed flag is \(1-d_0\). For a valid trace the physical carry is \(1-v\), equal to the consuming sign, so no move is enabled. An invalid trace sees all residues, so some challenge produces the other carry and changes the flag back to \(d_0\) within the same \(x\). The sign and flag tests preserve that disarming for the rest of the stage.
4. In \(11\) the sign is \(d_0\). A valid armed trace has nominal carry \(v\), so it moves once from \(j\) to \(j+(-1)^{d_0}\). The direction and flag or the target then mask additional slots. An invalid trace has flag \(d_0\) and its execution is masked.

All degree bounds refer to the raw bits. The linear certificate residuals may involve input bits preserved in a higher state field. The bottom rail then depends on those bits but is still common to both physical phases, and order is checked at each fixed higher field.

## Simulation and readout

Factor each old ordered map as in the [binary-field compiler](cubic-polynomial-width-compiler.md#compiling-arbitrary-ordered-letters). For a power of two \(M_0\ge\max(n,2)\), represent old states \(i\) by \(M_0+i\). Move the source positions in descending order up to \(2M_0+F(i)\), then move these high positions in ascending order down to \(M_0+j\). Only intended merges occur. Both lists have polynomial length. Pad to powers of two and reserve the last down factor as disabled. A polynomial-size deterministic circuit evaluates the requisite factor from the old clock and its slot, and the linear equations above verify its trace.

The final disabled factor has no passing trace. Each logical work value \(x\) has a proposed trace with target \(j=x\), since its target field is freely enumerated. Each of those proposals leaves flag one because the direction is down and the trace fails. Other targets preserve the state and the flag. This normalizes the flag on the whole live interval at each boundary.

Let \(A_0\) be the number of writer packets per old layer, a power of two. Initialize packet zero with work \(m+u\), \(u=2(M_0+i)+1\), \(y_0=1\), \(y_1,\ldots,y_e=1\), and bottom carry zero. This is a positive no-op and it writes the first command. Writer packets \(0,\ldots,LA_0-1\) take effect in consuming packets \(1,\ldots,LA_0\). The checkpoints are just after the first left slot of packet \(tA_0+1\), at layers \(2P(tA_0+1)+1\) for old boundaries \(0\le t\le L\). Their clock address is the old \(t\) with a fixed suffix.

At a checkpoint the sign is negative and work is \(2m+K+4(M_0+i)+2\) for the represented old state \(i\). Its bits are fixed bits and copies of \(i\). The writer had all fields below \(t\) zero; in particular its target proposal and desired flag bits were zero. All pure scratch rows are constant there, and the state tests were either projections of the updated \(x\) or the fixed flag. The first left step shifts them and writes a constant bottom bit from its own clock. Thus the whole checkpoint state encoding is increasing and consists of projections with constants, including the copied scratch bits.

Use the initialization images of the allowed old starts and the checkpoint encodings of the old terminal taboo states. Both the forward trajectory from a start and a suffix trajectory from a probe reproduce the old product at the checkpoints. Safety and a forced label therefore transfer in both directions of the forcing argument. Applying this to the [shared quantified-truth graphs](ordered-quantified-probes.md) gives PSPACE-hard endpoint and safe forced-label families at polynomial physical width, with one graph per input length and projected readout addresses. Simulation uses polynomial space. In the safe case the suffix-taboo test gives the forced label. This gives the same cut synthesis and circuit-size equivalences as for the binary-field compiler.


The [full-chain rank reduction](ternary-quartic-rank.md) uses a rotated clock and attains the exact promise one versus two on the whole initial chain, with every clock address ordered. With the overflow list omitted it also gives safe forced-label instances of fixed rank one or two. In the rank-two case the upper orbit has work at least \(4m\) after the first left slot of a checkpoint, while every valid checkpoint code has work below \(3m\). The quantified source can start in band zero alone, preserving both the true probe trajectory and the false probe's rejecting suffix.

An invariant high state field \(z\) gives a counting extension. Each bit of \(z\) enters only the source factor evaluator's verified linear equations, preserving the guard degree and the order within each lane. The rank is \(2^{|z|+1}-\#\{z:\text{the threshold is met}\}\). The width grows by \(2^{|z|}\). For an exact binary promise \(R,R+1\), take \(s\) to be the largest power of two at most \(R\), make \(R-s\) lanes constantly false, one lane compute the source, and the rest constantly true.

The same construction also gives a bound over every fixed odd prime \(p\ge5\) at joint degree \(2(p-1)\). The right work rows then have degree at most four before phase selection, and the order tables are unchanged. Replace the square tests on linear residuals by \((p-1)\)-st powers. Give each residual \(p\) challenge taps, so their sum over the binary taps ranges over the whole field and vanishes at both endpoints. Give the initialization term enough independent binary taps to cover the field as well. The common bottom rail has degree at most \(2(p-1)\), and the pure linear-test pads have degree at most \(p+1\) after phase selection. The two flag metadata equations still encode the ordinary sum \(d_0+h\), since their integer ranges have no wrap into the required values.


## A same-modulus circuit lower bound

Over \(\mathbb F_p\), each bit of the degree-\(r\) decoder is a \(\mathrm{MOD}_p\) gate fed by ANDs of fan-in at most \(r\). Use repeated wires for coefficients and a constant offset to test residue one. The explicit polynomial description gives a polynomial number of gates and depth two. This applies to the full-rank-one preparation as well.

For \(p=3\), use the shared quantified-truth source with a single unused quantified variable and matrix \(\mathrm{MOD}_2(X)\). The verifier circuit is linear-size, the source width is constant and the source returns to band zero after each pin block on its designated start. The resulting physical width is constant. The rank-one preparation allows every physical start while keeping the fixed probe and its rejecting suffix. Restricting any coherent cut circuit by the projected probe address computes parity. The [Razborov–Smolensky lower bound](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf) therefore forces \(\exp(n^{\Omega(1)})\) gates in every fixed-depth \(\mathsf{AC}^0[3]\) family of coherent cuts. This gives a depth-two \(\mathsf{AC}^0[3]\) transition decoder and an unconditional cut lower bound in the same gate basis. The corresponding construction over any fixed odd prime uses degree \(2(p-1)\), with parity as the matrix again. One can also use the fixed-rank-two preparation.

Lean checks the key mixed differences and the local work and scratch order cases. The full-time assembly, arithmetic recurrence and reductions are proved in the text. [Lean](TernaryQuarticPacket.lean) · [Axiom audit](ternary-quartic-packet-audit.log) · [Direct replay](check-ternary-quartic-packet.py)
