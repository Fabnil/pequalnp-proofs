# Polynomial-width compilation of ordered words at joint degree three

**Theorem.** A binary-indexed word of ordered self-maps of an \(n\)-state chain, supplied by a transition circuit and a binary horizon, has a uniform compiler to ordered letters of a full binary chain of \(n^{O(1)}\) states. Each output row has joint degree at most three over \(\mathbb F_2\) in raw state and clock bits. Construction time is polynomial in \(n\), the circuit size and the binary horizon length. At specified checkpoints the compiled word acts on one fixed increasing encoding of the source chain. Checkpoint times and encoded state addresses are projections with constants. The construction preserves both witnesses that force a label in a coherent cut.

Consequently a safe forced probe on a polynomial-width jointly cubic word is \(\mathsf{PSPACE}\)-complete, with a uniformly constructible shared hard family. Exact full-chain rank preservation concerns the action on additional physical starts and is a separate question.

## The signed arithmetic interface

Use the [test-pad construction](cubic-target-signed.md) extending [alternating carry and borrow](dense-cubic-bidirectional-arithmetic.md). On in-range compact states, a packet adds its move bit for positive sign or subtracts it for negative sign. The physical signs alternate. The preceding packet's last right slot prepares a nominal guard \(G\) and test pads. It can put a specified degree-at-most-two polynomial \(E_i\) of the new logical bits and the writer address in each test pad. The next packet moves iff \(G=1\) and every \(E_i=0\). A bad pad clears the effective carry before the data digits. Later proper pads preserve this zero, so the next sign's compact encoding is restored in either case.

The degree-three guard is one pure-clock expression common to both physical phases. Each pad test is at most quadratic before multiplication by the left/right selector. The inactive right branch writes a higher scratch prefix distinguishing its whole tail, so the scratch tests preserve numerical order on the full raw chain. The \(b\)-bit case with \(b+2\) tests uses \(O(b)\) raw bits.

## One candidate and its challenge cube

Use work ordinal \(u=2x+f\), logical state \(x\) and flag \(f\). A factor has direction \(d\in\{0,1\}\) (zero means up) and proposed target \(j\). Let \(t\) be the old layer, \(\ell\) the factor index and \(a\) the proposed deterministic gate trace of a factor evaluator whose outputs are \(j\) and an enable bit. Write its quadratic gate equations \(P_i(t,d,\ell,a)=0\), including the equation demanding enable one and a separate certificate bit required to be zero. Thus an enabled factor has one valid trace and a disabled factor has none. The last all-ones trace always fails. The proposed \(j_i\) are raw trace bits.

Give each equation one challenge bit and let
\[
Q(t,d,\ell,a,r)=\sum_i r_iP_i(t,d,\ell,a).
\]
The degree is at most three. At \(r=0\) the value is always zero. The entire challenge cube has value zero iff the trace passes, as witnessed by the unit challenge for each failed equation.

The writer address of a candidate has two stage bits \(h,\gamma\), challenge bits \(r\), then low bits \(c,v\). In chronological order the four stages \(00,01,10,11\) are initialization, idle, validation and execution. The consuming packet has sign \(1+v\), because it immediately follows the writer. Use the nominal guard and error tests
\[
\begin{aligned}
G &=Q+\gamma+c(1+h),\\
E_{\mathrm{idle}}&=\gamma(1+h),\\
E_{\mathrm{sign}}&=1+v+h(1+\gamma)+d,\\
E_{\mathrm{flag}}&=f+d+h,\\
E_i&=\gamma(x_i+j_i) \quad (0\le i<b-1).
\end{aligned}
\]
The final rail stores \(G+1+v\) to account for the consuming sign's carry encoding. Each row is cubic or lower with the degree budget above. The tests act in separate pad rails.

* Initialization uses sign \(d\) and flag \(d\). A move changes the flag to \(1-d\) within the same logical value. For every \(r\), exactly one of the two matching-sign slots has \(G=1\), independently of \(Q\). The flag is armed at the end.
* The idle stage is fully masked.
* Validation uses the opposite sign on flag \(1-d\) iff \(Q=1\). A move changes only the flag, to \(d\). This disarms a failed trace permanently until the next initialization.
* Execution uses sign \(d\) at \(x=j\) with armed flag and \(Q=0\). On a passing trace it sends \(2j+1\) to \(2(j+1)\) in the up case, and \(2j\) to \(2(j-1)+1\) in the down case. The result is disarmed. A failed trace enters disarmed, so every execution slot fixes it.

Enumerating the proposed traces realizes exactly one enabled adjacent move, or the padded identity. Every initialization works from either flag. The last trace of each factor fails and leaves flag \(d\). [Lean verifies the entire candidate scan and the composition over trace proposals](CubicGuardedTrace.lean).

## Compiling arbitrary ordered letters

Let \(M\) be the least power of two at least \(\max(2,n)\) and represent old state \(i\) by logical value \(M+i\). At layer \(t\), process source values in descending order, moving \(M+i\) by unit steps to \(2M+F_t(i)\). Unprocessed sources lie below the current path. Processed endpoints are at or above its destination, by monotonicity of \(F_t\). Thus the only possible collision is an intended merge at the endpoint. This uses at most \(2nM\) moves. Now process the high positions \(2M+j\) in ascending order and move each by \(M\) unit steps down to \(M+j\), for \(0\le j<n\). Lower processed endpoints lie strictly below the current destination and higher unprocessed values lie above its path. This takes at most \(nM\) moves. Pad both lists with disabled factors to the same power-of-two size. The factor evaluator looks up \(t,d,\ell\) by unrolling this polynomial-length procedure and evaluating the source circuit on the given \(t\).

The live \(x\) stay in \([M,3M)\), so \(u=2x+f\) fits in \(b=\log_2 M+3\) bits. The pad construction uses a power of two \(D\ge b+3\), \(D\ge4\), with \(P=8D,\ k=2D-1,\ e=6D-1\). Its physical bit length is \(16D+1\). There is a margin for either sign, including the marker-only moves. Use \(m=2^k\) and \(K=m-2^D\) for its arithmetic register. The full clock fields are
\[
(t,\ d,\ \ell,\ a,\ h,\gamma,\ r,\ c,v,\ \text{physical phase},\ \text{physical repetition}).
\]
Let \(A\) be the number of writer packets per old layer. It is a power of two and \(\log A\) is polynomial in the source description and \(n\). The formulas are explicit polynomials on the full raw state and clock cubes. Their monomial count is polynomial because the degrees are bounded and both bit lengths are polynomial.

## Checkpoints, safety and rank on represented starts

Initialize \(u=2(M+i)+1\) using a half-code whose first left normalization yields the positive compact code. Use the positive base pad and a zero nominal guard so that packet zero leaves \(u\) unchanged. Packet zero writes the tests for packet one. All writer packets \(0,\ldots,LA-1\) therefore take effect in consuming packets \(1,\ldots,LA\). Include the first left slot of packet \(LA+1\) to normalize the final state. At and beyond the old horizon use the same formulas, since the last frame gives the checkpoint before the next action is consumed.

Observe old boundary \(t\) at layer
\[
2P(tA+1)+1 .
\]
This is just after the first left step of that packet. The last executed factor of an old layer is in the down list. Its last trace fails, so its flag is one. The dummy packet zero started with the same flag. Hence at every checkpoint \(u=2(M+i)+1\) for the represented value \(i\). The consuming packet is negative at every checkpoint. Its work is \(2m+K+2u\). Its scratch was just written from the first writer of the next layer, whose fields below \(t\) are zero. In that writer \(\gamma=0\) suppresses every data-address test and \(r=0\) gives \(Q=0\). The final right slot has the sign's active carry branch, so the shadow rows are fixed. The other errors test only the fixed flag and sign. The normalization shifts this fixed scratch prefix and writes a fixed lowest rail. The work word is a fixed prefix, then the bits of \(i\), then fixed low bits, since \(M\) is a power of two and the margin keeps \(4(M+i)+2<2^D\). Thus the full encoded state is one fixed increasing map \(E(i)\) given by projections with constants. The checkpoint time is the raw old address with a fixed suffix since \(A\) and \(2P\) are powers of two and \(2P+1<2PA\).

For a source graph, make the physical starts the prescribed initialization images of the source starts. Their trajectories reach the corresponding \(E(i)\) at the first checkpoint and reproduce the source thereafter. The terminal forbidden set is \(E\) of the old forbidden set. Safety follows. A source probe reached from an allowed start maps to an encoded probe reached from a physical start. If a source probe has a suffix into a forbidden state, its encoded checkpoint probe has the corresponding suffix into the physical forbidden set. These are exactly the two forcing witnesses. More generally the restriction of a compiled cut to the checkpoints is a coherent cut for the source. A source cut extends by taking partial images of its selected checkpoint states between consecutive checkpoints and tracing the physical starts up to the first checkpoint. The same equality of products preserves exact rank on the image of the represented starts. Extra physical states can add image points to the product on the full raw chain.

Applying the compiler to the [shared quantified-truth graphs](ordered-quantified-probes.md) at growing quantifier depth gives \(\mathsf{PSPACE}\)-complete endpoint decisions and safe forced labels in the joint-cubic model at polynomial physical width. Simulation stores the current state and a binary counter. The backward-safety cut evaluates a forced label. Polynomial ordinary indexed cut size for all such descriptions is therefore equivalent to \(\mathsf{PSPACE}\subseteq\mathsf{P/poly}\). One implication uses the shared graph on each input length and projects the forced address. The converse circuitizes the uniform space-bounded backward-safety language and fixes the graph description. Similarly, uniform polynomial-time synthesis of a cut on safe inputs is equivalent to \(\mathsf P=\mathsf{PSPACE}\).

The source uses the classical [quantified truth problem](https://people.csail.mit.edu/meyer/meyer-stockmeyer-word-probs.pdf). The preceding polynomial-width compiler required [joint degree four](quartic-polynomial-width.md). The finite signed arithmetic and guarded trace invariant have separate Lean audits. Full assembly, degree, checkpoint encoding and complexity transfer are proved above. [Trace Lean](CubicGuardedTrace.lean) · [Trace audit](cubic-guarded-trace-audit.log) · [Raw flag-schedule replay](check-cubic-flag-schedule.py) · [Replay output](cubic-flag-schedule-replay.log)
