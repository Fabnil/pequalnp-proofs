# Second-level forced readout on sixteen states at joint degree three

There is a uniform reduction of \(\Sigma_2^{\mathsf P}\) to a safe forced probe on sixteen numerically ordered states. The state and clock transition has joint multilinear degree at most three over \(\mathbb F_2\). The start is state 3, the queried state is 11 at a fixed pass boundary, and the sole forbidden finish is the top state 15. The graph is generated per supplied instance. A lexicographic endpoint family on the same sixteen states is \(\Delta_3^{\mathsf P}\)-complete.

The new step is an outer scan that uses the no-witness outcome of the [eight-state decoder](pure-cubic-eight.md) as the accepting flag for each outer candidate. One extra high bit accumulates those flags. The coefficients of its latch depend on one phase bit, so the joint degree remains three.

## Trace checks and clock fields

For an instance of a predicate \(\exists x\;\forall y\;V(x,y)\), hardwire the supplied input into a polynomial-size fan-in-two circuit for \(\neg V\). An inner candidate \(a\) consists of a proposed \(y\) and the gate output bits of a proposed circuit trace. Each gate equation \(P_i(x,a,Z)=0\) has degree at most two. The circuit is evaluated on \(x,y\), with \(x\) a clock field that stays fixed throughout the inner scan. The last equation is
\[
 (1+Z)(W+1)=0,
\]
where \(W\) is the proposed output of \(\neg V\), and \(Z\) is a leading finalization bit. For \(Z=0\) the equations certify a bad \(y\). For \(Z=1\) the output condition is relaxed, so every fixed \(x\) has at least one valid inner candidate, since the correct trace exists for every \(y\).

Use challenge field \(r=(r_0,r_1,\ldots,r_h)\) and
\[
 Q_Z(x,a,r)=\sum_{i=1}^{h}(r_i+r_0)P_i(x,a,Z).
\]
For fixed \(x,a,Z\), this is zero at every challenge exactly when all the equations hold. The all-zero and all-one challenges always give zero. Its explicit coefficient list uses \(O(h)\) monomials before cancellation.

The clock fields in decreasing significance are
\[
   (Z,\sigma,x,\gamma,a,\alpha,\beta,r,u_1,u_0).
\]
The three legal outer passes are \((Z,\sigma)=(0,0),(0,1),(1,0)\), in that order. Put \(s=Z+\sigma\). For fixed \(x\), the \(\gamma=0\) half is one complete inner scan and the \(\gamma=1\) half is the latch. Each half is padded by exactly the displayed lower fields. If \(|x|=k\) and \(|a|=p\), each outer pass has length \(2^{k+p+h+6}\) and the horizon is three times that number. The probe layer is the first layer of the second pass. The decoder is defined on the unused fourth block as well.

## All physical output polynomials

Write the four state bits in decreasing significance as \((G,A,B,C)\). Let
\[
 e=u_0+\alpha+\beta+1+s,\qquad
 j=Q_Z+1+u_0+\alpha u_0+\alpha\beta+1+s+\gamma Z .
\]
With all arithmetic over \(\mathbb F_2\), define
\[
\begin{aligned}
 G' &=G+\gamma\bigl(G+GA+(1+s)(G+A)\bigr),\\
 A' &=(1+\gamma)\bigl(AB+e(A+B)\bigr)+\gamma s,\\
 B' &=(1+\gamma)\bigl(AC+e(A+C)\bigr)+\gamma(1+s+Z),\\
 C' &=j.
\end{aligned}
\]
The displayed expressions expand to explicit coefficient lists in polynomial time. Each of the upper polynomials is of joint degree at most three, since \(e,s\) are affine and their conditional quadratic terms have a single latch factor. The scalar \(j\) is also of degree at most three and does not depend on the state. The mixed monomials \(\gamma GA,\gamma AB,\gamma AC\) change the quadratic part in the state with time, placing this construction outside the [fixed state-quadratic hierarchy bound](fixed-state-quadratic-clock-ph.md).

At \(\gamma=0\), the top bit is preserved. On the contiguous eight-state half for each value of \(G\), the low update is exactly the ordered inner letter, reflected when \(s=0\). At \(\gamma=1\) the top bit is OR of \(G,A\) when \(s=0\) and AND when \(s=1\). These are nondecreasing on the numerical input pair \((G,A)\), and all three lower output bits are fixed by the letter address. Thus every letter is ordered on the full state chain.

## One outer candidate writes a result or preserves the old result

When \(Z=0\), say that an outer candidate \(x\) passes if it has no bad \(y\). For the ordinary inner scan, the exact [eight-state product table](pure-cubic-eight.md#exact-product-ranks) sends 3 and 4 to 0 when no inner candidate is valid, and to 6 otherwise. Its bitwise reflection exchanges source states 3 and 4, and sends them to 7 in the first case and 1 in the second. The row \(A\) at the inner endpoint thus equals \(1+s\) if \(x\) passes and equals \(s\) otherwise. The top \(G\) has not changed.

At the first latch letter, the OR or AND therefore writes \(1+s\) when \(x\) passes and preserves \(G\) otherwise. Every later latch letter preserves this new value because the first latch wrote \(A'=s\). The lower state after the final latch is
\[
 4s+3(1+s+Z),
\]
where the multiplication by 4,3 and the last addition are on integers and \(1+s+Z\) is a Boolean bit. Indeed the final latch address has \(\alpha=\beta=u_0=1\) and all challenge bits one, so \(j=1+s+Z\). For \(Z=0\) the lower boundary state is 3 or 4, both valid initial states for either orientation of the next inner scan.

## Safety and a top-only forbidden state

Let \(T\) be the truth value of \(\exists x\;\forall y\;V(x,y)\). Start at 3, so \(G=0\) and the lower state is 3. In the first pass \(s=0\) the latch sets \(G\) if an outer candidate passes. The endpoint is 11 when \(T=1\) and 3 when \(T=0\).

In the second pass \(s=1\), the latch clears \(G\) when an outer candidate passes and otherwise keeps it. The actual start after these two passes is 4 in both cases. The trajectory from the hypothetical probe state 11 at the boundary reaches 4 when \(T=1\) and 12 when \(T=0\).

The third, finalizing pass uses \(Z=s=1\). Its relaxed trace condition ensures a valid candidate in each inner scan. Therefore each ordinary inner product sends any lower starting state to 6, even when the preceding finalizer left state 7. The latch ANDs \(G\) with \(A=1\) and so leaves \(G\) unchanged. Its final lower state is 7. The actual run ends at 7, while the hypothetical probe ends at 15 on a negative instance. On a positive instance the actual start reaches that probe. Forward closure thus forces the label \(T\) in every coherent cut, with only state 15 forbidden at the horizon.

The reduction uses one word for each supplied instance. The truth value or any witness is absent from the address of the probe. One graph per external input length is also possible with a growing width: retain the input bits as an invariant high state field \(U\); include a guessed copy \(U'\) in the inner candidate; and add the linear trace equations \(U_i+U'_i=0\). Those equations introduce only mixed quadratic terms in \(Q_Z\), while the other trace checks use \(U'\) in the clock. The state width is then \(16\cdot 2^{|U|}\), with one allowed start and forbidden finish per \(U\). This version does not give a shared graph on just sixteen states.

## Lexicographic endpoints

Drop the finalizer and set \(Z=0\). Change \(s\) to \(1+L(x)\), where \(L\) is a designated bit of the outer candidate. This is still affine in the address. Begin at state 3. The block update shows that the final top bit is \(L(x)\) for the lexicographically last passing candidate, with default zero.

Use the existential candidate fields for a guessed oracle transcript of a deterministic polynomial-time \(\Sigma_2^{\mathsf P}\)-oracle machine, a designated deterministic outcome bit, and the existential witnesses for its guessed yes answers. The transcript occupies the highest candidate positions. The predicate \(\forall y\,V(x,y)\) verifies every guessed yes witness against its universal challenges, checks deterministic simulation and the outcome bit, and pads unused reply slots with zero. For any truthful prefix, feasibility of guessing yes at the next active query is exactly the truth of that \(\Sigma_2^{\mathsf P}\) query. Guessing no on the remaining queries allows a completion without further witness requirements. The lexicographically largest feasible transcript is consequently truthful. This gives \(\Delta_3^{\mathsf P}\)-hardness. The endpoint on this verifier-defined family is in \(\mathsf P^{\Sigma_2^{\mathsf P}}\) by binary prefix queries of the form “does some passing candidate extend this prefix?” [Krentel, Generalizations of Opt P to the polynomial hierarchy](https://doi.org/10.1016/0304-3975(92)90073-O)

[Lean](CubicSecondLevel.lean) checks numerical order, the bit formula, exact inner endpoints, the outer candidate update with arbitrary latch colors, and both probe outcomes with final taboo 15. The address scheduling, trace encoding, and complexity reductions are proved in text. [Axiom audit](cubic-second-level-audit.log)
