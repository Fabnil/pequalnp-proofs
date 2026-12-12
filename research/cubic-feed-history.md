# Feedback from a delayed work comparison in a dense cubic packet

There is an ordered jointly cubic decoder that calculates a work-dependent condition, holds it in a lower scratch rail across a right step, and consumes it in the next block's carry. The block can choose any of the four Boolean functions of the highest work bit through two affine clock controls. Its physical width is polynomial in the work range. The work in this family only moves upward. For polynomial physical width its compact trajectory has a polynomial-time evaluator.

## Allow the left phase to read past the first rail

Use the [dense arithmetic frame](cubic-live-transport.md) with \(m=2^k\). Choose \(e\ge1\) and \(p=k+1+e\) a power of two. Put \(M=m2^e\). The work register has \(2k+3+e\) bits, with \(N=8mM\) raw work values. Write

\[
X=2mV+mB+T,\qquad 0\le T<m,\qquad A=V\bmod2,\qquad h=[V\ge2M].
\]

There are \(q\ge e+1\) scratch rails \(y_0,\ldots,y_{q-1}\) ordered from most significant. The left work map is \(L(X,y)=\min(2X+y_0,N-1)\). In the right phase, select \(F\) for \(h=0\) and \(D\) for \(h=1\), with

\[
\begin{array}{ll}
F:\ V'=\lfloor V/2\rfloor, & D:\ V'=V-M,\\
B'=AB, & T'=(m/2)(A\mathbin{\operatorname{xor}}B)+(1-B)\lfloor T/2\rfloor
\end{array}
\]

where the bottom two rows apply in both phases. The upper translation on \(h=1\) relabels only the two highest bits of \(V\); it preserves \(A\). Its affine difference from \(\lfloor V/2\rfloor\) makes the \(h\) selector spatially quadratic. The left work rows are also spatially quadratic.

In the left phase set the new scratch to \((y_1,\ldots,y_{q-1},0)\) for \(h=0\), or to all ones for \(h=1\). These rows have degree at most two. In the right phase let \(W(t,V)\) be a jointly quadratic polynomial independent of \(A\), and use

\[
\bigl(W(t,V),\ (1+B)(T\bmod2),\ (1+B)y_0,\ldots,(1+B)y_{q-3}\bigr).
\]

These rows are jointly quadratic as well. Choosing the phase of every row by one raw clock bit leaves degree at most three. The other low clock bits index the \(p\) repeated letters of each phase. The free clocks in \(W\) may include these slot bits.

All letters are ordered on the full raw state chain. In unsaturated left cases the output work determines \(X,y_0\), and the remaining scratch is moved to the front in its existing order. The shared boundary with the saturated half is ordered because the latter has maximal scratch. In the low input half of the right phase, the four \(AB\) blocks give tail ranges below \(m/2\), the singleton \(m/2\), the range from \(m/2\) to \(m-1\), and the singleton zero with carry one. Their only cross-block overlap is the end of \(01\) and the beginning of \(10\). The work prefix \(V'\) determines \(W\), the \(B=1\) half of this overlap has zero scratch below \(W\), and the \(B=0\) half is ordered using the \(T\)-parity discriminator followed by the old leading scratch prefix. The same comparison of even and odd inputs applies within every \(B=0\) block. On \(h=1\), distinct \(V\)'s have distinct new upper words, and at each fixed \(V\) the \(B=0,1\) work ranges are ordered and disjoint. The scratch has the same order properties there. The two input halves are separated in the new \(V\).

## Exact arithmetic and feedback

Let the initial work be \(2m+w\) with \(0\le w<m\). No left call saturates. Before any of the \(p\) calls its work is less than \(2^{p-1}(3m)=3mM<N/2\). After the left phase the work frame has

\[
V=2^e(2m+w)+P,\qquad B=\eta,
\]

where \(P\) is the number with bits \(y_0,\ldots,y_{e-1}\), and \(\eta=y_e\). This follows from chronological append of the initial scratch bits. Thus the first right letter uses \(D\), sets \(V'=M+2^e w+P\) and sets \(C=(P\bmod2)\eta\) in the carry. The new \(V'\) is below \(2M\), so all \(r=k+e\) remaining right letters use \(F\).

For a carry frame, the quantity \(m(V+B)+(1-B)T\) divides by two with floor under \(F\), as does \(V\). Consequently after those \(r\) right shifts \(V=1\) and the quantity equals

\[
m+w+\left\lfloor (P+C)/2^e\right\rfloor.
\]

When the last two summands total less than \(m\), the final carry is zero. The work is \(2m+w+\lfloor (P+C)/2^e\rfloor\). Thus a low scratch flag in rail \(e\) has become the actual carry input. It increments the work exactly when the \(e\) earlier rails are all ones and the flag is one.

Take \(e=2\), \(q=3\), \(k\ge2\), and \(p=k+3\). Initialize the leading scratch rail to one and let the other two be \(d,\eta\). Let \(\alpha,\beta\) be any two affine clock controls. Use

\[
W(t,V)=1+\alpha(t)(1+V_1)+\beta(t)(1+V_1+V_2),
\]

with \(V_i\) counted from the bottom. Then \(P=2+d\), \(C=d\eta\), and the work increases by \(C\). At the input to the last right letter, \(V=2+\lfloor 2w/m\rfloor\). Hence \(V_1=1,V_2=0\), and the next leading scratch rail is one. The carry potential there is \(2(m+w)+1+C\). Since \(m\) is even, the new second rail \((1+B)(T\bmod2)\) equals \(1-C\), including if an intermediate carry is present.

At the penultimate right letter the input word is \(V=4+\lfloor4w/m\rfloor\), with \(V_2=1,V_1=\operatorname{MSB}(w)\). Its comparison shifts two places down in the last letter. If \(C=0\), the carry stays zero and the new bottom rail equals

\[
1+\alpha_\mathrm{pen}(1+\operatorname{MSB}(w))+\beta_\mathrm{pen}\operatorname{MSB}(w).
\]

If \(C=1\), the second rail after the block is zero, so the next block ignores its bottom rail even when the last carry cleared it. An increment therefore imposes one recovery block. A nonmoving block can preload any of the four Boolean functions of the unchanged top work bit. This gives a repeatable feedback law on the same canonical work band, for all in-range trajectories.

To evaluate this family at polynomial physical width, handle any initially supplied flag directly. After an increment simulate its one recovery block. In a remaining stretch with fixed work, test for the first earlier penultimate slot whose affine clock control writes a one for that work bit. Fixing the lower slot bits leaves an affine predicate on the binary block index. Its first occurrence follows by coefficient tests on aligned address cubes and binary search. It triggers the next increment one block later. At most \(m-1\) increments occur, so this procedure is polynomial at polynomial work width. The block comparison in this construction does not implement a target-specific address check.

## An exact arbitrary-target upward macro

All-one padding need not survive for every work value. The padding itself can record the work tests. This gives a dense polynomial-width compiler for clock-controlled adjacent upward moves with an arbitrary target.

Let \(b\ge1\) be the number of logical work bits. Set \(\ell=b+1\), \(e=2\ell\), \(q=e+1\), and choose the least power of two \(p\ge3b+5\). Put \(k=p-1-e\) and \(m=2^k\), so \(k\ge\ell+1\). Encode a logical value \(j\) by \(w=2^{k-b}j\) in the compact band \(X=2m+w\). Write \(P\) for the first \(e\) scratch bits and \(B_\mathrm{in}\) for the final rail. The latter carries a pure clock Boolean polynomial \(Q\) of degree at most three, which is identical in both phases. Replace only the lowest scratch row in both phases by \(Q\). The left map still appends the old scratch prefix in order, with this new bit appearing only after the first \(q\) left slots. It therefore does not affect \(P\) or \(B_\mathrm{in}\). Putting a common constant in the lowest row preserves every order comparison above. In a right overlap with the earlier \(B=1\) plateau, the lowest bits on both sides have the same \(Q\). The degree remains three.

At each command fix \(\lambda_1=1\), choose \(\lambda_2,\ldots,\lambda_\ell\) as affine clock coordinates held constant through the command, and let \(\mu\) be an execution bit. Use

\[
W_\mu(V)=1+\mu+\sum_{j=1}^{\ell}\lambda_j V_j
\]

in the highest right scratch row. The multiplication by the local left/right phase adds at most one to the degree of the bilinear terms. The common bottom \(Q\) does not need to be multiplied by \(\mu\).

At the last \(\ell\) ordinary right letters write \(c\) for the number of ordinary right letters still to follow, with \(0\le c\le\ell-1\). The work input word to this letter is

\[
V(c)=2^{c+1}+\left\lfloor w/2^{k-c-1}\right\rfloor.
\]

Indeed \(\lfloor (M+2^e w+P)/2^{k+e-c-1}\rfloor\) has this value, since \(P<2^e\) and \(k-c-1\ge0\). If \(w_1,\ldots,w_b\) are the highest \(b\) work bits, then \(V_{c+1}=1\) and \(V_j=w_{c+1-j}\) for \(1\le j\le c\). At \(\mu=1\) the fresh bit at \(c=0\) is one, and for \(c\ge1\) it is

\[
\lambda_{c+1}+\sum_{i=1}^c\lambda_{c+1-i}w_i .
\]

For any target prefix \(z_1,\ldots,z_b\), choose the fixed tap bits recursively by

\[
\lambda_{c+1}=1+\sum_{i=1}^c\lambda_{c+1-i}z_i .
\]

Because \(\lambda_1=1\), subtracting these equations gives a triangular system with unit diagonal. The \(\ell\) fresh bits are all one exactly when the work's highest \(b\) bits equal the target. The map from target prefixes to tap vectors is bijective. Thus raw affine tap bits can parameterize all targets even though their numerical order may differ from that of decoded targets.

### The padding invariant

Let \(C=(P\bmod2)B_\mathrm{in}\). A block moves the work exactly when \(P+C=2^e\). If no move occurs, then the carry is zero throughout the last \(\ell\) right letters. This is immediate if \(C=0\). Otherwise \(P\) is nonmaximal, so a zero in its \(e\) bits clears the carry in at most \(e\) ordinary right steps. The last \(\ell\) letters begin after at least that many steps.

In a nonmoving block, the next \(P\) consequently interleaves the \(\ell\) fresh \(W_\mu\) bits, taken from last to first, with the \(\ell\) highest bits of \(P+C\). The latter claim follows by dividing the carry potential before the slot with \(c\) later letters. Its parity is bit \(e-c-1\) of \(P+C\), since its work-dependent contribution is \(2^{c+1}(m+w)\). The parity of the potential equals the scratch delimiter \((1+B)(T\bmod2)\), also when the carry is one. On a move, \(P+C=2^e\), so all those delimiter bits are zero. Some other rails may also be cleared. In particular the next \(P\) is never maximal immediately after a move.

At a match during execution, as long as the work does not move, the first zero bit of \(P\) at index \(a\) from the top moves to index at least \(2a+1\) or vanishes. The number \(P+C\) is at least \(P\), so it does not shorten the preceding leading run of ones. Inserting a new one before each retained bit gives the bound. Thus at most \(h=\lceil\log_2(e+1)\rceil\) nonmoving execution blocks refill the pad. At a mismatch, at least one fresh top bit is zero in every nonmoving execution block, so its next pad is nonmaximal. In the neutral phase \(\mu=0\) the last fresh bit is zero irrespective of the work. After one neutral block no pad is maximal until execution starts.

### Execute and restore the canonical spacing

Assume the first block is disarmed, meaning \(P\) is nonmaximal or \(B_\mathrm{in}=0\). For one command hold the target taps and \(Q\) fixed in an outer clock cube. Run a neutral half followed by an execution half, both of the same power-of-two number of repeated blocks, at least

\[
1+2^{k-b}(h+1).
\]

If \(Q=0\) or the canonical initial logical value does not match, the work never moves. If \(Q=1\) and the initial logical value is the chosen target, execution raises the raw work exactly \(2^{k-b}\) times unless the requested logical increase is outside the chain. Every time the work increases, the pad becomes nonmaximal and refills in at most \(h\) recovery blocks while the highest \(b\) bits still match. On reaching the next logical code the pad is nonmaximal, and fresh comparisons against the old target keep it nonmaximal. Thus there is no extra move. The output work is canonical, and the final scratch is disarmed in all cases. Consecutive commands can therefore be concatenated.

The target must be below the highest logical value. Its excluded tap vector is all zeros apart from \(\lambda_1\), so a raw bitwise complement of the tap index puts that case last if an initial binary clock interval is needed. The repetitions, scratch width and work bit count are polynomial in the logical width or its logarithm as appropriate. Explicitly \(p=O(b)\) and the physical width is \(2^{O(b)}\).

Consequently affine target taps and an arbitrary pure cubic command bit give a dense joint-cubic compiler for a word of controlled **upward** adjacent moves. At polynomial physical width these words still have polynomial-time endpoint evaluation on canonical codes. At a current logical value, select the next command with the required tap vector and \(Q=1\). The tap constraint is affine in its raw address, and nonzeroness of the cubic \(Q\) on its intersection with a binary interval is polynomial-time decidable. There are at most \(2^b-1\) moves. This is a restriction on the one-direction compiler, alongside the positive target-read and execute construction.

## Why a longer version does not multiply the available comparisons under uniform all-one padding

Consider the same two-phase architecture with \(e=2\ell\), \(\ell\ge1\). A sample that reaches rail \(e\) after the right phase was written \(\ell\) ordinary right letters before its end. On a neutral trajectory with \(P=2^e-1,\eta=0\), the work word before that sample is

\[
\left\lfloor \frac{M+2^e w+2^e-1}{2^{k+\ell-1}}\right\rfloor .
\]

Its later words are successive right shifts. The leading \(e\) rails of the next compact state consist of the two new rails written by each of the \(\ell\) later letters, in reverse chronological order. Thus maintaining all-one padding for all work inputs and all challenge values forces the later \(\ell\) values of the highest scratch row to be one.

Let the free challenge bits be present in parallel at the sample and those later slots. In a quadratic scratch row, the coefficients of its terms containing one challenge bit and one word bit are independent of the local slot bits. They define a fixed linear map \(R\) on the upper word bits above \(A\). As \(w\) ranges over any desired set of work codes, let \(K\) be the span of differences of these upper word vectors at the sample. The words at the subsequent \(\ell\) letters have difference spans \(SK,\ldots,S^\ell K\), where \(S\) shifts one place toward smaller significance and drops the lowest bit. The padding condition implies \(R S^c K=0\) for every \(1\le c\le\ell\), by taking the joint difference in a challenge bit and two work codes. Pure clock terms or lower-degree slot corrections cancel from this test.

The variable positions of \(K\) lie in the lowest \(\ell\) of the compared upper word bits, because the high sentinel is fixed and the earlier low positions have already been divided away. If \(K\ne0\), take a vector with its most significant nonzero bit as high as possible. Its positive shifts form, by distinct pivots, a basis for every position strictly below that bit. Consequently \(R|_K\) has rank at most one. This argument also applies to a sparse or nonlinear subset of work codes. It explains why this fixed padding and quadratic comparison interface can feed one work direction, but cannot compare an arbitrary address. A different clock geometry, append rule or subsequent padding invariant could escape it.

Lean checks the normalized quotient arithmetic, the final delimiter and comparison positions, the unit-diagonal target test, and the annihilation step in the rank-one argument. The whole-chain order and dense execution schedule are established in text. The replay checks 2,269,184 raw transitions for order and evaluates the compact feedback, generalized delayed append, and complete target command blocks. [Lean](CubicFeedHistory.lean) · [Axiom audit](cubic-feed-history-audit.log) · [Replay](check-cubic-feed-history.py) · [Replay output](cubic-feed-history-replay.log)
