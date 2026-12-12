# Bounded-fibre block-triangular words admit fixed-level trajectory evaluation

The state chain is the full binary cube of \(s\) bits in numerical order. A binary-addressed interval of legal clock values supplies a word of nondecreasing letters. Each output coordinate has joint multilinear degree at most \(d\) over \(\mathbb F_2\) in the raw state and the clock. At each legal address, each fibre of the full letter has size at most \(K\).

A common partition into consecutive state blocks of at most \(k\) bits is given. At every block boundary, the output prefix up to that boundary reads only the input prefix of the same length. Within a block the rows can read its lower bits. Take \(d,K,k\ge1\) as fixed parameters.

**Theorem.** Exact suffix endpoints and the canonical suffix cut for a polynomial-time terminal predicate are computable in \(\mathsf{FP}^{\Sigma_E^{\mathsf P}}\), for a fixed \(E=E(d,K,k)\) independent of the state width, horizon and decoder description. This is uniform and permits exponential physical width. The case \(d=3,K=4,k=1\) allows arbitrary intermediate fibre sizes, including three-point fibres. The same case with a bounded number of arbitrary bottom rows is covered by putting those rows into one block. At polynomial physical width, the exact product rank uses the same oracle bound by evaluating all starting states.

In particular, a PSPACE-hard forced-label reduction into this class with fixed \(d,K,k\) would imply \(\mathsf{PSPACE}=\mathsf{PH}\). Nothing in the theorem bounds the rank loss of a product. For a safe word, a point is in the canonical cut exactly when its suffix avoids the forbidden terminal set. This choice is forward closed and contains every allowed start.

The decoder can be an explicit ANF or a polynomial-time decoder with a joint-degree promise. In the latter case evaluations at addresses and state inputs of combined Hamming weight at most \(d\), relative to a fixed prefix, recover the coefficients on a dyadic clock cube. Decompose the queried interval into aligned dyadic clock cubes, fix their high clock bits, and pass the exact state between cubes. The proof below is for one such cube.

## A potential bounds the mass of unequal splits

Let \(0=b_0<b_1<\cdots<b_h=s\) be the block boundaries. Fix a clock address for now. Each square prefix projection is well-defined and ordered. Each of its fibres has size at most \(K\), because its input prefixes each have \(2^{s-b_i}\) extensions, and all their images belong to one block of \(2^{s-b_i}\) possible terminal values.

Draw the raw state uniformly. At boundary \(b_i\) let \(c_i\) be the size of the fibre of its output prefix. Condition on any particular output prefix at boundary \(b_{i-1}\), with its raw fibre size \(c\). Put \(B=2^{b_i-b_{i-1}}\). Its \(Bc\) raw extensions are uniform and partition into \(B\) ordered child fibres with counts \(m_0,\ldots,m_{B-1}\), including zero counts. Accordingly

\[
\mathbb E[c_i\mid \text{parent output prefix}]-c
=\frac{\sum_j m_j^2}{Bc}-c
=\frac{\sum_j(m_j-c)^2}{Bc}.
\]

If some count differs from \(c\), at least two counts differ, so the numerator is at least two. Let \(I_i\) be the event that the parent encountered at step \(i\) has unequal child sizes. By telescoping the expectations, using \(c_0=1\), \(c_h\le K\), and \(B\le2^k\),

\[
\sum_i\Pr(I_i)\le C_0,\qquad C_0=(K-1)2^kK/2.
\]

The same bound holds when the clock is sampled uniformly from the cube as well. [Lean potential and gap](PrefixFibrePotential.lean)

## Balanced lookbacks force local copies

Choose a constant \(L>\lfloor\log_2K\rfloor\) so that a balanced subtree of at least \(L\) bits cannot have a non-dyadic fibre size. For \(d=3,K=4\) one can take \(L=4\). Here is an explicit choice for general fixed \(d,K\). For each \(c=2^a q\le K\) with \(q\ge3\) odd, let \(e\) be the multiplicative order of \(2\) modulo \(q\). Choose \(u\ge\max(2,d+1)\) with \(u\equiv1\pmod e\), and take \(L\ge a+u\) for all such \(c\).

To see why this choice works, consider a root output prefix of fibre size \(c\). Its raw prefixes are consecutive, starting at \(p\). If all intermediate splits in its subtree are balanced for \(w\) bits, then every descendant output prefix at the end has exactly \(c\) preimages. In raw prefix order, the normalized output on its \(c2^w\) raw prefixes is exactly

\[
x\longmapsto \left\lfloor\frac{x-p2^w}{c}\right\rfloor.
\]

For non-dyadic \(c=2^a q\) and \(w\ge a+u\), pin the first constituent raw prefix at the root and vary its suffix as \(x-p2^w=2^a v\), \(0\le v<2^u\). The last output bit is the parity of \(\lfloor v/q\rfloor\). Its period consists of \(q\) zeros and \(q\) ones. The congruence \(2^u\equiv 2+2q\pmod{4q}\) leaves an odd number of complete periods followed by two zeros, so the parity bit's truth table has odd weight. Its degree is \(u>d\), a contradiction. For \(d=3,K=4\) the only odd divisor at issue is three. [Lean audit for division by three](CubicFibreModes.lean)

For each bit row \(j\ge L\), take the lookback from the last boundary \(u_j\le j-L\) to the first boundary \(v_j\ge j\). Its length \(w_j=v_j-u_j\) is between \(L\) and \(W=L+2k\). Call this lookback good at a raw point if every split in the subtree of its root output prefix, through its end boundary, is balanced. This is a condition on the entire subtree of that prefix, including branches off the raw point's path.

On a good lookback \(c=2^\ell\le K\). The bit \(j\) in its normalized output is the bit at offset \(v_j-j\) in \(\lfloor(x-p2^{w_j})/2^\ell\rfloor\). The ancestor offset contributes a multiple of \(2^{w_j-\ell}\) after division. It leaves that bit unchanged since \(j-u_j\ge L>\ell\), regardless of the residue of \(p\) modulo \(2^\ell\). Thus row \(j\) copies raw bit \(x_{j-\ell}\). The entire raw subcube fixing only its input prefix through \(u_j\) has the same good root, so the formula holds there after toggling any of \(x_j,x_{j-1},\ldots,x_{j-\lfloor\log_2K\rfloor}\). Adjacent good rows have the same \(\ell\) at a shared raw point. Indeed \(u_j\) is nondecreasing and is a boundary in both the \(j-1\) and \(j\) lookbacks, since \(u_j\le j-L\le j-1\le v_{j-1}\). On the raw point's path the fibre size is constant throughout each balanced lookback. [Lean arithmetic for the offset](PrefixFibrePotential.lean)

If a lookback is bad at a fixed root fibre, choose an unequal split at some transition \(i\) below it. That split's parent has at least one raw prefix at boundary \(b_{i-1}\). Conditioned on the root output prefix, all \(c2^{b_{i-1}-u_j}\) such raw extensions are uniform. Thus the conditional probability of \(I_i\) is at least \(1/(K2^W)\), including when the witness lies on a rare branch. Sum over possible witness depths and average over roots and the clock. Since any given boundary can lie in the windows of at most \(2W+1\) bit rows,

\[
\sum_{j\ge L}\Pr(\text{bad lookback at }j)
\le C_1,\qquad C_1=K2^W(2W+1)C_0.
\]

## A fixed set of exceptional blocks

Let \(H=\lfloor\log_2K\rfloor\), and for \(j\ge L\) set \(A_{j,a}=\partial_{x_{j-a}}F_j\) for \(0\le a\le H\). For a row with a good lookback this vector is one-hot, selecting its copy source. Consecutive good rows have the same vector. Test the following polynomial identities over the full joint clock and raw-state cube:

\[
1+\sum_{a=0}^{H} A_{j,a}=0,\qquad
A_{j,a}A_{j,b}=0\quad(a<b),\qquad
F_j+\sum_{a=0}^{H}A_{j,a}x_{j-a}=0,
\qquad
A_{j,a}+A_{j-1,a}=0.
\]

The last identities are tested for \(j>L\). All have degree at most \(D=\max(d,2(d-1))\). Mark rows \(j<L\) and any row where one of its identities fails. A nonzero Boolean polynomial of degree at most \(D\) has support density at least \(2^{-D}\), by fixing the variables outside a maximal monomial. All the row-\(j\) tests vanish when \(j\) and its predecessor, if tested, both have good lookbacks. Consequently the number of marked rows is at most

\[
R=L-1+2^{D+1}C_1.
\]

This bound applies to the union over all legal times and all raw states on the clock cube, not just along one path. All the marks are found by deterministic polynomial-time coefficient tests. Widen each mark to its entire original block. At most \(R\) original blocks are then marked.

On a maximal run of unmarked blocks the one-hot vectors are identical across its rows, and all its rows copy with the same delay \(0\le a\le H\) at each raw point. Reserve the first block of each unmarked run as a control. Its first row's derivatives read only the prefix through the end of that control by block triangularity, so the shared copy choice for the rest of the run reads only already higher blocks. Those remaining rows form a single shift register. On a delay-\(a\) letter it shifts \(a\) positions to the right, drawing the incoming bits from the higher prefix. The shifts can also be zero. There are at most \(2R+1\) marked or reserved blocks, each of width at most \(k\), and at most \(R+1\) remaining shift bands.

The component tests also suffice on their own. For an ordered, block-triangular word, any fixed bound on the number of marked blocks produced by these identities gives the evaluation bound below, even if the size of individual fibres is unrestricted. With an explicit ANF, the marks and the block dependencies are polynomial-time tests. The fibre argument supplies one sufficient condition for a bounded number of marks.

## Endpoint evaluation and its oracle budget

Process these components from higher bits to lower bits. An exact higher-prefix trajectory query takes the supplied start at the clock cube's left endpoint and a binary time.

- For a shift band of length \(m\) the advance predicate reads the clock and the true higher prefix at the candidate time. If the prefix point evaluator uses \(\Sigma_e^{\mathsf P}\), deciding occurrence of an advance on a binary interval uses \(\Sigma_{e+1}^{\mathsf P}\) by guessing a time. Binary search recovers the last \(m\) advances, or all of them when fewer. With at least \(m\) advances the band has forgotten every previous bit. Replay the selected shifts with their known incoming bits, which take further higher-prefix point queries. With fewer advances replay from the supplied initial band.
- For a marked or reserved block, fixing the higher prefix at a supplied time gives an ordered map on at most \(2^k\) states. It is ordered because all higher outputs are the same across its local raw block, and block triangularity makes its output independent of lower blocks. A word on \(M\) ordered states with a \(\Sigma_e^{\mathsf P}\) local table evaluator takes at most \(M-1\) more oracle levels. To reduce the width, find the first nonidentity letter and encode its image by sorted ordinals, padding to size \(M-1\) with its greatest image. At a later nonidentity letter, locate its previous nonidentity letter and map the old image ordinal to the new one. Identity slots preserve the ordinal. These queries to locate nonidentity letters cost one additional existential oracle level. The normalized table is ordered, so repeat at width \(M-1\). Decode the final ordinal through the last nonidentity image. If there is no nonidentity letter, return the initial state.

Each step uses polynomially many calls to previously built evaluators and the number of components is constant, so the total remains polynomial at the stated oracle level. One valid bound is

\[
E=(2R+1)(2^k-1)+(R+1).
\]

An empty suffix returns its input. The proof is uniform in the start, queried stop and decoder description, with \(d,K,k\) fixed.

## Scope for transport

This proof allows nontriangular feedback inside each supplied block. For example, a local two-bit map \((a,b)\mapsto(a\land b,a\lor b)\) is ordered with fibres of size at most two and its first row reads the lower bit. Its interacting rows fit into a single block. A long transport with persistent next-bit lookahead can fall outside a bounded-block partition even at fibre bound two. For \(N=2^s\), the ordered map

\[
x\longmapsto
\begin{cases}
2x & x<N/4,\\
x+N/4 & N/4\le x<N/2,\\
3N/4+\lfloor(x-N/2)/2\rfloor & x\ge N/2
\end{cases}
\]

has fibres of size at most two. Its output rows have degree at most three, using the two high raw bits for branch masks and affine rows within each branch. On raw sector \(00\), each row \(2,\ldots,s-1\) copies the next raw bit, so none of those cuts is closed. This is a barrier to using fixed closed blocks, rather than a trajectory hardness result.

The known quartic transport already violates the full-fibre assumption on its saturated left-shift letters. In the entire upper half of the raw chain such a letter has one constant output, giving a fibre of size at least \(2^{s-1}\). Thus the theorem does not bound the complexity of that compiler. Its stronger local feedback is also outside the model once the left-shift stretch grows. [Quartic order audit](quartic-guarded-up.md)

Lean checks the finite potential identity, its normalized lower gap, and the off-alignment copy arithmetic. The window charge, degree diagnostics, and oracle argument are established above in text. [Axiom audit](prefix-fibre-potential-audit.log)
