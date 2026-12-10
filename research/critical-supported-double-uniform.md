# Uniform polynomial trajectories at the critical doubled scale

Consider a canonical independently overwritten raw queue of length \(w\) with a control bit. Its activity sign is affine in the binary clock. Suppose the least supported sign weight is \(M=w-1\), and the sign also supports weight \(2M\). The clock's feedback is jointly quadratic in the canonical form. Then exact trajectories on binary intervals are computable in deterministic polynomial time uniformly in \(w\), in the explicit decoder, and in binary address length. There is no bound on the clock's polar rank or high-to-low mixed rank. The case \(M<4\) follows from the fixed-width theorem; assume \(M\ge4\) below.

## A rank-three packet and a new necessary test

Use complete aligned \(4M\)-letter packets. Their sign pattern is \(e^M f^{2M} e^M\) with \(f=1-e\). After the first \(M\) letters the shortened queue is valid and has length \(n=M\). Its active append at slot \(t\) is the preceding raw decoration
\[
J(t-1)+C c+\lambda\cdot y,
\]
for fixed feedback taps \((C,\lambda)\) and current control/queue \((c,y)\). This is the [canonical shortening identity](high-rank-feedback-fibres.md).

In the central \(f\)-run of length \(2M\), a failure of old control \(e\) locks in \((e,e^M)\). A nonuniform input of control \(f\) fails among its first \(M\) heads, changes control, and retries from \((e,f^M)\) at a layer no later than the central midpoint. An old-control-\(e\) input active from the central start is the same trial with starting layer zero. Every emitted bit before that midpoint is tested by the end of the central run, since the shortened lag is \(M\). Thus all trials that avoid locking through the entire central run reach the midpoint in the same state \((e,f^M)\). A retry that starts exactly at the midpoint has that state as well. These retries contribute at most one early survivor \(E\). The initial uniform \((f,f^M)\) contributes at most one extra trajectory \(D\). If it fails, it can only fail late, and its retry has fewer than \(M\) steps left and therefore enters the final \(e\)-run with control \(e\) and head \(f\). Thus each packet has rank at most three, counting the locked output, \(E\), and \(D\).

If \(D\) fails in the central run and the packet still has rank three, \(E\) must enter the final run with head \(e\). Otherwise the first letter of the final run gives both \(D\) and \(E\) the same control-changing reset. The head for \(E\) is the append from \((e,f^M)\) at the central midpoint, where exactly \(M\) shifts remain. At fixed low address this append is the high quadratic scalar plus an affine function of the packet index. Write its necessary value as \(q(H)=A(H)\).

Write \(k=\log_2 M\), write the packet index as \(H\), and express the scalar clock as
\[
J(4MH+u)=q(H)+J_0(u)+\sum_{i=0}^{k+1}\ell_i(H)u_i.
\]
For \(D\) to survive, all its first \(M\) central appends must equal \(f\), since they are all tested by the end of that run. Its state then stays uniform \((f,f^M)\) throughout those appends. Consequently \(J(4MH+u)\) is constant on \(M-1\le u\le2M-2\). The addresses \(u=M\) and \(u=M+2^i\), for every \(i<k\), lie in this interval when \(M\ge4\). Subtracting these values forces \(\ell_i(H)=J_0(M)+J_0(M+2^i)\). Let \(S\) be the one affine subspace given by these \(k\) equalities. We have proved the necessary implication
\[
\operatorname{rank}(F_H)=3\quad\Longrightarrow\quad H\in S\ \text{or}\ q(H)=A(H).
\tag{1}
\]
This implication uses the actual packet and applies for all tap masks and every choice of higher sign bits. No converse is needed.

## Event search on three ordinal states

For each packet \(F_H\), list its raw image \(C_H\). A physical packet takes \(O(w)\) explicit steps and has at most three images. Monotonicity lists these images by binary search on raw inputs of length \(w+1\), using only polynomially many packet evaluations. For size three use its ordinal coordinates. For size two encode the smaller/larger point by 0 and 2, and decode the three ordinals via \((x_0,x_0,x_1)\). For size one encode by 0 and decode constantly. Write the resulting monotone maps as \(s_H,p_H\), with \(p_Hs_H\) the identity on \(C_H\). Each adjacent bridge is the monotone three-state map
\[
g_H=s_{H+1}F_{H+1}p_H.
\]
It transports valid encoded addresses exactly. It is nonidentity when either of its endpoint raw images has size less than three. Otherwise its only full-rank possibility is identity. Thus a gap between consecutive nonidentity bridges consists entirely of rank-three packets at all interior letter indices.

For any fixed numerical bounds, a single bridge occurrence is searchable by partitioning the increment \(H\to H+1\) by its carry, enumerating the two packet labels, and applying affine elimination and quadratic feasibility. There are at most \(2^{k+3}\) affine profiles and two scalar values per packet. The two scalar equations in the common free coordinates have the same pure quadratic part after a carry, and hence suffice. For a consecutive pair of bridges at bounded distance, enumerate the distance, split the carries of each bounded shift, and enumerate the finitely many intervening labels and identity tests. The number of choices is polynomial in \(w\) and address length, with all chosen distances bounded by an absolute constant.

For a widely separated consecutive pair with source indices \(s<t\), choose a dyadic scale \(D\) comparable to \(t-s\), with a full aligned \(D\)-bin of packet indices strictly inside the identity gap. For example, when \(t-s>64\), use \(8D\le t-s<16D\). The range including both endpoint bridges and their receiver indices meets only constantly many aligned bins. Enumerate their relative offsets and a full interior reference bin. Split the bounded high-bin shifts by their carries, so every bin uses the same free high variables \(G\) and the same ordered low address coordinates \(v\). Differences of affine offsets and differences of the quadratic lower slope between these bins are then fixed. Every packet has rank three in the reference bin, so (1) holds throughout it.

## The two reconstruction branches

**Fine coefficients fixed.** If the full reference bin is contained in \(S\), impose the corresponding affine equations. The fine coefficients \(\ell_i\), \(i<k\), have zero slopes in \(v\) and known offsets there. In every touched bin their offsets change by fixed carry-dependent constants and their low slopes are identical. Thus a touched bin's packet table has at most three remaining affine profile bits: the initial phase and the two higher low-slot coefficients. It still uses one scalar quadratic bit. Search adjacent nonidentity bridge types on this bounded-profile alphabet. The extremal left and right events are the last and first in their respective bins. The [sparse endpoint lemma](constant-profile-quadratic-bridges.md#sparse-extremal-addresses) gives literal polynomial lists for their low endpoints (a seam endpoint is explicit). Their concrete open gap is then handled by the [fixed-profile clipped motif lemma](fixed-profile-arbitrary-clipped-motifs.md) on the constantly many pieces with distinct bin data, checking their seams directly. The chosen sparse endpoints alternatively give a constant number of dyadic pieces per edge. The pure high terms of each within-bin test share the same quadratic part on \(G\); only constantly many such branches and direct seam equations are combined.

**Some fine coefficient violated.** Otherwise select one equation for \(S\) that can fail in the reference bin. Guess the high offsets of the ordinary affine profiles of the touched bins. There are polynomially many combined choices, since each profile has \(k+3\) bits and the number of bins is constant. The selected violating fibre in \(v\) is nonempty and has codimension at most one. On this whole fibre (1) forces \(q=A\). Write the within-bin quadratic as
\[
Q_0(v)+U(G)\cdot v+c(G).
\]
Eliminating the fibre's affine equations and comparing coefficients tests the needed equality. Its fixed pure quadratic vanishes on the fibre direction; this bounds its polar rank in the whole cube by two. The equality determines the mixed slope \(U(G)\) on that direction, so enumerate at most two extensions and impose their affine coefficient equations. This determines the mixed slopes in all touched bins by the fixed carry-induced differences. Guess one scalar offset at each origin and impose the corresponding quadratic equation. Each touched bin now has a literally fixed local clock, expressible by \(O(\log w)\) affine forms and a rank-at-most-two quadratic represented by two more affine forms.

For each fixed local clock, a dyadic straight-line program evaluates an arbitrary clipped portion of its bridge word without expanding it. To see this directly, for an aligned subcube cache together its packet endpoint labels and bridge product. A block of a given dyadic level and affine offset has the same label word as any other such block. When adjoining the two halves, insert the one bridge from the left final label to the right first label and compose. There are polynomially many levels and offsets, since the number of affine readouts is \(O(\log w)\). The same recursion can store a Boolean indicating existence of a nonidentity bridge, with its first and last positions by addition of the right-child size when appropriate. A clipped interval is a polynomial union of aligned subcubes and their crossing bridges. Hence compute the last indexed event in the left bin and the first in the right, test absence of events in intervening clipped pieces and seams, and read the exact endpoint maps. None of this introduces a new symbolic branch per dyadic piece.

Every far consecutive pair appears in one of the two reconstruction branches, because its reference bin has rank three throughout. Conversely, any reported pair is explicitly checked for exact types, legal bounds, and absence in the entire gap, independently of the use of (1) for completeness. The branch lists are polynomial and impose affine equations and a constant number of quadratic equations. Joint feasibility is polynomial by affine elimination and expansion into a constant number of quadratic character sums.

## Exact trajectory

Among the ordinal bridges find the latest rank-one bridge or latest second member of a consecutive rank-two pair with constant composite. Each such event gives its actual constant output. If none occurs, retain the initial ordinal, and apply the first later nonidentity bridge if any. After the last constant reset, or from that first rank-two image, every subsequent rank-two bridge transports the two points bijectively in order. The relative ordinal is therefore unchanged, and the ordinal in the last rank-two image stays unchanged through the remaining identity bridges. The required existential searches were established above, and binary comparisons locate the extremal addresses. Process the first and last clipped physical packets in \(O(w)\) steps and decode the final raw state from its packet image.

This proves the uniform algorithm when the sign supports weight \(2M\). The arguments are textual. The direct strictly alternating critical algorithm covers a single region without any real doubled boundary. The case of unsupported weight \(2M\) with many higher-scale phase boundaries is a different symbolic problem and is not used here.


## Exact examples separating the two routes

Take \(M=4\) and sign \(t_2+t_3\) in an aligned 16-letter packet. With the single tap at bit two of the upper output and constant clocks zero and one, the images are \(\{0,32,63\}\) and \(\{28,33,46\}\). Thus the stronger forced-rank-two premise fails even here. With zero taps and constant clock one, the initial states \(0,1,48\) reach \(31,47,63\). The early survivor has head \(f=1\) at the final sign change, and the separate uniform route survives the central run. Thus requiring the \(E\)-head test on every rank-three packet would also be false. [Lean examples](CriticalDoubleColourExamples.lean) · [Axiom audit](critical-double-colour-examples-audit.log)

## A persistent sharp pair at every critical width

Take \(B=t_k+t_{k+1}\), so each aligned packet has signs \(0^M1^{2M}0^M\). Set the control tap to zero and tap only the second-most-significant shortened queue bit. Use the two complementary constant scalars \(J=0\) and \(J=1\). For either scalar, the raw low bit on a valid shortened state is determined by this one tap and the scalar, so checking a fixed shortened state at the packet boundary also fixes its raw decoration. For every power-of-two \(M\ge2\), the two packets each fix three distinct states. Together with the rank-three bound, these are their exact fixed images.

For \(J=0\), use \((0,0^M),(1,0^M),(1,1^M)\), where the first coordinate is control. The first zero run preserves all three. In the one run the middle state immediately resets to \((0,1^M)\) and stays there, while the other states keep their old values. The last zero run returns the middle trajectory to \((1,0^M)\) and leaves the other two fixed.

For \(J=1\), use \((0,1^{M-1}0),(1,0^M),(1,0\,1^{M-1})\). A uniform shortened queue of the current sign, under this scalar and one tap, emits the opposite sign \(M-1\) times and the original sign once during a full \(M\)-step active run. The first new bit reaches the second head exactly at the last append. Directly tracking the three runs gives

| Initial | After \(0^M\) | After \(1^{2M}\) | After final \(0^M\) |
| --- | --- | --- | --- |
| \((0,1^{M-1}0)\) | \((1,0\,1^{M-1})\) | \((0,0^M)\) | \((0,1^{M-1}0)\) |
| \((1,0^M)\) | \((1,1^{M-1}0)\) | \((0,0^{M-1}1)\) | \((1,0^M)\) |
| \((1,0\,1^{M-1})\) | \((1,1^M)\) | \((0,1\,0^{M-1})\) | \((1,0\,1^{M-1})\) |

In the middle run the three respective first failures are at slots \(0,M-1,M\). Thus the first switches early and subsequently locks, the second starts an active retry at the midpoint, and the third starts one a slot later. In the final zero run the latter two fail at its last and first slots, respectively. This accounts for their different terminal queues. Both packet maps are idempotent on their exact images, so repeating the packets preserves both complementary ranks three for arbitrarily long horizons. Consequently a forced-rank-two argument obtained solely by grouping more complete packets cannot solve this case.
