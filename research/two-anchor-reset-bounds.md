## Degree bounds for two-anchor reset blocks

Consider a chain \(\{0,\ldots,N\}\) and independent flags \(b\in\{0,1\}^M\). At each fixed slot \(i\in\{1,\ldots,T\}\), a deterministic query tree of depth at most \(d\) selects the whole map \(f_i^b\). The tree may query any flag. Each map is nondecreasing with consecutive differences in \(\{0,1\}\). The word \(f_T^b\circ\cdots\circ f_1^b\) has rank at least \(N+1-H\) for every \(b\), and fixes two prescribed anchors \(L<U\). Write \(K=U-L\). This is a model of a shared clock with arbitrary revisits to witness flags. The horizon \(T\) is unrestricted, and the costs here measure reads per letter and rank defect.

Nonexpansiveness forces both anchor paths to retain separation \(K\) throughout the word. At prefix \(t\), their positions have the form \(L+s_t\) and \(U+s_t\), where \(s_0=s_T=0\). For a fixed input, the letter at slot \(i\) translates every point between the two pre-letter anchor positions by \(s_i-s_{i-1}\).

### Reference displacements

Every contiguous subword has rank at least \(N+1-H\), since composing maps cannot increase rank. The image of such a subword is an interval \([a,b]\) with \(b-a\ge N-H\), so \(a\le H\) and \(b\ge N-H\). Its displacement function is nonincreasing, and its endpoint displacements are \(a\) and \(b-N\). Consequently every subword moves any given point by at most \(H\) in absolute value. In particular \(\max_t s_t-\min_t s_t\le H\).

Assume \(N\ge2H\). For a fixed integer \(z\in[H,N-H]\), put \(c_i(z)=f_i^b(z)-z\) and \(S_z(t)=\sum_{i\le t}c_i(z)\). The sum over any contiguous subword lies in \([-H,H]\). To see this, run the subword from the full chain and let its image before a letter be \([a,b]\). It contains \(z\), so the nonincreasing displacement of that letter at \(z\) lies between its displacements at \(b\) and \(a\). Summing these bounds telescopes along both endpoint paths. Each \(c_i(z)\) has real multilinear degree at most \(d\), by expanding the leaves of its query tree. Lagrange interpolation on the \(2H+1\) allowed values gives degree at most \(2Hd\) for any Boolean predicate of a contiguous reference sum.

### Wide anchor gaps

If \(K\ge2H\), pick a fixed \(z\in[L+H,U-H]\). This lies in the reference interval \([H,N-H]\) and in both anchors' closed interval at every prefix on every input. Thus \(s_t=S_z(t)\), and each Boolean predicate of \(s_t\) has degree at most \(2Hd\).

If \(K\ge H\) and \(N\ge2H\), each Boolean predicate of \(s_t\) has degree at most \(4Hd\). For any input, the anchor intervals have a common point because the shift span is at most \(H\). Their intersection meets \([H,N-H]\): every lower endpoint is at most \(N-K\le N-H\) and every upper endpoint is at least \(K\ge H\). Therefore the public interval \(J=[L,U]\cap[H,N-H]\) contains some integer \(z\) with \(S_z(t)=s_t\) for all \(t\).

For any fixed \(z\in J\), the discrepancies \(c_i(z)-(s_i-s_{i-1})\) cannot have both signs on one input. A positive discrepancy requires \(z\) strictly below the anchor interval before the letter, and a negative one requires it strictly above. The shifts would then span more than \(K\). Their sum equals \(S_z(T)\) since the anchors reset. Thus every \(z\) with \(S_z(T)=0\) gives \(S_z(t)=s_t\) at all times.

The sequence \(S_z(T)\) is nonincreasing in \(z\). Since some term is zero, the first \(z\in J\) with \(S_z(T)\le0\) is a zero. Its selector is

\[
 A_z=\mathbf 1[S_z(T)\le0]-\mathbf 1[S_{z-1}(T)\le0],
\]

with the second indicator set to zero at the first candidate. For a Boolean predicate \(\phi\), the polynomial \(\sum_{z\in J} A_z\phi(S_z(t))\) represents \(\phi(s_t)\) with degree at most \(4Hd\). The number of candidate anchors affects the number of summands. It leaves the degree bound unchanged.

When \(H=1\), the bound \(2d\) holds for every anchor gap. If \(L=0\) and \(U=N\), the two tracks already span the entire chain and every letter is the identity. Otherwise choose an interior anchor \(z\in[1,N-1]\). Up through the first nonidentity letter, the displacement of the \(z\)-track at each step equals the letter's displacement at \(z\). From then on every prefix has rank exactly \(N\). Each subsequent letter translates the entire previous image, because it preserves its width. That image contains both fixed \(z\) and its moving track. Again \(s_t=S_z(t)\).

### Arbitrary gaps on a sufficiently wide chain

Suppose \(N\ge4H\). If some fixed threshold comparison of \(s_t\) at a fixed slot computes \(\operatorname{OR}_M(b)\), then \(M\le H(2H+3)d\). The proof uses only a certificate on the all-zero input.

Put \(a_i=L+s_i\). For a reference point \(z\) in the common image interval \([H,N-H]\), define \(\delta_i=f_i^b(a_{i-1})-a_{i-1}-c_i(z)\). Its absolute value is at most the variation of the letter's displacement on the previous full prefix image. The variation equals the width lost at that letter. Hence \(\sum_i |\delta_i|\le H\). If \(L\ge2H\), take \(z=H\) so \(a_{i-1}\ge z\) and all \(\delta_i\le0\). If \(L<2H\), take \(z=N-H\) so \(a_{i-1}\le L+H\le z\) and all \(\delta_i\ge0\).

The terminal reset gives an exact reverse trajectory. On the image of a letter define \(\eta_i(y)=\max\{x:f_i^b(x)=y\}\), and extend it outside the image with slope one. This is nondecreasing. Because the next point of the preserved interval satisfies \(f_i^b(a_{i-1}+1)=a_i+1\), one has \(\eta_i(a_i)=a_{i-1}\). The reverse step uses reference displacement \(-c_i(z)\) and discrepancy \(-\delta_i\). We can therefore choose the time direction that gives downward discrepancies to certify a low threshold, and the other direction for a high threshold.

For the low-threshold case, start in the chosen direction at anchor \(L\), write \(Q_j\) for the cumulative signed reference displacement through step \(j\), and \(g_j\) for the forward or reverse local map. Extend forward letters monotonically if needed for the certificate arithmetic. The actual state at \(j\) equals \(L+Q_j-e_j\), where the integral corrections \(e_j\) begin at zero, are nondecreasing, and are bounded by \(H\). They follow the monotone extensive update

\[
 u_j(e)=\min\big\{H,\max\{e,L+Q_j-g_j(L+Q_{j-1}-e)\}\big\}.
\]

A certificate through step \(k\) names at most \(H\) event addresses \(j_1<\dots<j_q\le k\) and correction amounts \(0=e'_0<e'_1<\dots<e'_q\le H\). Check \(u_{j_a}(e'_{a-1})\ge e'_a\) for every named event and the requested low threshold at \(L+Q_k-e'_q\). Monotonicity and extensiveness imply that the true correction at \(k\) is at least \(e'_q\) whenever all event tests hold. Taking the actual correction events certifies any true low threshold.

For fixed amounts \(e'<e''\), the event test is equivalent to

\[
 L+Q_{j-1}+c'_j-g_j(L+Q_{j-1}-e')\ge e'',
\]

where \(c'_j\) is the signed reference increment. After conditioning on \(Q_{j-1}=p\), this is a Boolean test of the current letter alone and has degree at most \(d\). The reverse map, when used, is determined by that same letter. Summing its products with the indicators \(\mathbf 1[Q_{j-1}=p]\) gives degree at most \((2H+1)d\) per event test. The final threshold contributes at most \(2Hd\). The high-threshold case uses upward corrections and the update with \(g_j(L+Q_{j-1}+e)-(L+Q_j)\) in the inner maximum. The certificate degree has the same bound.

Choose the certificate for the threshold outcome on \(b=0\). Its acceptance polynomial has degree at most \(H(2H+1)d+2Hd\), is one at \(b=0\), and is zero at every other input by soundness. It is therefore the multilinear polynomial \(\prod_{v=1}^M(1-b_v)\), whose degree is \(M\).

### Sharpness for wide gaps

Let \(H,d\ge1\), and divide \(2Hd\) flags into \(2H\) groups of size \(d\). Use saturated unit up and down shifts \(U_1,D_1\) and identity. The first \(H\) slots apply \(D_1\) for an empty group. The next \(H\) apply \(U_1\) for a nonempty group. Then read the same groups in reverse order and use the opposite unit action, again using identity on inactive slots.

If the numbers of active down and up slots in the first two portions are \(a,b\le H\), then the signed shift runs from \(0\) to \(-a\) to \(-a+b\), and retraces that path to zero. Its range has width \(\max(a,b)\le H\). All initial states \(x\) for which \(x+\text{shift}\) always lies in \([0,N]\) follow this signed trajectory with no clipping and return to \(x\). They form an interval of width at least \(N-H\), so the full defect is at most \(H\). In particular every anchor in \([H,N-H]\) resets. At the midpoint, \(s_{2H}=-a+b>-H\) holds exactly when at least one flag is set. With \(K\ge2H\) and room for both anchors in the protected interval, this attains the degree upper bound \(M\le2Hd\).

The same word forces a probe label. Choose \(L\ge3H\), \(U\ge L+1\), and \(U\le N-H\). Use the start interval \([L-2H,L]\), forbid \([L+1,N]\) at the end, and probe \(L-H+1\) at the midpoint. The actual start interval fully resets and is safe. With a hit, its midpoint image contains the probe since its top is \(L+s_{2H}\ge L-H+1\) and its bottom is at most \(L-H\). On the all-zero input, the probe is the midpoint image of protected state \(L+1\) and its suffix returns it to the forbidden interval. These are the reachability conditions that force the label in every cut.

### A finite narrow-chain example

On the four states \(0,1,2,3\), eight one-read slots reset anchors \(0,1\), have rank at least two, and give a threshold on the fourth layer's lower-anchor position equal to \(\operatorname{OR}_3\). The first two slots raise that anchor to 2 if the first flag is set, otherwise raise it to 1 if the second is set. The third compresses the first-flag case to position 1. The fourth increases the position by one if the third flag is set. The remaining slots reset the pair. The midpoint position is the sum of the third flag and the OR of the first two flags. Thus even defect two can distinguish three independent flags with one read per letter and reset. This example gives a trajectory comparison. The forced-label claim above uses a start interval and separate reachability witnesses. [Finite Lean checks](AmbiguousResetThree.lean) · [Axiom audit](ambiguous-reset-three-audit.log)

### A single-scan obstruction for drop extraction under a nonempty promise

An alternative to a forced OR label is to ask every cut for some index at which its probe labels drop from one to zero. Let a scan of \(M\) slots test each candidate once in public order. At slot \(i\) the map is \(f_i\) on a hit and \(g_i\) on a miss. Suppose a public sequence of states \(p_0,\ldots,p_M\), with \(p_0=L\), satisfies \(g_i(p_{i-1})=p_i\). This guarantees that the label cannot drop across an invalid candidate, even when individual cuts have other drops and rises. To apply bisection, the first probe must have label one and the last probe label zero. Assume that on every nonempty flag vector the first probe is a start, the last probe reaches a forbidden interval \([F,N]\), the final rank defect is at most \(H\), and the two anchors \(L<U\) reset. Require \(F>L\) and let \(\kappa=\min(U-L,F-L)\).

Then

\[
 (M-1)\kappa\le 2H.
\]

At every prefix with a nonempty completion, the live anchors retain separation \(U-L\). For the singleton input with only slot \(i\) set, the actual and nominal probes have states \(f_i(p_{i-1})\) and \(p_i\) immediately after slot \(i\). They see the same remaining miss letters and the same post-scan word. The nominal probe ends at or above \(F\), and the actual one returns to \(L\), so monotonicity and nonexpansiveness give \(f_i(p_{i-1})\le p_i-\kappa\).

At layer \(j\), compare the \(j+1\) histories consisting of zeros followed by \(k\) hits, for \(0\le k\le j\). Their lower-anchor positions form a decreasing sequence with gaps at least \(\kappa\), starting at the nominal value \(p_j\). This holds inductively. The first hit at slot \(j\) produces a position at most \(p_j-\kappa\). For all other comparisons apply \(f_j\) to the previous two positions \(x>y\) separated by at least \(\kappa\). Their histories with the new hit are both legal. The lower anchor at \(y\) keeps width \(U-L\), so \(f_j(x)\ge f_j(y+\kappa)=f_j(y)+\kappa\).

At layer \(M-1\), both the all-zero history and the all-one history have a nonempty completion, so both prefix displacements from \(L\) lie in \([-H,H]\). The number of gaps gives the claimed bound. If the rank bound also holds on the all-zero input then the same argument at layer \(M\) gives \(M\kappa\le2H\). The proof permits arbitrary maps on misses and arbitrary rescans after the endpoint probes. The promised totality of the verifier alone therefore cannot implement this layout with \(M=2^q\) candidates at constant defect. The independent-flag premise would require legal realizations of the stated singleton and trailing-run histories for an application to a particular restricted verifier family. Lean checks the right-neighbor spacing induction, telescoping, and end-displacement bound. [Lean core](SharedDropScanBound.lean) · [Axiom audit](shared-drop-scan-bound-audit.log)

### A serial rank-loss obstruction without reset anchors

Consider a single shared word with \(B\) disjoint scans in fixed order. Each scan \(b\) corresponds to one row of \(M\) candidate flags. Every row must be nonempty. The fixed slots of a scan read its candidates in order and use nonexpansive maps \(f_i\) on a hit and \(g_i\) on a miss. For each scan the prefix before it depends only on earlier rows. This includes every earlier inter-scan computation. The maps \(f_i,g_i\) may depend on the earlier rows and on the slot. Once earlier rows are fixed, the map at scan slot \(i\) depends on the current row only through its \(i\)-th flag. After the scan arbitrary further computation on the current row is allowed, subject to the prefix restriction for subsequent scans.

For every legal table, suppose the word is safe from its public starts to the public forbidden terminal interval \([F,N]\), with rank at least \(N+1-H\ge2\). Each scan has public probes \(p_0,\ldots,p_M\) satisfying \(g_i(p_{i-1})=p_i\). Its first probe is reached from a start, and its last probe reaches a forbidden terminal state. These endpoint conditions suffice for finding a hit by bisection on the labels of any coherent cut.

If \(M-1>2H\), then \(B\le H\). To prove this, fix the earlier rows at one scan. Suppose that no row with hits in a single nonempty contiguous interval incurs a rank loss during the scan relative to the global image at the scan entrance. That entrance image has width at least one and contains \(p_0\). Choose a neighboring state in the image, on whichever side of \(p_0\) has one. On every interval row, the full current image retains its width through the scan. Each map therefore translates that image, so the neighbor stays at distance one on the same side of the trajectory from \(p_0\).

For every singleton hit at \(i\), the first- and last-probe conditions imply \(f_i(p_{i-1})\le p_i-1\). Indeed, after this step the actual path from the entrance probe is safe, and the nominal path from \(p_i\) follows the remaining misses to the exit probe and then reaches the forbidden interval. Apply the trailing-hit induction to this scan. Consecutive candidate positions \(x>y\) from the previous layer remain separated after the same hit letter. For a right neighbor use \(f_i(x)\ge f_i(y+1)=f_i(y)+1\). For a left neighbor use \(f_i(x)=f_i(x-1)+1\ge f_i(y)+1\). Every compared trailing-hit history extended by zeros has one nonempty interval of hits, so the neighbor is preserved on each needed step. The unhit history through layer \(M-1\) has the legal completion with a singleton final hit. Both the all-zero and all-one histories at layer \(M-1\) therefore displace \(p_0\) by at most \(H\), while the induction separates them by at least \(M-1\). This contradicts \(M-1>2H\).

Consequently at each scan, for any fixed earlier rows, some interval row consumes a unit of rank. Future rows cannot change that loss, by the prefix restriction and monotonicity of rank. Choose such a row successively until the gain in defect would exceed \(H\). This only uses the first \(H+1\) rows if there are that many. In a fixed black-box wrapper over \(n\)-bit row addresses and \(q\)-bit candidates, all remaining rows can accept only candidate zero. The resulting contradictory input is a total relation with a verifier of size \(O((H+1)(n+q))\), obtained by hardwiring the exceptional addresses and testing membership in their binary intervals. This statement concerns a wrapper whose schedule and map choices obey the stated dependencies across that family. It allows neither preprocessing on a future row nor arbitrary changes of the wrapper based on the syntax of the verifier. The serial loss argument uses the spacing core linked above, with the left-neighbor case and the recursive choice of rows proved here.

### Relation to shared witness cuts

In a reset-based proposal, each independent flag indicates whether one witness slot is valid. A threshold of the anchor displacement that detects some valid witness must represent OR of these flags if the block is required to work for every flag pattern. The bounds exclude such a detector for too many candidates at small \(H,d\), even if letters can revisit the flags and the horizon has no size limit. A promised verifier family need not realize the full Boolean cube, and a shared construction may also avoid the two-reset-anchor design. The results in [Local transition cost for shared witness cuts](shared-witness-cut-cost.md) and [Read horizon under nonexpansive rank promises](nonexpansive-read-horizon.md) track other hypotheses under which related restrictions follow.
