# Raw read bounds for high-rank nonexpansive maps

Let \(m,B\ge1\) and let \(U(X)\) mean that every row of a raw \(m\times B\) Boolean table is nonempty. A word of length \(T\) uses nondecreasing \(1\)-Lipschitz maps on \(\{0,\ldots,N\}\), with arbitrary interior flat steps. Each letter is chosen for the whole chain by at most \(d\) adaptive raw reads. The start set is public and nonempty, the forbidden terminal states are a public upper interval \([F,N]\), and the probe \((t,a)\) is public. The word is safe on every table, the probe has the same label across all coherent cuts on each table, and the forced label specifies \(U\) in either polarity. Suppose the product always has rank at least two and defect at most \(H\), where the defect is \(N+1\) minus rank. Assume \(N\ge5H\).

For \(2\le k\le B\), set \(w_k=\lfloor m/[16(2^{k-1}-1)^2]\rfloor\) and \(h_W=\sum_{j=1}^W1/j\). At least one of the following inequalities holds.
\[
\begin{split}
 T2^{k-1}\binom dk(k/B)^k &\ge1,\\
 \binom{T+H}{H}\,4^k(1+h_{4H+1})^{H+1}&\ge2^{w_k}.
\end{split}
\tag{1}
\]
Use the convention \(\binom dk=0\) when \(k>d\). Set \(D=(4H+1)(H+1)d\). There is also a bound
\[
 D\ge\max(m,B),\qquad
 B^m\le \binom{T+H}{H}\left(\frac{\mathrm eD}{m}\right)^{2m}.
\tag{2}
\]
The proofs give \(\binom{L+H}{H}\) in place of \(\binom{T+H}{H}\), where \(L\) is the prefix or suffix length used to give the sound cover.

For fixed \(\alpha>0,\ \gamma<1\), if \(B=m^\alpha\), \(H\le m^\gamma\), and \(T\) is polynomial, then \(d=\Omega(B)\). In fact if \(B=m\) and \(H\le m^\gamma\), then for \(1\le d\le B\),
\[
 \log(T+1)=\Omega_\gamma\bigl(\log m\,(1+\log(m/d))\bigr).
\]
These conclusions permit a different nonexpansive map at every fixed address.

## One-sided corrections

Each nondecreasing \(1\)-Lipschitz integer map has an interval as its image. If its defect is at most \(H\), then its displacement lies in \([-H,H]\) everywhere. Indeed, the displacement is nonincreasing, its maximum is the bottom endpoint of the image, and its minimum is the top endpoint minus \(N\). Both endpoint deficits are bounded by the defect. Each contiguous subword has rank at least that of the full product because the rank of a composite is at most that of any factor. Therefore each subword image contains \([H,N-H]\), and each subword displacement is bounded by \(H\).

Consider any fixed contiguous subword of length \(L\). Write \(g_i\) for its letters, \(I_i\) for the image interval of its first \(i\) letters, and \(r_i=|I_{i-1}|-|I_i|\) for the rank loss at letter \(i\). For \(I_{i-1}=[u,v]\), one has
\[
 r_i=(v-u)-(g_i(v)-g_i(u)).
\]
This is exactly the variation of the nonincreasing displacement \(g_i(y)-y\) on that interval. In particular, \(\sum_i r_i\le H\). Choose an anchor \(z\in[H,N-H]\) and set \(b_i=g_i(z)-z\), \(P_0=0\), \(P_j=\sum_{i\le j} b_i\). Each \(b_i\) is a fixed function of the \(i\)-th letter and hence obtainable by its query tree. Every trajectory \(x_j=g_j(x_{j-1})\) from \(x_0\in[0,N]\) satisfies
\[
 \big|(x_j-x_0)-P_j\big|
 \le \sum_{i\le j}r_i\le H
\]
by telescoping the deviations \(g_i(x_{i-1})-x_{i-1}-b_i\). Following the trajectory from \(z\), whose displacement has magnitude at most \(H\), gives \(|P_j|\le2H\) on every raw table.

If \(x_0\ge 2H\), take \(z=H\). The trajectory always lies above or at \(z\) by the subword displacement bound. Its correction \(e_i=x_0+P_i-x_i\) is therefore nondecreasing, lies in \([0,H]\), and starts at zero. Extend each \(g_i\) to the integers by staying constant beyond each end of the chain. For all candidate integers \(e\in[0,H]\), define
\[
 u_i(e)=\min\{H,\max\{e,\ x_0+P_i-g_i(x_0+P_{i-1}-e)\}\}.
\]
This update is nondecreasing in \(e\) and satisfies \(u_i(e)\ge e\). It agrees with the true correction update along the trajectory. If \(x_0\le N-2H\), take \(z=N-H\) and instead use \(e_i=x_i-(x_0+P_i)\). The analogous update has the same properties, with the expression inside the maximum replaced by \(g_i(x_0+P_{i-1}+e)-(x_0+P_i)\).

## A cover by short subsequences

For any sequence of the extensive monotone updates above, a lower bound on the terminal correction is witnessed by an increasing subsequence of indices and attained levels. A candidate specifies \(i_1<\cdots<i_\ell\) and \(0=e_0<e_1<\cdots<e_\ell\le H\). Each event tests \(u_{i_j}(e_{j-1})\ge e_j\). The omitted letters cannot decrease the true correction, and monotonicity makes each tested jump a valid lower bound on the actual value at that index. Conversely take precisely the strict increases of the actual correction to get an accepting candidate whenever its terminal value meets the given lower bound. The empty subsequence certifies zero. The number of candidates is \(\sum_j\binom Lj\binom Hj=\binom{L+H}H\).

In the downward case an event with proposed levels \(e<e'\) is exactly
\[
 b_i-\big(g_i(y)-y\big)\ge e'-e,\qquad y=x_0+P_{i-1}-e.
\]
The displacement of the extended map is nonincreasing, so this is a nondecreasing predicate of \(P_{i-1}\) for each fixed letter. In the upward case the event is \(g_i(y)-y-b_i\ge e'-e\) for \(y=x_0+P_{i-1}+e\), and it is nonincreasing in \(P_{i-1}\). Thus an event is one integer threshold of \(P_{i-1}\) against a cutoff computed from the \(i\)-th letter. Cutoffs can be capped to \([-2H-1,2H+1]\), including the constant cases. The terminal test is one comparison of \(x_0+P_L\pm e_\ell\) to the public target, using the sign of the correction. This represents either a test that the final trajectory state is strictly below its target in the downward case, or that it is at least its target in the upward case. Offsets in the terminal test can be capped the same way.

## Using the forced label

Let \(s\) be the largest start. Reachability gives a coherent cut, as does the complement of the states that reach the forbidden terminal interval. Thus a label of one forced by every cut implies that the probe is reached and its suffix trajectory is safe. A forced zero implies the opposite. In fact a forced one is also equivalent to the prefix trajectory from \(s\) ending at or above \(a\). When this trajectory ends below \(a\), the probe is unreachable. When it ends at or above \(a\), monotonicity and safety make the probe suffix-safe, so total forcing gives label one. As both labels occur, the subword displacement bound applied to this prefix trajectory yields \(|a-s|\le H\).

If both \(a,s\ge2H\), use downward corrections. To cover the inputs with forced one use the suffix trajectory from \(a\) with target \(F\). To cover the inputs with forced zero use the prefix trajectory from \(s\) with target \(a\). Otherwise \(\min(a,s)<2H\) and \(\max(a,s)<3H\le N-2H\), so use upward corrections. Then the prefix trajectory with target \(a\) covers the forced ones and the suffix trajectory with target \(F\) covers the forced zeros. In each case pick the designated polarity that equals \(U\).

The resulting cover consists of sound conjunctions of at most \(H+1\) comparisons. Each score is an affine combination of local outputs from the same bank of \(T\) independent reader trees, has integer values, and has absolute value at most \(4H+1\). A single raw mask simultaneously prunes all leaf functions of one reader tree, including the cutoffs for all possible candidate events. Applying the [exact pruning and bounded-score discrepancy bound](rowwise-mask-capacity.md#a-threshold-gate-consequence-without-clock-geometry) to the original \(T\) tree structures proves (1).

For (2), a local reader output has degree at most \(d\) on the raw Boolean cube. The indicator of any event comparison can be written as a sum over the \(4H+1\) possible values \(p\) of \(P_{i-1}\). Each summand multiplies the degree-at-most-\(4Hd\) indicator of \(P_{i-1}=p\), obtained by interpolation, by the degree-at-most-\(d\) local event indicator when the score is \(p\). The terminal comparison has degree at most \(4Hd\). Each certificate therefore has degree at most \(D\). Apply the [singleton-table counting argument](rank-defect-horizon.md#accepted-singleton-tables-and-real-degree) to the sound cover of \(U\). The opposite label has the same degree bound. Fix all rows but one nonempty. A certificate for the complementary label must accept the all-zero remaining row and reject every nonzero row, so its degree on the restriction is \(B\).

For the asymptotic consequences take \(k=\lfloor(1-\gamma)\log_2m/4\rfloor\). When \(\log(T+1)=O(\log^2m)\), the logarithm of the expression in the second alternative of (1) is \(O(m^\gamma\log^2m)\), while \(w_k=\Omega(m^{(1+\gamma)/2})\). The first alternative must hold. Use \(\binom dk\le(\mathrm e d/k)^k\) to get \(\log(T+1)\ge k\log(B/(2\mathrm e d))\). For the baseline bound, evaluating all letters and then the forced label computes \(U\) in at most \(Td\) queries, while the adversary that answers one only at the last newly queried cell of each row gives decision-tree complexity \(mB\). Hence \(Td\ge mB\). These two lower bounds give the stated order for square tables. Above the quasipolynomial range that order already follows from \(d\ge1\). For polynomial \(T\) the same first alternative gives \(d=\Omega(B)\).

## The one-read defect at polynomial horizon

More generally, if \(T\le m^C\) and \(d/B\le m^{-\epsilon}\) for fixed \(C,\epsilon>0\), take a fixed \(k\ge2\) with \(k\epsilon>C\), assuming \(B\ge k\). The first alternative in (1) fails for large \(m\), so \(H=\Omega_{C,\epsilon}(m/\log m)\). For \(d=1,\ B=m\), one can sharpen this to \(H=\Omega_C(m\log\log m/\log m)\).

In fact for one raw read each score in a certificate is an integer affine function of the raw bits. Its range on the full Boolean cube has length at most \(2(4H+1)\), which bounds the sum of the absolute values of the integer linear coefficients. Each comparison therefore depends on at most \(2(4H+1)\) cells, and a certificate on at most \(2(4H+1)(H+1)\). If the certificate accepts a singleton-row table, every row's marked cell must be among the cells on which the certificate depends. Otherwise that row could be erased without changing any of the tests. The arithmetic-geometric mean inequality now gives
\[
 B^m \ \le\ \binom{T+H}{H}
    \left(\frac{2(4H+1)(H+1)}{m}\right)^m .
\]
For \(B=m\) and \(H\le m\), taking logarithms gives \(2m\log(m/H)\le O_C(H\log m+m)\). For \(H\) at most a sufficiently small multiple of \(m\log\log m/\log m\), its left side is at least \(m\log\log m\), a contradiction. This strengthens the one-read lower bound at arbitrary probe locations in the stated wide-chain regime. The [linear-horizon upper bound](nonexpansive-empty-row-clock.md) reaches \(H=O(m)\).

Lean checks soundness of proposed lower correction traces and bounds the number of strict updates by their total increment. The clipping, cover, and discrepancy transfers are given in the text. [Lean](SparseCorrectionCover.lean) · [Axiom audit](sparse-correction-cover-audit.log)

## Exact degree for interior starts

If either the largest start \(s\) or the probe state \(a\) is in \([4H,N-4H]\), then
\[
 mB\le \bigl(H(4H+1)+4H\bigr)d .
\]
Use the prefix from \(s\) or suffix from \(a\), respectively. For its start \(x\), put the signed correction at layer \(i\) in coordinates \(e=x_i-x-P_i\), with \(P_i\) from a public core anchor. Every true \(e\) is in \([-H,H]\). Every candidate state \(x+P_i+e\) is in the common core \([H,N-H]\) because \(|P_i|\le2H\). At letter \(i\) define the candidate transition on this finite correction set by clipping \(g_i(x+P_{i-1}+e)-x-P_i\) to \([-H,H]\). It agrees with the true update along the trajectory. Write \(A_i\) for its zero-one transition matrix.

Each entry of \(A_i\) has degree at most \((4H+1)d\) by interpolation over \(P_{i-1}\) and the local reader output. If \(g_i\) is affine on the core, \(A_i\) is the identity matrix on all candidates. A letter with a flat step in the core consumes at least one rank unit, since that step lies in the image of the whole preceding subword. At any fixed input there are therefore at most \(H\) indices with \(A_i-I\ne0\). Expanding the product as a sum of ordered products of \(A_i-I\), all products involving more than \(H\) such differences vanish pointwise on the raw cube. The resulting entries have degree at most \(H(4H+1)d\), independently of the length.

Use a final degree-at-most-\(4Hd\) threshold of \(P_L\) for each correction state to test the terminal condition. Under total forcing the result or its complement exactly equals \(U\). Its multilinear polynomial has degree \(mB\), since in \(\prod_{i=1}^m(1-\prod_{j=1}^B(1-X_{i,j}))\) the full monomial is nonzero.

## Failure at Lipschitz constant two

Take an arbitrarily long chain with \(N\ge4\), a singleton start \(2\), a probe at state \(2\), and forbidden interval \([3,N]\). Each of the following maps fixes every state at least \(4\), and all four send \([0,3]\) to itself. Write a map by listing its values at \(0,1,2,3\).

For the prefix, read every cell of each row and apply \((0,1,3,3)\) on ones and the identity on zeros. At the end of each row apply \((0,0,0,2)\). A trajectory entering the row at \(2\) reaches \(3\) before the reset exactly when it saw a one. The reset returns that case to \(2\) and sends an empty row to \(0\). A trajectory already at \(0\) stays there. Thus the prefix reaches \(2\) at the probe exactly on \(U\).

In the suffix use \((0,1,1,3)\) on ones and identity on zeros, with reset \((0,2,3,3)\) after each row. From state \(2\) a nonempty row visits \(1\) before resetting to \(2\), while an empty row resets to \(3\) and stays at \(3\). The suffix from the probe therefore reaches \(3\) exactly off \(U\). State \(0\) stays at \(0\) through the suffix.

The actual trajectory is safe on both cases. The probe is reachable on \(U\) and reaches the forbidden interval off \(U\), forcing its bit across all coherent cuts. The four maps are monotone with neighboring differences at most two, including the boundary between states \(3\) and \(4\). Preservation of the \(N-3\) states from \(4\) through \(N\) and a nonempty active image gives rank at least \(N-2\), hence defect at most three. The horizon is \(2m(B+1)\) and each letter uses at most one raw read. Thus even arbitrarily high rank and constant defect admit this linear-length one-read clock when neighboring images may differ by two.
