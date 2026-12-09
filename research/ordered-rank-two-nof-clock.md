# Clock lower bounds from multiparty disjointness

Consider a table of \(m\) rows and \(B\) bits per row. Let \(U\) mean that every row is nonempty. Use the two full saturated unit shifts on \(0,\ldots,N\) with terminal state \(N\) forbidden. The nonempty start set, horizon \(T\), state width and probe \((t,a)\) are fixed before the table is chosen. Require safety and full product rank at least two on every table. A letter decoder at a fixed address may use arbitrary computation and at most \(d\) adaptive raw bit reads.

**Clock theorem.** For every fixed \(1\le d<B\), if the fixed probe is forced to one exactly when there is an empty row and to zero otherwise, then \(\log_2(t+1)=\Omega_d(\sqrt m)\). With polarity reversed, \(\log_2(T-t+1)=\Omega_d(\sqrt m)\). The width is arbitrary. With \(d=B\), both polarities have constructions of horizon and width \(O(m)\).

More generally, let \(k>d\) active columns remain after fixing all other entries to zero, and put
\[
\Lambda=c\frac{\sqrt m}{2^k k}
\]
for a sufficiently small absolute \(c>0\). For \(m\ge C4^k k^2\) with an absolute \(C\), the respective clock logarithm is at least \(\Lambda-O(k+d\log(mk+1))\). In particular the bound is superlogarithmic for \(d+1\le (1/2-\epsilon)\log_2 m\), choosing \(k=d+1\) and any fixed \(\epsilon>0\). For fixed \(d\) and \(m=2^n\) the address must have \(\Omega_d(2^{n/2})\) bits. The earlier [degree-three bound](ordered-rank-two-cubic-clock.md) gives a stronger exponent at its stated widths.

The proof also treats arbitrary real coefficients. A disjunction of \(s\) sound certificates, each an intersection of at most \(J\) degree-\(d\) polynomial threshold tests, can cover \(U\) only if
\[
 \log_2 s+O\bigl(J(d\log(mk+1)+\log k)+k\bigr)\ \ge\ \Lambda .
 \tag{1}
\]
Soundness here means that each entire certificate implies \(U\). The individual tests in an intersection can accept tables outside \(U\).

## A signed hard distribution on the active columns

After the zero restriction, \(U\) on the \(m\times k\) free table is set disjointness on the complemented columns. Give player \(i\) all columns except column \(i\). A cylinder intersection is a product of \(k\) indicator functions, with the \(i\)-th function depending only on player \(i\)'s view.

There is a probability measure \(\mu\) on these tables and a sign \(H\) such that \(\mu(U)>1/6\), \(H=+1\) on \(U\) up to \(\mu\)-null sets, and
\[
 \left|\mathbb E_\mu[H\chi]\right|\le 2^{-\Lambda}
\]
for every cylinder intersection \(\chi\). Use Sherstov's proof of Theorem 6.9, equations (131)–(134), with the sign reversed. Take the base gadget to be unique disjointness on \(r=\Theta(4^k k^2)\) rows, with the constant sufficiently large. Theorem 4.27 makes the repeated-discrepancy factor in (131) less than a fixed constant below one. The dual for AND on \(n=\lfloor m/r\rfloor\) gadgets then gives discrepancy \(2^{-\Omega(\sqrt n)}\) and places mass greater than \(1/6\) on the positive event. Unique disjointness agrees with disjointness on its promise, and the measure is supported on that promise in every gadget. Fill the remaining fewer than \(r\) rows with fixed nonempty rows. Any cylinder on the padded input restricts to a cylinder on the free input, and the nonempty event stays the same. Column complementation also preserves all cylinder classes. [Sherstov, Theorem 4.27 and proof of Theorem 6.9](https://web.cs.ucla.edu/~sherstov/pdf/directional.pdf#page=68)

## Exact sums and the weight of a sound certificate

First extend the discrepancy estimate to products of complex functions in the unit disk, one from each player's view. Split each function into its positive and negative real and imaginary parts. There are at most \(4^k\) resulting products of \([0,1]\)-valued functions, with coefficients of absolute value one. Write each such function as the integral of indicators of its level sets. Each integrand in a product is a cylinder intersection. The weighted expectation of the original product is bounded in absolute value by \(4^k 2^{-\Lambda}\).

Suppose \(E_h=\sum_i z_{h,i}-u_h\) for \(1\le h\le J\), with integers \(u_h\) public and each integer \(z_{h,i}\) depending only on player \(i\)'s view. Choose a modulus \(M\) larger than all \(|E_h|\) on the finite domain. The indicator of all equations \(E_h=0\) is
\[
 M^{-J}\sum_{w\in\{0,\ldots,M-1\}^J}
 \exp\left(\frac{2\pi\mathrm i}{M}\sum_h w_h E_h\right).
\]
For a fixed \(w\), the integrand is a product of one local phase per player and a unit public constant. Thus the same \(4^k 2^{-\Lambda}\) bound holds for an intersection of exact equalities. If the intersection implies \(U\), its probability equals its weighted expectation with \(H\) and so is bounded by \(4^k 2^{-\Lambda}\).

For signed integer addends \(a_i\) with each \(a_i<2^b\), strict positivity of their sum is equivalent to an exact equality at one of \(b\) binary positions,
\[
 \sum_i a_i>0\quad\Longleftrightarrow\quad
 \sum_i\left\lfloor a_i/2^j\right\rfloor=u
 \quad\text{for some }0\le j<b,\ 1\le u\le k .
 \tag{2}
\]
For the forward implication, the sum of truncated addends is positive at position zero and nonpositive at position \(b\). At its largest positive position \(j\), the sum is twice the next sum plus at most \(k\) low bits. For the reverse implication, restoring the lower bits can only raise the sum above the positive truncated sum scaled by \(2^j\). Floor division is toward negative infinity for negative addends. [Lean](DigitSignWitness.lean) · [Axiom audit](digit-sign-audit.log)

Let a sound certificate be the conjunction of tests \(\sum_i a_{h,i}>0\), with \(a_{h,i}\) visible to player \(i\) and \(a_{h,i}<2^{b_h}\). Use (2) separately for each test. Every choice of positions and positive integers gives a sound intersection of exact equalities, and their union is the certificate. Its unconditional mass is at most
\[
 4^k 2^{-\Lambda}\prod_{h=1}^J k b_h .
 \tag{3}
\]
To apply (3) to a real polynomial threshold test, first replace its coefficients by bounded integers. On the finite input set, move its threshold an arbitrarily small amount away from zero to make all signs strict, and scale to unit margins. Use the \(D=\sum_{i=0}^{d}\binom{km}{i}\) multilinear monomials as the features, including the constant. The linear program with the unit-margin constraints and all coefficient magnitudes bounded by a variable \(z\), minimized over \(z\), has an optimal vertex. Its optimal face is nonempty and bounded because \(z\) is fixed there. The active constraints of the original program at a vertex give a nonsingular \((D+1)\)-square system with entries in \(\{0,1,-1\}\) and right sides in \(\{0,1\}\). By Cramer's rule and the determinant bound for rows of Euclidean norm at most \(\sqrt{D+1}\), clearing the denominator gives integer coefficients of \(O(D\log(D+1))\) bits. Signs are preserved on every table.

Every monomial misses at least one column when \(d<k\), so assign it to a player whose view contains it. The resulting local polynomial totals have a common bound \(b=O(D\log(D+1))\) on their bit lengths. This gives \(\log(kb)=O(d\log(mk+1)+\log k)\). Since \(\mu(U)>1/6\), equation (3) bounds the fraction of \(U\) covered under the hard law by \(6\,4^k (kb)^J2^{-\Lambda}\). Summing over the proposed cover gives (1).

## Uniform nonempty tables

For fixed \(d,B,J\) with \(1\le d<B\), a sound certificate as in (1) accepts at most \(2^{-\Omega_{d,B,J}(\sqrt m)}\) of uniform tables having no empty row. To obtain the uniform law, use the particular balanced unique-disjointness gadget in Sherstov's Definition 4.20 and proof of Theorem 4.27. Write its size \(L=u(2^k-1)+2^{k-1}=\Theta(4^k k^2)\), with \(u\) chosen sufficiently large. In the paper the players are the matrix rows and the universe positions are columns. After transposing and complementing, each yes gadget is a permutation of a fixed multiset of nonzero \(k\)-bit rows. Its histogram \(h_x\) is \(u+1\) for odd \(x\ne0\) and \(u\) for even \(x\ne0\). The block \(H'_{k,u}\) contributes \(u\) copies of each nonzero pattern and \(T_k\) contributes the odd patterns. On \(n\) gadgets the hard law used above has discrepancy \(2^{-\Omega(\sqrt n)}\). Conditional on yes its histogram is exactly \(n h\), since the weighting by the AND dual vector is constant on the all-yes event. [Sherstov, Definition 4.20 and proof of Theorem 4.27](https://web.cs.ucla.edu/~sherstov/pdf/directional.pdf#page=45)

Embed a \(k\)-bit row as \(\iota(x)=(x,0^{B-k})\). Fix a histogram \(c_y\) of \(m\) nonzero \(B\)-bit rows. Whenever \(n h_x\le c_{\iota(x)}\) for every embedded pattern, pad the gadgets with the corresponding fixed nonzero rows to reach \(c_y\) on yes. This padding is independent of the sampled table. For a fixed permutation of the \(m\) row positions, restricting the certificate to these padded and embedded tables preserves soundness and degree. The conditional bound from (3) thus holds for every such permutation. Averaging over a uniform row permutation makes the yes table uniform on the specified histogram, proving the same bound on that type.

For a uniform nonempty table, write \(A_B=2^B-1\) and \(S_k=2^k-1\). Each embedded pattern has count at least \(m/(2A_B)\) except with probability at most \(S_k e^{-m/(8A_B)}\) by the binomial lower tail and a union bound over embedded patterns. On every other type take \(n=\lfloor m/(2A_B(u+1))\rfloor\), which is \(\Omega(mS_k/(A_B L))\) when \(mS_k\) is sufficiently large compared with \(A_B L\). Thus the conditional certificate density bound on uniform nonempty tables is
\[
 S_k e^{-m/(8A_B)}
 +6\,4^k(kb)^J\, 2^{-\Omega\left(\frac{\sqrt m}{2^k k}
                         \sqrt{\frac{S_k}{A_B}}\right)} .
\]
Here one may use the same \(b\) computed on all \(m\) rows. At \(B=k\) the histogram step loses only an absolute factor in the exponent.

The dependence on \(B\) for uniform tables is necessary. If \(w_i\) is the number of ones in row \(i\), the quadratic score
\[
 (B/2)^2-\sum_i(w_i-B/2)^2
\]
is nonpositive whenever a row is empty. On uniform nonempty rows each expected squared term is at most \(B/[4(1-2^{-B})]\), so the strict-positive region has density at least \(1-m/[B(1-2^{-B})]\) by Markov's inequality. The hard-distribution clock lower bound remains independent of \(B\).

## From the cover to the two clock bounds

Let \(P_i\) be the signed prefix height at layer \(i\), \(z=P_T\), \(q=a-P_t\) and \(s_0\) the largest start. Write \(A=q+z-N\) and \(R=q-s_0\). The [clip geometry](OrderedRankTwoProbeCertificates.lean) and safety give the following sound cover in the polarity where the probe is forced to zero on \(U\),
\[
 (A\ge0\ \land\ R>0),\qquad q+P_i-N>0\quad(0\le i<t).
 \tag{4}
\]
Indeed, any forced-zero probe satisfies \(A\ge0\) and either \(R>0\) or a prefix peak \(P_i>z\) before \(t\). In the latter case \(q+P_i-N=A+P_i-z>0\). On a table with an empty row the probe is reachable, so \(q\le N-P_i\) for every prefix index. The residual is sound because if \(A\ge0\), the probe is strictly above the lower prefix clip endpoint. If it is also above the maximum start, no start reaches it. Since every table has a forced label, this is a forced-zero probe. The strict endpoint claim follows from full rank at least two, which gives \(-\min_i P_i<N-\max_i P_i\le N-z\le q\).

In the opposite polarity, a probe is forced to zero exactly when \(A\ge0\) and the suffix maximum equals \(z\). The latter criterion follows by translating the suffix clipping interval and using its rank at least two. Therefore \(-A>0\) and \(P_i-z>0\), \(t\le i<T\), are individually sound tests for \(U\) and cover \(U\). On a safe table a forced-one probe cannot have the forbidden terminal state as its successor. [Prior derivation of both covers](ordered-rank-two-cubic-clock.md)

The letter at an address is a degree-at-most-\(d\) real polynomial on the raw cube, by expanding its adaptive read tree into signed leaf indicators. Any height difference and either public offset preserves that degree. Apply (1) with \(J=2\) to (4), or with \(J=1\) to the suffix cover. In particular, the prefix bound has no dependence on the horizon or the numerical magnitude of the original weights.

## Unlimited bit reads with a column omitted on each leaf

There is a variant with no bound on the number of raw reads at a letter. On the same \(k\) active columns, require only that each complete leaf transcript of the letter decoder omit some whole active column. Different leaves and different addresses may omit different columns. Assign a signed leaf to a player missing an omitted column. That player can check all the signed leaf's queries locally. Exactly one leaf is active at an address, so over an \(L\)-letter window each player's local subtotal lies in \([-L,L]\). A nonconstant comparison with a public offset can put the offset in one subtotal and keep every subtotal bounded by \(2L+2\) in magnitude. A comparison whose public threshold is outside the possible range is constant and admits a fixed subtotal. A weak integer threshold can be shifted by one to become strict. Thus its \(b_h\) in (3) can be \(O(\log_2(L+2))\), even if the chain width is larger.

For the prefix tests and the residual \(R\) in (4) the window lengths are at most \(t\). For \(A\) the window length is \(T-t\). Summing (3) over the prefix tests and the residual gives, with an absolute \(C_1\),
\[
 t\,k\log_2(t+2)
 + k^2\log_2(t+2)\log_2(T-t+2)
 \ \ge 2^\Lambda/(C_1\,4^k).
 \tag{5}
\]
At fixed \(k\) this implies either \(\log_2(t+2)=\Omega_k(\sqrt m)\) or \(\log_2(T-t+2)\ge 2^{\Omega_k(\sqrt m)}\). For the other polarity all the tests use suffix windows of length at most \(T-t\). Their count is at most \(T-t+1\). The same argument gives \(\log_2(T-t+1)=\Omega_k(\sqrt m)\) for large \(m\). This also applies when a letter reads all \(m\) entries of each column it uses.

## Reading a whole row allows linear clocks

For \(d=B\) a letter may read a whole row. Let \(e\) be the number of empty rows, \(h=2m\), \(N=h+2\), and start at \(a=3\). The schedules below have net prefix height zero, terminal signed height \(h-1\), and full maximum \(h\), achieved on exactly one side of the probe. Their full minimum is at least \(-1\). A height span at most \(h+1=N-1\) gives full rank at least two.

The first scan is a loop of length \(4m\) and has peak \(2(m-e)\). For each nonempty row take two positive steps, and for each empty row take a negative and a positive step. Then reverse this word and change all its signs. The maximum is \(2(m-e)\) and the minimum is at least \(-1\). In the second scan rise to height \(h-1\), then use a positive and negative step for each empty row and a negative and positive step for each nonempty row. It ends at \(h-1\) and peaks at \(h\) exactly when there is an empty row.

For the first polarity use the first loop as the prefix and the second scan as the suffix. If there is an empty row, the prefix maximum is at most \(h-2\) and the prefix reaches \(a=3\). If all rows are nonempty, the prefix maximum is \(h\) and it reaches \(2\). On that input the suffix maximum is \(h-1\), so the probe at \(3\) goes to \(N\). On all inputs the start finishes at \(N-1\). This follows by clipping the prefix to \([-\min P_i,N-\max P_i]\) on its window, then applying the suffix clip and adding \(h-1\). The lower clip endpoints are at most one and do not affect the values two and three.

For the opposite polarity use the second scan as the prefix, followed by the reverse of its initial ramp with signs changed to return the height to zero. Use the first loop as the suffix, followed by a ramp to \(h-1\). Now the prefix peaks at \(h\) exactly when there is an empty row, and the suffix peaks at \(h\) exactly when all rows are nonempty. The same endpoint calculation forces the opposite labels and keeps the start safe. Both schedules use \(O(m)\) letters at fixed positions. A decoder uses public row and slot arithmetic and either reads one row or returns a constant.

Even when more clock layers are available, a fixed raw-read cap requires \(N\) to grow with \(m\). Full rank at least two implies every height difference has at most \(2N-1\) possible integer values in \([-(N-1),N-1]\). Interpolate any single comparison on these values by a univariate polynomial of degree at most \(2N-2\). This gives an exact zero/one polynomial for each single-test certificate of degree at most \(2d(N-1)\), or at most \(4d(N-1)\) for the residual intersection. Restrict to just one bit in each row. The sum of the covering certificate indicators vanishes on every assignment except the all-one assignment, where it is positive. Its multilinear polynomial must be a nonzero multiple of the product of the \(m\) bits, which has degree \(m\). Thus \(m\le4d(N-1)\), with \(m\le2d(N-1)\) in the suffix-only polarity.

Lean checks the finite digit witness and the previously checked clip rules. The distribution, Fourier estimate, integer weight reduction, interpolated width bound and full schedules use the written arguments above.
