# Sharp bounds for signed row-additive thresholds with two unread bits

Let \(m\) independent rows have width \(B\), let \(k=c-1\) for \(2\le c\le B\), and set
\[
 q_0=\left\lfloor\frac{k\log B}{16\log(2+k\log B)}\right\rfloor,
 \qquad \delta=\frac{q_0}{2^{B+1}}.
\]
Logarithms in \(q_0\) are natural. The estimates below use sufficiently large absolute \(B\), so \(q_0\ge1\). A strict threshold \(\gamma+\sum_i f_i(x_i)>0\), with real row scores of degree at most \(B-c\), is sound if it accepts only tables without an empty row. There is one distribution on nonempty tables under which every such threshold accepts with probability at most \(\exp(1-(1-e^{-1})m\delta)\). Sound covers therefore require \(\log_2 s=\Omega(m\delta)-O(1)\). The row scores, weights and offset may be arbitrary reals.

For the two-shift fixed-probe model with full rank at least two, if every letter reads one publicly specified row, the address bound applies to the suffix when the probe is one on all-nonempty inputs. For the opposite polarity it applies to the prefix after reserving \(O(2^B/\sqrt B)\) rows. Thus at \(c=2\) the optimal total address length in this model, for either polarity, is
\[
 \Theta\!\left(\log(m+1)+\frac{m\log B}{2^B\log\log B}\right).
\]
This matches the [explicit weighted construction](ordered-rank-two-anti-hadamard-guards.md) and strengthens the lower bound for nonnegative zero-sum certificates.

## One row with unbounded deficits

Let \(p\) be nonnegative on the whole \(B\)-bit row cube with degree at most \(B-c\) and \(p(0)\ge1\). Define a nonzero row law \(\rho\) by mixing with equal weights the uniform nonzero law and the uniform law on the nonzero tail \(\bigl\{x:\bigl||x|-B/2\bigr|>\sqrt{B\log B}\bigr\}\). This tail contains at most \(2^{B+1}/B^2\) words by the binomial tail bound. We show that
\[
 \mathbb E_{x\sim\rho}\min(p(x),1)\ge\delta.                    \tag{1}
\]
Let \(A=\{x\ne0:p(x)\ge1\}\). If \(|A|\ge q_0\) the uniform component proves (1), and if \(A\) hits the tail the tail component proves (1). Otherwise \(s=|A|<q_0\) and every row of \(A\) is central.

For \(i\in[B]\), let \(v_i\in\{0,1\}^{A}\) list the values of bit \(i\). Let \(V\) be the span of their pointwise products of lengths between one and \(k\). For the tilt \(J_0(x)=(1-2|x|/B)^k\), the vector \(\mathbf1-J_0|_A\) lies in \(V\) by expansion and Boolean idempotence. If \(\mathbf1\notin V\), select independent Boolean columns spanning \(V\), append \(\mathbf1\), and choose a full-rank square minor. The cofactors of its last column give an integer vector \(h\) annihilating \(V\), with \(|h\cdot\mathbf1|\ge1\) and \(\|h\|_1\le s^{1+s/2}\). But on \(A\) the tilt has magnitude at most \(\varepsilon^k\) with \(\varepsilon=2\sqrt{\log B/B}\). For absolute large \(B\), \(s^{1+s/2}\varepsilon^k\le B^{-5k/24}\), using \((1+s/2)\log s\le k\log B/8\) and \(\log(1/\varepsilon)\ge\log B/3\). This would make \(|h\cdot\mathbf1|=|h\cdot (J_0|_A)|<1\). Hence \(J_0|_A\in V\).

Solve for \(J_0|_A\) using independent product columns and a nonsingular square submatrix. Its determinant is a nonzero integer. Cramer's rule and Hadamard's bound give a degree-at-most-\(k\) polynomial \(C\) of nonempty monomials with \(C|_A=J_0|_A\) and coefficient norm at most \(s^{1+s/2}\varepsilon^k\). If \(A\) is empty use \(C=0\). The corrected tilt \(J=J_0-C\) vanishes on \(A\), equals one at zero, has magnitude at most \(1/q_0\) on the central cube, and magnitude at most two everywhere. For the central bound use \(\varepsilon^k+B^{-5k/24}\le1/q_0\) for all sufficiently large \(B\), uniformly in \(k\), since \(q_0\le k\log B\).

The parity-signed sum of \(pJ\) is zero since its degree is at most \(B-1\). The zero input contributes \(p(0)\ge1\), while all terms from \(A\) vanish. With \(V(x)=\min(p(x),1)\) on nonzero words, the triangle inequality gives
\[
 1\le q_0^{-1}\sum_{x\ne0\text{ central}} V(x)
      +2\sum_{x\ne0\text{ in the tail}} V(x).
\]
The two uniform components of \(\rho\), with \(4q_0\le B^2\), give (1). This argument controls truncated values even when the positive support away from \(A\) has arbitrarily small weights. [Finite parity cancellation in Lean](BalancedGuardSupport.lean)

## Additive scores and sparse interactions

For a sound row-additive threshold write \(M_i=\max_{x} f_i(x)\) and \(C_*=\gamma+\sum_i M_i\). If \(C_*\le0\) it never accepts. Otherwise \(p_i=(M_i-f_i)/C_*\) is nonnegative on all rows. Setting row \(i\) to zero and the others to maximizers shows \(p_i(0)\ge1\). Acceptance implies \(\sum_i p_i<1\), hence \(\sum_i\min(p_i,1)<1\). Under independent \(\rho\) rows the truncated variables \(V_i\) are independent, take values in \([0,1]\), and have means at least \(\delta\). The chord inequality \(e^{-V_i}\le1-(1-e^{-1})V_i\) and Markov's inequality give the stated bound, uniformly in the threshold.

A mixed score is also covered when many rows form an independent set in its row interaction graph. Join two rows if a monomial with nonzero coefficient uses both. Fix other rows to arbitrary nonzero values. On an independent set of \(h\) rows the restricted score is row-additive and sound, so the bound has \(h\) in place of \(m\). Since \(\rho\) is fixed and the conditioning argument is uniform, different thresholds may use different independent sets. A graph with \(E\) edges has an independent set of size at least \(m^2/(m+2E)\), by randomly ordering the vertices and retaining those earlier than all of their neighbors, followed by Cauchy–Schwarz. For an integer degree-\(d\) score of coefficient norm \(W\), \(E\le\binom d2 W\). This bounds covers with few interactions and leaves arbitrary dense interactions open.

## The prefix residual costs fewer than \(2^B\) rows

Use the [rank-two clock covers](ordered-rank-two-nof-clock.md#from-the-cover-to-the-two-clock-bounds). The suffix consists of sound single comparisons, so the preceding theorem applies directly. The prefix has sound single comparisons plus one sound intersection of two row-additive comparisons. In an integer clock weak comparisons can be made strict by adding a constant \(1/2\).

For any row score \(f\), let \(l\) be its minimum on nonzero rows and \(\Delta\) its range there. Take \(J_1(x)=1-2|x|/B\). Parity cancellation for \((f-l)J_1\) gives \(\max(0,l-f(0))\le Z\Delta\), where \(Z=\sum_{x\ne0}|J_1(x)|\le 2^B/\sqrt B\) by Cauchy–Schwarz on uniform bits. Put \(z_0=\lceil Z\rceil\). An intersection of \(J_*\) such row-additive tests that is sound on \(r>J_*^2 z_0\) rows must miss a nonempty table. Otherwise each test is strictly positive at the sum of its nonempty-row minima. Mark the \(J_*z_0\) largest deficits \(\max(0,l-f(0))\) for each test and choose a row outside their union. Erase that row. For each test in turn, choose \(z_0\) previously unused marked rows and set them to its maximizing nonempty values. Each marked deficit dominates the erased row's deficit, so the range on those \(z_0\) rows recovers the loss. All other rows contribute at least their minima. Every test would still pass, contradicting soundness.

Reserve \(4z_0+1\) rows and leave the others free. After fixing the free rows to a nonempty table, the residual intersection misses at least one nonempty reserve filling. For each of its two tests, minimize its reserve score over nonempty fillings. The two resulting fillings are independent of the free rows, by additivity. At least one makes the residual fail on each free nonempty table. Consequently at most twice as many sound single prefix tests after restriction cover all nonempty free tables. Applying (1) yields the prefix bound with \(m-4z_0-1\) in place of \(m\), whenever that is positive.

At \(c=2\), \(q_0=\Theta(\log B/\log\log B)\), so \(q_0 z_0/2^B=o(1)\). The reserve does not affect the order of the exponent when that exponent grows. Independently, every row must be assigned at least one address: otherwise changing only that row between empty and nonempty leaves the whole word unchanged. Thus \(T\ge m\) and \(\log(T+2)=\Omega(\log(m+1))\). These arguments, together with the finite clipping and parity lemmas, give the claimed matching bounds. The truncated-weight estimate and reserve argument are proved in text.
