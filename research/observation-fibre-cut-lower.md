# Observation fibres and modular cut lower bounds

Let \(F:\{0,1\}^n\times\{0,1\}^n\to\{0,1\}\) be computed by one modular gate with arbitrary accepting set over a weighted sum of \(s\) Boolean bottom gates. Each bottom gate tests a fixed number of affine observations modulo fixed integers. The constants below depend on these fixed parameters. The stronger conclusion at modulus six uses coprime observations in each component after the [normalization](coprime-channel-normal-form.md), where the binary component uses ternary forms and the ternary component uses binary forms.

For two-party inner product modulo a fixed \(q\) coprime to six, the observation spans in both components must contain all but \(O(\log(n+s+2))\) of the coordinate unit vectors on each operand. A component with a collision between two distant operand strings therefore forces exponentially many gates in their distance. The supports, coefficients and degrees in the other component are unrestricted.

## Fix a Chinese remainder fibre

Write the top modulus as \(m=\prod_i p_i^{a_i}\) with distinct primes \(p_i\). Choose one remaining component \(p^a\Vert m\). Let \(X\subseteq\{0,1\}^n\) be any nonempty set of first operands such that every other component of the raw weighted sum depends only on \(y\) on \(X\times\{0,1\}^n\). For instance, fix the first-operand residues in all observations of the bottom gates with nonzero coefficients in those other components. Then the rank of the output matrix on \(X\times\{0,1\}^n\) over \(\mathbb F_p\) is at most
\[
  (Ds+1)^{p^a-1}
\]
for a fixed constant \(D\ge1\) depending only on the observation budget and moduli.

For each \(y\), fixing all components except \(p^a\) turns the top mask into a membership function of the remaining residue. Its Boolean polynomial over \(\mathbb F_p\) has degree at most \(p^a-1\) in the bottom bits, by the [digit argument](mixed-modulus-cut-lower.md#covers-over-different-fields). The coefficient of each monomial is allowed to depend on \(y\). A bottom gate on the restricted matrix has rank at most \(D\). Group the rows by its vector of first-operand residues and take one outer product per class. A product of \(j\) bottom gates has rank at most \(D^j\) by multiplying their outer products entrywise. Scaling each column by the monomial's coefficient for that column keeps the rank bound. Sum over \(j\le p^a-1\) and use \(\binom{s}{j}\le s^j\).

If \(F\) is equality, retain the same inputs \(X\) on the column side. This gives the identity and hence \(|X|\le (Ds+1)^{p^a-1}\).

Suppose \(F(x,y)=g(\sum_i x_i y_i)\) for a nonconstant Boolean \(q\)-periodic function \(g\), with \(p\nmid q\). Let \(I\) be any set of \(d\) coordinates shattered by \(X\). Pick one row per string on \(I\), and set \(y_i=0\) for \(i\notin I\). The resulting matrix is the full inner-product matrix on \(d\) bits. Its rank over \(\mathbb F_p\) is at least \(c_q2^d\) for sufficiently large \(d\), as shown below. Thus for any \(d\)
\[
  d\le (p^a-1)\log_2(Ds+1)+O_q(1).
\]
This works for arbitrary representative rows because the operation only restricts a matrix.

## Rank of a periodic inner-product matrix

For \(0\le j\le d\), set \(a_j=\sum_{t=0}^j(-1)^{j-t}\binom jt g(t)\). The multilinear polynomial for \(g(|u|)\) on the Boolean cube has coefficient \(a_{|S|}\) on the monomial indexed by \(S\subseteq[d]\). Its inner-product matrix is \(Z\operatorname{diag}_{S}(a_{|S|})Z^{\mathsf T}\), where \(Z_{u,S}=\prod_{i\in S}u_i\). The Boolean incidence matrix \(Z\) is unitriangular in any order extending inclusion. Hence the rank is exactly \(\sum_{j:a_j\ne0}\binom dj\).

Extend the field to contain the \(q\)-th roots of unity. The roots are distinct since \(p\nmid q\), and extension preserves rank. Expand \(g(t)=\sum_{\lambda^q=1} c_\lambda\lambda^t\). At least one coefficient with \(\lambda\ne1\) is nonzero. For \(j\ge1\), the binomial formula gives \(a_j=\sum_{\lambda\ne1}c_\lambda(\lambda-1)^j\). The bases \(\lambda-1\) are distinct and nonzero in this sum. If \(q-1\) consecutive coefficients \(a_j\) vanished for indices \(j\ge1\), the corresponding Vandermonde system would make every \(c_\lambda\) with \(\lambda\ne1\) vanish.

For sufficiently large \(d\), take consecutive windows of length \(q-1\) in the range \(d/3\le j\le2d/3\), dropping incomplete windows at the ends. The retained interval contains \([2d/5,3d/5]\) for all sufficiently large \(d\). Concentration of \(\mathrm{Bin}(d,1/2)\) gives mass at least \(2^{d-1}\) in these windows. Within each window the ratio of maximum to minimum binomial coefficient is at most \(3^{q-2}\), by the adjacent-ratio formula. At least one coefficient in each window is nonzero, so the rank is at least \(2^{d-1}/((q-1)3^{q-2})\). At small \(d\) the rank can be zero if \(g\) is zero at every accessible weight. For all \(d\) this gives \(d\le\log_2(1+\operatorname{rank})+O_q(1)\).

## Arbitrary masks at modulus six

Suppose the first-operand frequency spans in a coprime normal form have dimensions \(r_2\) over \(\mathbb F_2\) for the ternary preactivation and \(r_3\) over \(\mathbb F_3\) for the binary preactivation. Let the two normalized components together have at most \(S\) bottom gates. The original generalized MOD₆ model allows such a decomposition with \(S\le (n+1)^{O(1)}(s+1)\). The ranks refer to the chosen decomposition. Each result also applies with the operand roles exchanged.

Fixing the binary first-operand forms leaves a binary affine fibre of size \(2^{n-r_2}\), with \(n-r_2\) systematic coordinates. The ternary component is fixed as a function of \(y\) on that fibre. The arbitrary-mask fibre estimate gives \(\log_2(S+2)\ge n-r_2-O_q(1)\) for both equality and inner product.

For the ternary forms the largest fibre has size at least \(2^n/3^{r_3}\). Equality gives \(\log_2(S+2)\ge (n-r_3\log_2 3)/2-O(1)\) by retaining the ternary component on the binary component's fibre. For inner product any shattered set gives a bound. In particular, if \(r_3\le (\log_3 2-\epsilon)n\) for fixed \(\epsilon>0\), the largest fibre has exponentially many rows. By Sauer–Shelah it shatters \(\Omega_\epsilon(n)\) coordinates and \(S=2^{\Omega_{q,\epsilon}(n)}\).

These bounds improve the earlier [prime-power merged restriction](robust-crt-mask-lower.md#a-rank-sensitive-estimate-for-the-remaining-masks) when a large observation fibre is available. Matrix restriction can use a fibre with large VC dimension even when that fibre contains no large literal subcube.

## A periodic-weight atom bound

Let \(K\) contain a primitive \(b\)-th root of unity \(\zeta\). Assume \(b\ge2\), \(\gcd(b,q)=1\) and the characteristic of \(K\) does not divide \(q\). A nonconstant \(K\)-valued \(q\)-periodic weight function \(x\mapsto g(|x|)\) on \(h\ge q-1\) bits needs at least \((b/(b-1))^{h-q+1}\) atoms \(x\mapsto\zeta^{v\cdot x}\).

Extend \(K\) to contain all \(q\)-th roots and expand \(g(t)=\sum_{\lambda^q=1}c_\lambda\lambda^t\). Some frequency \(\lambda\ne1\) has nonzero coefficient and is outside the \(b\)-th roots. Given a probe \(r\) of \(b\)-th roots, the tensor transform \(L_r(f)=\sum_x f(x)\prod_{i:x_i=0}(-r_i)\) sends one atom to \(\prod_i(\zeta^{v_i}-r_i)\). It sends the target to \(\sum_\lambda c_\lambda\prod_i(\lambda-r_i)\). Fix \(h-q+1\) probe coordinates arbitrarily. The coefficient at the outside frequency survives. On the remaining \(q-1\) positions, evaluations at either of two distinct roots suffice to detect the sum. Indeed, each coordinate has affine dependence on its probe. If the sum vanished on that two-point grid, it would vanish for all probes over the field. Choosing the \(q-1\) other frequency parameters as probe values would leave exactly the surviving term, a contradiction.

Thus every assignment of the \(h-q+1\) fixed probe coordinates has an extension with nonzero transform. For such a probe at least one atom contributing to the representation avoids the probe root at each of the fixed positions. A single atom can account for at most \((b-1)^{h-q+1}\) such assignments. Dividing the \(b^{h-q+1}\) assignments by this bound proves the claim. The [Lean theorem](CrossOrderProbes.lean) proves the finite cover bound for any distinct finite set of frequency parameters with one outside the atom alphabet. The transform is from [Ghasemi and Kopparty](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.68/LIPIcs.ITCS.2026.68.html#S2). [Axiom audit](cross-order-probes-audit.log)

## Distant row collisions with the alternating mask

Now let \(F\) be two-party inner product with a nonconstant fixed \(q\)-periodic Boolean \(g\), where \(\gcd(q,6)=1\). For arbitrary top masks modulo six, the [mask normalization](robust-crt-mask-lower.md#density-of-a-single-residue-fibre) either gives an exponential size bound or writes the exact output as \(A\mathbin\oplus B\), where \(A\) is the binary raw component up to shift, and \(B\) tests equality with one ternary raw residue up to a possible complement. In a coprime normal form, \(A\) has \(O(S+1)\) ternary atoms over \(\mathbb F_4\). The raw ternary component has \(O(S+1)\) binary sign atoms over \(\mathbb F_3\). Testing one residue uses a polynomial of degree two, so \(B\) has \(O((S+1)^2)\) sign atoms. Complements and constant shifts leave the span bounds valid.

Take rows \(x,x'\) with Hamming distance \(d\). Suppose the Boolean row functions of either channel agree for all \(y\). This holds, in particular, if the corresponding raw channel values agree for all \(y\). Then \(F(x,y)\oplus F(x',y)\) is the XOR of the two rows of the other channel. For \(A\), this is addition in characteristic two and gives \(O(S+1)\) atoms. For \(B\), this is \(B(x,y)+B(x',y)-2B(x,y)B(x',y)\) in characteristic three and gives \(O((S+1)^4)\) atoms. For rows of one channel that are everywhere complementary, take the complement of the derivative.

At least one of \(I=\{i:x_i=1,x'_i=0\}\) and \(I'=\{i:x_i=0,x'_i=1\}\) has size at least \(d/2\). Free the \(y\) coordinates in that set and set all others to zero. One target row is the constant \(g(0)\), while the other is \(g(|y|)\). Their XOR is a nonconstant \(q\)-periodic weight function, possibly complemented. Restricting an atom drops the fixed coordinates. The preceding atom bound gives \(d=O_q(\log(S+2))\). The argument also bounds the distance of column collisions.

In particular, let \(C_p\) be the first-operand coefficient matrix of the active coprime observations over \(\mathbb F_p\), for \(p=2\) or \(3\). Any \(v\in\ker C_p\) is the difference of two Boolean \(x\) rows with Hamming distance \(\operatorname{wt}(v)\). For \(p=3\), realize the nonzero residues as \(1-0\) and \(0-1\). These rows have the same raw channel for every \(y\). Hence every kernel vector has weight \(O_q(\log(S+2))\). In a uniformly random kernel vector every coordinate that can be nonzero is nonzero with probability \(1-1/p\). The kernel is supported on \(O_q(\log(S+2))\) coordinates. By orthogonality, every other coordinate unit vector lies in the observation row span. The polynomial normalization overhead converts the logarithm to \(O(\log(n+s+2))\). If the first branch of the mask normalization already gave exponential size, the span bound is automatic after increasing its constant.

The span bound also holds for frequency differences. For \(B\), first center the ternary preactivation at the tested residue, including a zero-frequency term if the change leaves a nonzero constant coefficient. A pair of inputs agreeing on all frequency differences multiplies the centered preactivation by a common sign, preserving its zero test. For \(A\), such a pair multiplies its ternary-atom expansion by the same cube root throughout the row. Since the two rows are Boolean, the multiplier either is one or forces both rows to be zero. Thus an affine frequency span can miss a dense direction even when the corresponding linear span is full. For example, odd-weight parity frequencies can span the whole binary space, while flipping every operand bit negates their sum and preserves its zero test. This example uses a centered ternary sum with zero constant coefficient.

## Application and boundary

Use the [constant-width rank-one ordered graph](mixed-modulus-cut-lower.md#ordered-graphs-with-a-common-readout), fixed at each \(n\). It forces \(z_{\sum_i x_i y_i}\) at the common probe of every coherent cut. Set the lookup bits \(z_j=g(j)\). This restriction preserves the modular observation basis. The explicit binary cubic construction has \(N=O(n\log(n+2))\) description bits and a probe address of \(O(n)\) bits. Its transition decoder itself lies in generalized depth-two MOD₆.

Any exact cut whose normalized observation space has a kernel direction affecting \(\delta n\) projected bits in either operand and either channel, for fixed \(\delta>0\), needs \(2^{\Omega_{q,\delta}(n)}\) bottom gates, which is \(2^{\Omega_{q,\delta}(N/\log(N+2))}\) in the description length. For example, this applies to a channel built from parities of an arbitrary family of even subsets of that operand. Those parities may have rank \(n-1\), yet flipping all \(n\) operand bits preserves the channel. The fibre-size estimate gives only a constant bound at rank \(n-1\).

Full observation rank in both channels is possible with linearly many gates, by including singleton coordinates. The argument gives no exponential lower bound in that case. Lean checks the atom transform, interpolation and cover count. The periodic rank, Fourier specialization and circuit transfers are written proofs.
