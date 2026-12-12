# A forced readout for dense spaces of translations

Fix \(k\ge3\) and \(\delta>0\). Let \(N=2^m\) and use data bits \(z_j\) and selection bits \(a_j\) indexed by \(j\in\mathbb F_2^m\). The remaining input consists of \(k\) shifts \(t_1,\ldots,t_k\in\mathbb F_2^m\). Define
\[
F(z,a,t)=
\left[\sum_{j\in\mathbb F_2^m}a_j\prod_{\ell=1}^k z_{j+t_\ell}
       \bmod7\in\{0,1,3\}\right].
\]
This is a uniform Boolean readout with \(2N+km\) raw bits and polynomial circuit size. All choices of the shifts and selection bits are inputs to a single circuit. Index addition is XOR, and each addressed bit can be selected by an ordinary binary multiplexer.

Consider an exact canonical MOD₆ decomposition \(F=A\oplus[Q=0]\) as in the [four-point bound](parallelogram-channel-lower.md). Let \(S\) denote the number of effective ternary atoms of the Boolean function \(A\). Take any \(k\)-dimensional \(H\le\mathbb F_2^N\) of translations of the data bits such that every nonzero \(u\in H\) has weight at least \(\delta N\). Extend these translations by zero on the selection bits and shift indices. For every \(\gamma\in H^*\), take the affine rank \(r\) of the effective Walsh frequencies of \(Q\) that restrict to \(\gamma\) on \(H\), assigning rank zero to the empty set. Then
\[
\log(S+2)\ge c_{k,\delta}\,N/(r+1)
\]
for a positive \(c_{k,\delta}\). The hypothesis permits large ranks in all four cells cut out by any two directions, even directions outside \(H\).

## Selecting independent coordinate blocks

Choose the shifts \(t_\ell\) independently uniformly. At a fixed block \(j\), the coordinate functions \(u\mapsto u_{j+t_\ell}\) on \(H\) are independent samples from the multiset of the \(N\) coordinate functions. Given any proper subspace of \(H^*\), choose a nonzero \(u\in H\) annihilating it. At least \(\delta N\) coordinate functions take value one on \(u\), and all of them lie outside the subspace. The probability of selecting a basis of \(H^*\) in \(k\) samples is therefore at least \(\delta^k\).

For a fixed shift tuple, every data position occurs at most \(k\) times across all blocks, since \(j\mapsto j+t_\ell\) is a bijection for each \(\ell\). By expectation some shift tuple has at least \(\delta^k N\) good blocks. A greedy matching leaves at least \(\delta^k N/(k(k-1)+1)\) pairwise disjoint good blocks. Fix the flags to select just this matching. These choices depend on \(H\). They are literal constants, so taking them leaves the bounds on \(S\) and the affine rank \(r\) valid.

On a good block the restriction from \(H\) to its \(k\) raw bits is an isomorphism. As the input is translated along \(H\), that block contributes one to the dot product sum at exactly one corner \(u\in H\). Any corner can be obtained by setting the base raw bits appropriately. Allocate the good blocks to \(2^k-1\) groups indexed by the nonzero \(u\in H\). On a block in group \(u\), choose between the two base assignments that make its contribution occur at \(0\) or \(u\), using one fresh bit. Each raw bit is then a literal or a constant. The map from group weights to the \(2^k\) corner residues has directions \(E_u-E_0\). These span the subspace of vectors with coordinate sum zero.

## An orbit residual and residue steering

The orbit residual is
\[
D_\gamma Q(z,a,t)=\sum_{u\in H}(-1)^{\gamma(u)}Q(z+u,a,t).
\]
A Walsh frequency contributes zero unless its restriction to \(H\) is \(\gamma\), in which case it contributes \(2^k\) times the atom over \(\mathbb F_3\). This follows by cancellation in pairs if the restricted character differs from \(\gamma\). A zero residual excludes exactly one nonzero \(Q\) value in the whole orbit. A nonzero residual excludes all \(Q\) values zero.

The selected cell's frequency differences have rank at most \(r\) under the literal substitution. Apply the prime-power equal-copy argument of the [four-point bound](parallelogram-channel-lower.md#a-four-point-residual) in every group. The residual now has constant zero status, and each group still has \(\Omega_{k,\delta}(N/(r+1))\) independent bits whenever this ratio exceeds a constant. Group-weight changes are multiplied by a power of two and hence remain units modulo seven.

Use a generic anchor for all groups. Preserve the \(2^k\) orbit values of \(A\) at that anchor by the product of their equality indicators. The product has at most \((S+1)^{2^k}\) ternary atoms. Each term is still 3-periodic on a partition with at most three coefficient blocks. The [steering proof](parallelogram-channel-lower.md#keeping-the-other-channel-fixed-while-changing-residues) thus applies when the groups have length at least \(C_k\log(S+2)\). It yields any prescribed vector of corner residues with the fixed total sum. Such vectors realize all Boolean label patterns. Choose arbitrary valid residues for all but four corners, and choose the last four with the remaining total by [the finite residue lemma](ParallelogramResidues.lean).

If the residual is zero choose readout labels making \(Q\) zero at every corner but one, according to the recorded \(A\) values and \(F=A\oplus[Q=0]\). If the residual is nonzero choose readout labels making \(Q\) zero everywhere. The construction gives a contradiction. Decreasing \(c_{k,\delta}\) covers the small-ratio case.

## This condition need not appear on a parallelogram

Write \(L=2N+km\) for the complete raw dimension. Dense examples of \(H\) exist by taking each element of \(H^*\) equally often as a coordinate evaluation, so all nonzero translations have weight \(N/2\). For a fixed such \(H\), select \(O(L)\) distinct Walsh frequencies uniformly outside one chosen codimension-\(k\) coset of \(H^\perp\). These may be the effective frequencies of a preactivation \(Q\) for a polynomial-size circuit, with weight one for each. Its chosen \(H\)-cell is empty. Nevertheless with positive probability every quadrant cut out by any two independent directions in the full raw input has affine rank at least \(L-3\).

In fact such a quadrant \(\Gamma\) has dimension \(L-2\), and the excluded coset covers at most half of \(\Gamma\) since \(k\ge3\). Any codimension-two affine space within \(\Gamma\) covers at most one fourth. A random permitted frequency has probability at least \(1/16\) of being in \(\Gamma\) outside that affine space. There are only \(2^{O(L)}\) choices of the two directions, quadrant label and such codimension-two space. Sampling \(C L\) frequencies for large constant \(C\) and taking a union bound proves the claim. Repetitions of these sampled frequencies have probability tending to zero. For \(k\ge4\) the same argument works for affine hyperplanes within \(\Gamma\), giving full rank in each quadrant. These spectra evade any low-rank or empty two-direction cell, while the higher-dimensional residual still applies.

## Application to ordered cuts

Take \(F\) as the verifier of the [common-probe construction](ordered-quantified-probes.md), with one unused quantified bit and the band-zero start used in the [rank-one transfer](mixed-modulus-cut-lower.md#ordered-graphs-with-a-common-readout). The Boolean verifier has \(O_k(N^2)\) gates by implementing each of the \(kN\) addressed taps by an \(O(N)\)-gate multiplexer and using a popcount tree. The cubic compiler in characteristic two gives a constant-width safe graph of full product rank one with polynomial description in \(N\). The free data, selection and shift bits are all literal input fields at the single forced readout. Its decoder is produced from the verifier circuit without evaluating the readout over all inputs.

For \(r\) constant the lower bound is exponential in \(N\) and stretched exponential in the explicit decoder length. For \(r\le N^{1-\eta}\) it gives \(\exp(\Omega_{k,\delta}(N^\eta))\), preserving a stretched-exponential lower bound after the polynomial atom overhead of coprime normalization. The raw dimension and the direction-space hypothesis refer to data indices rather than the larger clock encoding.
