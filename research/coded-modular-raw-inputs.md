# Coded MOD6 lower bounds with all raw bits as free ports

For every sufficiently large even \(N=2n\), there is an explicit injective dictionary of \(M=\Theta(N^2)\) modular probes on \(N\) Boolean bits. At each fixed AND/OR/NOT depth \(d\), the Boolean circuit above these probes requires \(\exp(\Omega_d((n/\log n)^{c_d}))\) size to compute binary inner product exactly, for some \(c_d>0\). This bound allows every raw Boolean input as an additional free port alongside the modular dictionary. The average-case bound of the main construction also holds. [Proof without extra ports and quantitative moment bound](coded-modular-probes.md)

It suffices that the binary matrix \([I_N\mid A_2]\) has no nonempty dependence on at most \(k\) columns, and that \(A_3\) has the ternary distance property from the main proof. Treat the observations as symbols in \((\mathbb Z_2)^N\times(\mathbb Z_6)^M\). The Fourier coefficient for any character of support at most \(k\) with nonzero ternary part still has attenuation \(\cos(\pi/6)^w\). Raw-bit characters change only the two-primary part of the combined coefficient. A nontrivial character with zero ternary part has a nonzero binary combined coefficient by the augmented-matrix hypothesis and cancels exactly. Every character still factors over the two input halves, so the signed Hadamard bound is unchanged. The number of tested moments is at most \((1+5(N+M))^k\). Repair on the mixed group, then use the dyadic residue channel; the raw bits already have a two-symbol uniform reference. Decoding under the uniform reference adds at most two levels as before.

## A systematic binary component that keeps both ranks

Let \(Q=2^r\) be the next power of two at least \(16N^2\) and \(D=\lceil\log_2 N\rceil\). Take all \(Q\) points of \(\mathbb F_{2^r}\) as column labels. The initial binary rows are the coordinate readings of the Vandermonde vector

\[
(1,a,\ldots,a^{k-1})
\]

in a fixed binary basis of that field. Every set of at most \(k\) columns is independent over \(\mathbb F_2\), by Vandermonde independence over the extension field.

View each row as a Boolean function of the \(r\) bits of \(a\). For every \(j<k\), the coordinate readings of \(a^j\) have Boolean polynomial degree at most the number of nonzero binary digits of \(j\). Each Frobenius power is linear on the coordinate bits and the binary expansion of \(j\) writes \(a^j\) as a product of those powers. Thus these rows have degree at most \(D\). Extend their span to rank \(N\) using rows of degree at most \(D\). One may use the monomials on the first \(D\) coordinate bits, whose span has dimension \(2^D\ge N\). The extension by Gaussian elimination is possible because \(kr<N\).

Every nonzero row combination in the extended matrix has weight at least \(Q/2^D>N\). In fact take a highest-degree monomial with coefficient one in that degree-\(D\) function. Under every assignment outside the variables of this monomial, that coefficient remains one, so the restricted Boolean polynomial has at least one nonzero value. This gives the stated weight by counting the restrictions. As a result deleting any \(N\) columns preserves full row rank.

Choose \(N\) independent columns of the extended matrix and send them to \(I_N\) by a row basis change. Make them the raw-bit ports. The remaining \(M=Q-N\) columns define \(A_2\), and both the augmented and dictionary matrices now have rank \(N\). The augmented matrix retains its independence up to \(k\) columns. On the remaining \(M\) ports construct the same ternary matrix \(A_3\) as in the main proof. Combining the two parts by CRT specifies the modular dictionary and leaves the raw-bit ports unchanged. Taking \(k\) to be a sufficiently small fixed multiple of \(N/\log N\) meets the weighted moment bound even with the added symbols. The procedure and a check of the supplied finite-field and inner-code data have polynomial cost in the dictionary description size.

The resulting lower bound applies to both fixed-output queries of the sparse pinned inner-product verifier even when the upper circuit takes its ordinary pin bits directly in addition to the modular ports. This is an exact lower bound on the stated circuit model for the same width-three verifier and the same fixed address as in the main proof.
