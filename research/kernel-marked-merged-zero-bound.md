# An exponential AND bound with linearly many binary constraints

Let \(P:\{0,1\}^n\to\mathbb F_2\) and \(Q:\{0,1\}^n\to\mathbb F_3\) be such that
\[
 \bigl(P(x),Q(x)\bigr)=\bigl(P(0),Q(0)\bigr)\quad\Longrightarrow\quad x=0.
\]
Suppose \(H(x)=1+P(x)+P(0)\), viewed over \(\mathbb F_4\), is a sum of \(a\) ternary atoms \(\omega^{u\cdot x}\). Suppose there is a binary linear subspace \(V\subseteq\mathbb F_2^n\) of codimension \(r\) on which \(Q\) agrees with a polynomial over \(\mathbb F_3\) of degree at most \(d\), in the original bits. Here \(d\ge0\), \(D=2d+1\le n\) and \(b=\lfloor n/D\rfloor\). Then
\[
 a^{\,2^{D-1}}\Pr\{\operatorname{Bin}(b,1/3)\le r\}\ \ge\ 1.
\]
For fixed \(d\) and \(\epsilon>0\), the condition \(r\le(1/(3D)-\epsilon)n\) gives \(a=2^{\Omega_{d,\epsilon}(n)}\). The bound charges the number of independent binary constraints on the original bits. It requires no degree bound for \(Q\) away from \(V\).

## Applying the merged-cube argument without changing coordinates

Put \(G=H[\,x\in V\,]\). A merged \(D\)-cube through zero is obtained by taking \(D\) disjoint nonempty coordinate blocks and letting each block be entirely zero or entirely one, with the other bits zero. Every such cube has a nonzero zero of \(G\). If a block indicator is outside \(V\), use it. Otherwise the whole cube lies in \(V\). After identifying the bits of each block, the polynomial for \(Q|_V\) still has degree at most \(d\) in the new Boolean variables \(z\). Subtract its value at zero and substitute \(z_i=y_i^2\). The polynomial over \(\mathbb F_3\) now has degree at most \(2d<D\). Chevalley–Warning gives another zero besides the origin, so some nonzero Boolean block choice has \(Q(x)=Q(0)\). The assumed uniqueness of the pair gives \(H(x)=0\). [Wittcop, Lemma 2.3 and Theorem 3.1](https://www.academia.edu/181370153/Composite_Top_Prime_Bottom_AND_in_Depth_Two_MOD_6_Circuits)

The proof of [the marked-atom probe bound](joint-atom-rank-frontier.md) shows that any sum of at most \(c\) ternary atoms times an indicator of a binary kernel of rank at most \(r\), if nonzero only at zero on a \(b\)-bit cube, satisfies
\[
 c\,\Pr\{\operatorname{Bin}(b,1/3)\le r\}\ \ge\ 1.
\]
Indeed the kernel indicator has degree at most \(r\), so each original atom contributes only to probes with at most \(r\) matches to its frequency.

Partition off \(D-1\) disjoint chunks of \(b\) bits, leaving at least \(b\) bits. Assume for contradiction that \(a^{2^{D-1}}\Pr\{\operatorname{Bin}(b,1/3)\le r\}<1\). Restrict \(G\) to the first chunk with the other bits zero. It is nonzero at the origin. If it had singleton support, the marked probe bound would contradict the assumption. Choose a nonzero point \(z\) on the chunk with \(G(z)\ne0\), and define on the remaining bits
\[
 G'(y)=G(0,y)\,G(z,y).
\]
The zero condition goes from merged \(D\)-cubes to merged \((D-1)\)-cubes, by adding the support of \(z\) as a block to any cube on the remaining bits. Furthermore \(z\in V\), so the kernel indicator is unchanged when translating by \(z\). The product \(G'\) therefore has a single copy of the indicator of \(V\) restricted to the remaining coordinates, whose rank is at most \(r\). Its other factor has at most \(a^2\) atoms, because atoms are closed under products and restrictions to constants.

Repeat over the \(D-1\) chunks. The current product always has a nonzero value at the origin. Its atom count is at most \(a^{2^j}\) after \(j\) steps, and its single kernel indicator still has rank at most \(r\). On the last remaining coordinates it has a nonzero zero on every merged \(1\)-cube, so it has singleton support. Restricting again to \(b\) coordinates gives the contradiction. For the asymptotic estimate, \(\operatorname{Bin}(b,1/3)\) has mean \(n/(3D)+O(1)\), so a gap of \(\epsilon n\) gives an exponentially small lower tail.

One cannot lower the cube dimension used for a general quadratic residue from five to four by the same Chevalley–Warning step. On four Boolean variables the polynomial
\[
 (z_1+z_2-z_1z_2)+(z_3+z_4-z_3z_4)
\]
over \(\mathbb F_3\) is zero only at the origin. Each summand lifts one Boolean OR, and the total integer sum is between zero and two.

## Two circuit consequences

For an arbitrary top acceptance set modulo six, a circuit that accepts only the origin has the displayed uniqueness of its preactivation residues at zero.

- **A mixture of MOD₂ and MOD₃ bottom gates.** Suppose there are \(h\) generalized MOD₂ gates and \(g\) generalized MOD₃ gates. The ternary preactivation is the sum of a degree-two polynomial from the MOD₃ gates and a constant plus at most \(h\) Walsh terms from the parity gates. Use the [zero-sum groups](affine-freezing-threshold.md#which-flats-can-make-the-sum-constant) on the nonconstant Walsh terms, equating the rows within each group and forcing the remainder's rows to zero. This gives \(V\) of codimension at most \(h-\lfloor h/3\rfloor\) on which the Walsh sum is constant. The binary preactivation is an affine linear function from the MOD₂ gates plus at most \(2g\) nonconstant ternary atoms. Each raw bit in the affine function costs one nonconstant ternary atom with the constant shared. Thus \(a\le 2g+n+1\). If \(h\le (1/10-\epsilon)n\), then \(Q|_V\) is quadratic and \(g=2^{\Omega_\epsilon(n)}\). Wittcop's Theorem 1.4(ii) treats this model for \(h=O(\sqrt n)\) with a stretched exponential bound. The kernel marker and its invariance under the selected translations give a linear range for \(h\).
- **Generalized MOD₆ bottom gates with a rank bound.** Write each bottom gate as a Boolean function of one binary and one ternary affine form by Chinese remaindering. Let \(r\) be the rank over \(\mathbb F_2\) of the binary normals of those gates with nonzero top weight modulo three. Their values on \(V\), the common kernel of these normals, are the binary values at the origin. The ternary preactivation on \(V\) then agrees with a degree-two polynomial over \(\mathbb F_3\), since a function of one trit has degree at most two. The [channel normal form](coprime-channel-normal-form.md) bounds the number of ternary atoms for \(H\) by \(O((n+1)(s+1))\) for \(s\) bottom gates. If \(r\le(1/15-\epsilon)n\), the theorem forces \(s=2^{\Omega_\epsilon(n)}\). The binary normals can be dense, and the ranks of the ternary normals are unrestricted.

Lean verifies that taking a translated product inside the kernel preserves one copy of its marker and reduces the merged-cube zero condition by one block. This uses only the standard axioms. The quantitative iteration, Chevalley–Warning application and circuit transfers are written proofs. [Lean](KernelMarkedMergedCube.lean) · [Axiom audit](kernel-marked-merged-cube-audit.log)

