# Zero-sum frequency groups and the limits of affine freezing

Let \(A(x)=\sum_{i=1}^{s}c_i\omega^{u_i\cdot x}\) over \(\mathbb F_4\), with \(u_i\in\mathbb F_3^n\) and \(\omega\) of order three. Let \(B(x)=\sum_{j=1}^{m}b_j(-1)^{v_j\cdot x}\) over \(\mathbb F_3\), with \(v_j\in\mathbb F_2^n\). Both sums are evaluated on \(x\in\{0,1\}^n\). Discard zero coefficients. Suppose \(A(0)\ne0\) and \(B(0)\ne0\), and their supports meet only at zero. The following bounds apply without symmetry or a degree bound.

- If \(m\le(1/2-\epsilon)n\), then \(s=2^{\Omega_\epsilon(n)}\). If the counts of the \(+1\) and \(-1\) coefficients of \(B\) differ by \(o(n)\), the same conclusion holds for \(m\le(2/3-\epsilon)n\).
- If \(s\le(1/2-\epsilon)n\), then \(m=2^{\Omega_\epsilon(n)}\).
- In both bounds the term-count hypothesis can be replaced by a rank test on explicit equations derived from coefficient cancellations. That rank may be small even if the affine span of the frequencies has dimension \(n\).

For a uniformly random list of \(m\) binary linear forms, the specific sum \(Q(x)=\sum_{j=1}^m v_j\cdot x\bmod3\), lifting each parity from a bit, has a sharp change in the dimension of constant flats at \(m/n=3/2\) for flats through zero and at \(m/n=2\) for arbitrary affine flats. These are thresholds for this random family and a restriction mechanism.

## Certified equations from cancelling coefficients

Group some of the terms of \(B\) into disjoint sets whose coefficients sum to zero in \(\mathbb F_3\). For each group with representative \(j_0\), impose the binary linear equations \((v_j-v_{j_0})\cdot x=0\) for the other members \(j\). Equalize the frequencies of all remaining terms by the same rule, using one representative for the remainder. The remainder has coefficient sum \(B(0)\ne0\), so it is nonempty. On the common kernel of the equations the groups disappear and \(B\) is one sign character times \(B(0)\), so it is everywhere nonzero there. Denote the rank of these equations by \(\rho_2\).

To construct the groups, match opposite coefficients first and then take same-sign triples. If \(p,q\) are the counts of the two coefficient values, this produces
\[
 g=\min(p,q)+\left\lfloor |p-q|/3\right\rfloor
 \quad\text{groups},\qquad
 \rho_2\le m-g-1.
\]
There are \(m-g-1\) equations because the groups and the remainder partition the list into \(g+1\) parts. In particular, \(g\ge\lfloor m/3\rfloor\). Rank can be much smaller than the equation count.

The construction for \(A\) uses the additive group of \(\mathbb F_4\). Pair equal coefficients. The unpaired coefficients are distinct and there are at most three. Since any three distinct nonzero coefficients sum to zero and \(A(0)\ne0\), exactly one or two coefficients are left. Equalize the ternary frequencies within each pair and among the unpaired terms. There are at most \(\lfloor s/2\rfloor\) ternary linear equations, of some rank \(\rho_3\). On their kernel, intersected with the original Boolean cube, \(A\) equals \(A(0)\) times one ternary atom.

Apply the [marked-atom probe bound](joint-atom-rank-frontier.md) to these kernels. More explicitly, multiply \(A\) by the indicator of the binary kernel. This indicator has multilinear degree at most \(\rho_2\) over \(\mathbb F_4\), by testing a basis of equations. The product is a nonzero multiple of the singleton indicator. In the probe transform, each of the \(s\) original atoms contributes only at probes with at most \(\rho_2\) matching coordinates. In the other direction, multiply \(B\) by the indicator of the ternary kernel. Testing a basis uses degree at most \(2\rho_3\) over \(\mathbb F_3\) and gives the same singleton argument with sign atoms. Thus
\[
 s\,\Pr[\operatorname{Bin}(n,1/3)\le\rho_2]\ \ge\ 1,\qquad
 m\,\Pr[\operatorname{Bin}(n,1/2)\le2\rho_3]\ \ge\ 1.
\]
The [local column-rank refinement](joint-atom-rank-frontier.md#local-rank-improves-the-binomial-tails) also applies to these equation matrices. Substitution of the equation counts gives the stated exponential tradeoffs. For example, a gap of \(\epsilon n\) from \(m=n/2\) gives \(\rho_2\le (1/3-2\epsilon/3)n+O(1)\).

For an example at full frequency rank, let \(\{w,v_1,\ldots,v_{n-1}\}\) be any binary basis and put
\[
 B(x)=1+\sum_{i=1}^{n-1}\bigl(\chi_{v_i}(x)-\chi_{v_i+w}(x)\bigr).
\]
The frequencies are distinct and have affine span of dimension \(n\). Each displayed pair cancels when \(w\cdot x=0\), so \(\rho_2\le1\) and any isolating \(A\) has \(s\ge(3/2)^n/(1+n/2)\). The basis can be dense. This shows why the rank of the equality constraints can be more informative than the rank of the original frequencies.

For comparison, the Walsh Hamming-ball proof of [Wittcop, Theorem 1.4(i)](https://www.academia.edu/181370153/Composite_Top_Prime_Bottom_AND_in_Depth_Two_MOD_6_Circuits) gives the threshold \(s<(1/4-\epsilon)n\) for this separated model. Choose an \(\mathbb F_2\)-linear map \(\ell:\mathbb F_4\to\mathbb F_2\) with \(\ell(A(0))=1\). Each bit \(\ell(c_i\omega^{u_i\cdot x})\) has degree at most two over \(\mathbb F_3\), by interpolating a function of one trit. The parity \(\ell(A)\) then has degree at most \(2s\) over \(\mathbb F_3\). Its product with \(B^2\) is the singleton indicator, whose Walsh expansion has all \(2^n\) coefficients. Each frequency of \(B^2\) contributes to a Hamming ball of radius \(2s\), giving \(2^n\le(1+\binom m2)\sum_{j\le2s}\binom nj\). The cancellation proof uses equations and the tensor probe in place of that degree count.

## Which flats can make the sum constant?

Write \(\chi_v(x)=(-1)^{v\cdot x}\). For any \(B=\sum_j b_j\chi_{v_j}\), on a binary linear subspace \(V\) the restricted characters with distinct frequencies in the dual of \(V\) are independent over \(\mathbb F_3\). Thus \(B|_V\) is constant if and only if, in each nonzero restricted frequency class, the coefficients sum to zero. This characterizes the minimum codimension of a constant subspace exactly. Partition terms into disjoint zero-sum pairs or triples and a remainder, equalize the frequencies in each group, and force the remainder's frequencies to zero. Minimize the rank of the resulting equation matrix. Every such system makes \(B\) constant on its kernel. Conversely, given a constant subspace, partition every nonzero frequency class into cancelling pairs and triples and leave the zero class in the remainder. The equations vanish on the given subspace, so their rank is at most its codimension. The minimum then equals the minimum codimension. To characterize subspaces on which \(B\) is everywhere nonzero, apply this statement to \(B^2\) when \(B(0)\ne0\).

Now let \(Q(x)=\sum_{j=1}^m (v_j\cdot x)\bmod3\), with each bit lifted to \(\mathbb F_3\). It is an affine rescaling of the sign sum with all coefficients one. Every list of \(m\) rows admits a constant linear subspace of dimension at least \(\max(0,n-m+\lfloor m/3\rfloor)\). Group the rows in triples, equalize the three rows in each triple, and force the remaining rows to zero. The number of equations is \(m-\lfloor m/3\rfloor\). On any constant linear subspace, conversely, each nonzero restricted frequency occurs a multiple of three times. On a translated affine flat, individual row signs can change. Every nonzero restricted frequency must still have multiplicity at least two if the sum is constant.

## Random rows attain both thresholds

Choose the \(v_j\) independently and uniformly from \(\mathbb F_2^n\), allowing repetitions. For any fixed \(d\)-dimensional linear subspace \(V\), the restricted rows are independent uniform elements of \(\mathbb F_2^d\) in a fixed basis of the dual. The probability that they include at most \(r\) distinct nonzero rows is at most \((r+1)^m 2^{-d(m-r)}\). Choose a padded ordered list of \(r\) possible nonzero rows and then assign each row to one of those \(r\) positions or zero.

There are at most \(4\cdot 2^{d(n-d)}\) choices of \(V\), by the Gaussian binomial coefficient. The resulting bounds for any constant flat of dimension at least \(d\) are
\[
 4(r+1)^m 2^{-d(d+m-n-r)},\qquad
 r=
 \begin{cases}
 \lfloor m/3\rfloor&\text{for linear flats through zero},\\
 \lfloor m/2\rfloor&\text{for arbitrary affine flats}.
 \end{cases}
\]
A larger flat contains a \(d\)-flat, and for the affine case the necessary multiplicity condition depends on \(V\) alone, so no factor for translations is needed. For \(m=\Theta(n)\), this implies an \(O_\epsilon(\log n)\) upper bound on the maximum dimension with probability tending to one if \(m\ge(3/2+\epsilon)n\) in the first case or \(m\ge(2+\epsilon)n\) in the second. At the threshold itself, the same count gives an \(O(\sqrt{n\log n})\) upper bound.

For the affine lower bound, leave two rows unpaired if \(m\) is even and three if \(m\) is odd, assuming \(m\ge2\). In each of the other disjoint pairs impose opposite parity values, and prescribe the unpaired parity values individually. Every pair contributes one to \(Q\). The unpaired values can be chosen to give any of the three target residues. The normals of the constraints are independent uniform vectors before checking their rank, since they are sums of independent rows on disjoint pairs and the unused single rows. If there are \(k\le m/2+3/2\) constraints, their rank is \(k\) with probability at least \(1-2^{k-n}\). In that event all right-hand sides are possible, and each residue fibre contains an affine flat of dimension \(n-k\).

Consequently if \(m/n\to\alpha>0\), the maximum dimensions divided by \(n\) converge in probability to \(\max(0,1-2\alpha/3)\) for constant flats through zero and to \(\max(0,1-\alpha/2)\) for arbitrary constant flats of each prescribed residue. Below each threshold the corresponding upper bound follows from the same counting estimate and matches the lower bound within \(O_\epsilon(\log n)\) when \(m/n\) stays a fixed distance from the threshold. Above the affine threshold each residue still occurs with probability tending to one: the values on the \(n\) standard basis vectors are independent, and for \(m\ge2\) each has every residue with probability at least \(1/4\). For \(3/2<\alpha<2\), the zero fibre has affine flats of linear dimension while all its linear flats through the origin have dimension \(O_\alpha(\log n)\) with high probability.

These are written proofs using the project's existing Lean-checked marked-probe bound. The probabilistic counting estimates and zero-sum grouping applications are the new steps. An arbitrary affine parametrization can change ternary-atom sparsity, so a large flat through zero alone does not yield a sparse-atom lower bound via reparametrization. The kernel-indicator argument keeps the original coordinates.

