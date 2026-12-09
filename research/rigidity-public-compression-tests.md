# Polynomial tests for two-sided public compression

Let \(U\) be an \(n\)-by-\(a\) binary matrix, let \(V\) be a \(b\)-by-\(n\) binary matrix, and write \(r=a+b\). Fix the public space
\[
{\cal C}(U,V)=\{UX+YV\}.
\]
The input matrix is either arbitrary uniform binary \(A\), or \(A=L+E\) for \(L\in{\cal C}(U,V)\). The public factors are an input to the test. For uniform acceptance they are fixed independently of \(A\). For soundness on corrupted inputs they can be arbitrary. Because the tests use linear projections or parities annihilating \({\cal C}(U,V)\), they can also be applied to its public tensor syndrome. [Compression and syndrome equivalence](rigidity-compression-code.md)

Two regimes admit deterministic polynomial-time tests.

1. For balanced \(a=\lfloor r/2\rfloor,b=\lceil r/2\rceil\) and \(\log_2 n\le r\le n/8\), the test rejects every \(A\) with an error of weight at most \(n^2/(2r)\) from this public space and accepts uniform \(A\) with probability \(1-o(1)\). This covers both Desk threshold roundings at \(t=1\).
2. For any fixed \(C\) and \(r\le C\log_2 n\,\log_2\log_2 n\), the parity test distinguishes independent Bernoulli noise of any rate \(\eta\le1/4\) from uniform with error \(o(1)\). The degree of its polynomial running time depends on \(C\). At smaller budgets the same parity sets give a certificate against arbitrary errors.

## Enumeration of three-wise rectangle samples

Choose a binary extension field of size \(q\) with \(n\le q<2n\), label the coordinates by distinct field points and choose \(p=\lfloor qr/n\rfloor/q\). For each random degree-at-most-two field polynomial, include a coordinate when its value in a fixed binary representation is less than \(qp\). The inclusion indicators are exactly three-wise independent Bernoulli-\(p\). Use independent polynomials for row and column sampling. Enumerating all \(q^6\) pairs of seeds in deterministic polynomial time supplies the test family. Field operations use a degree-\(\log_2 q\) irreducible polynomial, obtainable within polynomial time in \(n\) by enumeration if needed.

For each sampled rectangle \(I\times J\) with both sizes at least \(49r/50\), choose full-row-rank matrices \(P_I,Q_J\) with \(|I|-a\), \(|J|-b\) rows respectively, satisfying \(P_IU[I,:]=0\) and \(V[:,J]Q_J^{\mathsf T}=0\). These dimensions are possible even if the restricted public factors lose rank. Reject if any of these projected blocks \(P_I A[I,J]Q_J^{\mathsf T}\) has rank at most \(\lfloor23r/50\rfloor\).

Fix an error matrix \(E\) of weight at most \(n^2/(2r)\), and let \(d_i\) be the error degree of row \(i\). Three-term Bonferroni bounds the probability \(v_i\) that the sampled columns miss its support. Writing \(\lambda_i=p d_i\) gives
\[
\begin{aligned}
v_i &\ge 1-d_i p+\binom{d_i}{2}p^2-\binom{d_i}{3}p^3\\
&\ge 1-\lambda_i+\tfrac12\lambda_i^2-\tfrac16\lambda_i^3
           -(p/2+p^2/3)\lambda_i.
\end{aligned}
\]
The cubic minus \(11/12-5\lambda_i/8\) equals \((\lambda_i-1/2)^2(2-\lambda_i)/6\). Thus for \(\lambda_i\le2\) the cubic is at least that affine lower bound. For \(\lambda_i>2\), use \(v_i\ge0\) and the negativity of the affine bound. Averaging yields
\[
\frac1n\sum_i v_i\ge
\frac{11}{12}-
\left(\frac58+\frac p2+\frac{p^2}3\right)\frac{p\operatorname{wt}(E)}{n}
\ge\frac{73}{128},
\]
since \(p\le1/8\) and \(p\operatorname{wt}(E)/n\le1/2\).

Let \(X\) count the sampled rows with some sampled error. The row sample is independent of the column sample, so \(\mathbb EX\le 55r/128\). Markov's inequality bounds \(\Pr[X>9r/20]\) by \(275/288\). Each sample size has mean at least \(r-1\), variance at most \(r\) and probability \(O(1/r)\) of being less than \(49r/50\). For sufficiently large \(r\), some seed pair therefore has both adequate sizes and \(X\le9r/20\). On this rectangle the signal \(L\) vanishes under projection, and the projected rank of the error is at most \(X\). That seed pair witnesses rejection.

For uniform \(A\), each projected matrix on an adequate sampled block is uniform, because the two full-row-rank projections together give a surjective linear map. Both dimensions are at least \(0.48r-1\). For a uniform square \(m\)-by-\(m\) binary matrix, the probability of a kernel of dimension at least \(h\) is bounded by \(4\cdot2^{-h^2}\). There are at most \(4\cdot2^{h(m-h)}\) candidate \(h\)-subspaces, each with containment probability \(2^{-hm}\). Apply this to a square subblock of the projection. The failure probability is \(2^{-\Omega(r^2)}\) per seed pair, so polynomial enumeration preserves large acceptance at \(r\ge\log_2 n\). The [Lean audit](PublicCompressionBounds.lean) checks the pointwise Bonferroni polynomial and the two affine bounds. The expectation and uniform-rank arguments above are mathematical proofs.

## Disjoint low-weight parities above logarithmic rank

Fix \(C\ge1\) and \(L_0=\lfloor\log_2 n\rfloor\). Choose a fixed integer \(h\) sufficiently large that
\[
\alpha=\frac{3C\log_2(4h)}h<\tfrac12.
\]
Use a block of up to \(k=\lfloor hL_0/2\rfloor\) coordinates per elimination stage. Start with the list of rows of \(U\), one disjoint singleton support per label. At a stage with \(m\) labels still available, look for two distinct \(h\)-subsets of labels with the same sum in the current block. As long as at least \(m/2\) labels of this stage remain, such subsets exist when \(\binom{\lceil m/2\rceil}h>2^k\). Their nonempty symmetric difference has at most \(2h\) members and zero sum in this block. Output that combination and remove its members. Each output's original support is the disjoint union of those members' old supports. Repeat until at least half of the stage's labels have been removed. This produces at least \(m/(4h)\) labels, each with zero in the current and previously cleared blocks. Enumeration of the \(h\)-subsets each time costs polynomial time for fixed \(h\). Apply the same procedure to the columns of \(V\). This is block elimination by disjoint sums, as in the parity-with-noise method of Blum, Kalai and Wasserman. Here subset collisions give a larger clearing block in exchange for a higher fixed polynomial exponent. [Block elimination for parity with noise](https://arxiv.org/abs/cs/0010022)

There are at most \(s=\lceil a/k\rceil+\lceil b/k\rceil\) stages across the two sides. For \(r\le C L_0\log_2 L_0\) and large \(n\), \(s\le 3C\log_2 L_0/h+2\). In particular each stage has \(m\ge n/(4h)^s\ge n^{3/4}\), and the subset inequality holds for fixed \(h\). At the end there are disjoint nonempty row checks in \(\ker U^{\mathsf T}\) and disjoint nonempty column checks in \(\ker V\). Their Cartesian products are disjoint rectangles and all annihilate \({\cal C}(U,V)\). There are
\[
M\ge n^2/(4h)^s\ \ge\ n^2/((4h)^2 L_0^\alpha)
\]
rectangles, each of weight at most \((2h)^s=O(L_0^\alpha)\).

Take the sign of the parity of \(A\) on each rectangle. Under uniform input these signs are independent and unbiased. Under Bernoulli noise they are independent with means \((1-2\eta)^w\) for their respective weights \(w\). Each mean is at least \(2^{-O(L_0^\alpha)}=n^{-o(1)}\) for \(\eta\le1/4\). Comparing their mean to a dyadic threshold of order \(n^{-1/4}\) distinguishes with error \(\exp(-n^{3/2-o(1)})\) by Hoeffding's inequality. This includes all admissible Desk noise rates at these ranks, as \(D_{r,t}(n)/n^2\le1/4\).

For arbitrary errors of weight at most \(D\), at most \(D\) of the disjoint rectangles can have negative sign. Whenever the computed \(M\) satisfies \(4D\le M\), accepting only if the mean is strictly below \(1/2\) certifies distance greater than \(D\) from the given compression and accepts uniform inputs with probability \(1-\exp(-\Omega(M))\). In particular this covers \(t\) up to a sufficiently small constant times \(r/L_0^\alpha\) at the Desk bound.

## Exact-budget noise and a separation between statistics

The distinction by many parities also applies when the error matrix is the parity sum of \(L\le D\) independently sampled uniform cell flips. Such an error deterministically has Hamming weight at most \(D\). A mask of weight \(w\) now has mean \((1-2w/n^2)^L\), which is at least \(\exp(-4Lw/n^2)\) for the small masks above and sufficiently large \(n\). For two disjoint masks of weights \(w_1,w_2\), the joint sign expectation is \((1-2(w_1+w_2)/n^2)^L\). Its base is nonnegative and at most \((1-2w_1/n^2)(1-2w_2/n^2)\). Therefore the signs have nonpositive pairwise covariance. The variance of their sum is at most \(M\), so Chebyshev gives vanishing error in the same rank range.

For example, take \(r=\lfloor\log_2 n\,\log_2\log_2 n\rfloor\) and \(t=\lfloor(\log_2 n)/4\rfloor\). These parameters are admissible for large \(n\), and either Desk rounding gives \(D=\Theta(n^2t/r)\). With an even number of uniform flips \(L=2\lfloor D/2\rfloor\), the public-factor distribution lies within the budget for every seed. Its rank after projection on any fixed rectangle, including the whole matrix, jointly with the full public input, is \(o(1)\)-close to the corresponding rank on a uniform matrix by the [large-block rank comparison](rigidity-noise-large-block.md). The deterministic parity algorithm above nevertheless distinguishes with probability tending to one. It selects many small masks from the public factors and uses their signs, whereas the rank comparison applies to one fixed rectangular quotient as an aggregate statistic.

## An explicit family of checks with short disjoint words

There is a larger parameter range for a structured public choice from the BCH construction in the [compression-code note](rigidity-compression-code.md). Let \(n=2^m-1\), with coordinates indexed by the nonzero elements of \(\mathbb F_{2^m}\). On the row side put \(j=\lfloor a/m\rfloor\). Include the binary components of the checks with odd exponents \(1,3,\ldots,2j-1\). Choose an additive subspace of dimension \(k=\lceil\log_2(2j+2)\rceil\). Every coset except the one containing zero is a word in the check kernel. Indeed the sum of \(x^e\) on a \(k\)-dimensional affine subspace is zero for \(0\le e\le2^k-2\). Parameterize its points by \(k\) Boolean variables over the field. In characteristic two, \(x^e\) is then a product of at most the binary digit sum of \(e\) affine-linear functions, so has degree less than \(k\). Summing over all Boolean parameters annihilates each monomial. The omitted coset contains the coordinate absent from the shortened BCH construction.

The cosets are disjoint and have size less than \(4j+4\). If extra checks are needed to attain exact rank \(a\), extend the checks within the annihilator of these coset words. That annihilator has dimension \(n-O(n/2^k)\ge n/2\), and the BCH lower bound on kernel distance remains valid. Apply the same construction on the column side. Now the disjoint rectangle weights are at most \(16(a/m+1)(b/m+1)\).

Suppose \(m\le r\), \(rt\le c m^3\) for a sufficiently small absolute constant \(c>0\), and \(\eta\le D_{r,t}(n)/n^2\). This includes \(r\) up to a small constant times \(m^2\) throughout the admissible \(t\) range on this subsequence. The parity means are at least \(\exp(-128rt/m^2)\), since \(\eta\le1/4\) and \(\log(1-2\eta)\ge-4\eta\). For example \(c\le(\ln2)/1024\) makes the means at least \((n+1)^{-1/8}\). There are \(n^2/\operatorname{polylog}n\) disjoint rectangles in this range, so the same dyadic mean comparison gives polynomial-time distinction with vanishing error. The extension here uses the particular structured public checks, which make low-weight words directly available at ranks beyond the general collision bound.
