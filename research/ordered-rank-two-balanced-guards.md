# Rank-two clocks with balanced guard codes

Fix \(c\ge2\) and put \(\beta=(c-1)/2\). On every \(m\times B\) Boolean table with \(B\ge c+1\), there is a clock using two saturated unit shifts, one start, a fixed probe and a forbidden terminal top. The full product has rank exactly two on every table and the probe in every coherent cut gives the presence of an empty row, with either specified polarity. Each letter uses at most \(B-c\) raw reads from one predetermined row. The horizon \(T\) and largest state \(N\) satisfy
\[
 \log_2(T+2)=O_c\!\left(\log_2(m+1)+\frac{mB^{\beta}}{2^B}\right),
 \qquad \log_2(N+1)=O_c(\log_2(m+1)).
\]
The deterministic decoder runs in time polynomial in \(B\) and the address length for fixed \(c\). The guard catalog is implicit. At \(B=\lceil\log_2(m+1)\rceil\) the horizon is polynomial with three unread bits. With two unread bits the polynomial regime extends to \(B=\log_2 m-\tfrac12\log_2\log_2(m+2)+O(1)\). The previous [fixed-missing construction](ordered-rank-two-fixed-missing-reads.md) has \(B^{c-1}\) in the numerator.

For \(c=2\), [weighted guards](ordered-rank-two-weighted-guards.md) improve the numerator from \(\sqrt B\) to \(\log(B+1)\). The lower bound for arbitrary nonnegative weighted row penalties is within a factor \(O(\log\log B)\) in the catalog exponent.

The clock alphabet and state set are public. The \(mB\) independently variable input bits are the raw cells, and the additional address has \(\lceil\log_2(T+1)\rceil\) bits. Runtime here counts random-access bit reads and the computation on those bits and the address. A circuit over all raw cells can implement each random-access read by a multiplexer, with an additional \(O(mB)\) gates per read for a bounded-fan-in basis.

## A balanced list of syndromes

On \(b\) active columns, first build a public list \(v_j\) of \(Q\) vectors in a finite binary vector space \(H\) and a nonzero \(g\in H\). The list includes zero. No sum of at most \(c-1\) list elements equals \(g\), even with repetitions. The list size \(Q\) is a power of four. For each nonzero linear functional \(z\), let \(k_z=|\{j:z(v_j)=1\}|\). We require
\[
 |H|=O_c(b^{\beta}),\qquad |k_z/Q-1/2|=O_c(b^{-1/2}).               \tag{1}
\]
The bias bound ensures the list spans \(H\) for sufficiently large \(b\). A correction to its full sum then uses at most \(\log_2|H|\) list elements found by binary Gaussian elimination.

For \(c=2\), take \(Q\) a power of four in \((\sqrt b/4,\sqrt b]\) and let \(|H|=Q\). Index all vectors of \(H\), replacing the entry at \(g\) by zero. The full sum is \(g\) and the bias in (1) is at most \(1/Q\).

For odd \(c\ge3\), put \(a=(c-1)/2\) and use \(H=\mathbb F_q^a\times\mathbb F_2\) with \(Q=q\), a power of four comparable to a sufficiently small fixed multiple of \(b\). Take
\[
 v(u)=(u,u^3,\ldots,u^{2a-1},\operatorname{Tr}(u^{2a+1})+[u=1]),
 \qquad g=(0,\ldots,0,1),
\]
where \(\operatorname{Tr}\) is the absolute trace and the last coordinate is added in \(\mathbb F_2\). For \(q-1>2a+1\), the power sums on the full field vanish, so the list sums to \(g\). To rule out a short sum, cancel repeats in pairs and discard zero. If a nonempty set \(S\) of at most \(2a\) distinct nonzero elements has all odd sums through \(2a-1\) zero, Frobenius gives \(\sum_{u\in S}u^j=0\) for every \(1\le j\le |S|\). For \(u_0\in S\), the polynomial \(X\prod_{u\in S\setminus\{u_0\}}(X-u)\) has zero constant term and degree at most \(|S|\). Its sum over \(S\) would be zero by these moments, although its only nonzero value on \(S\) is at \(u_0\). Thus a short sum with zero first \(a\) coordinates has zero last coordinate, since \(v(0)=0\). For (1), before the one-point change every nontrivial character of the list is the additive trace character of a nonzero polynomial of odd degree at most \(2a+1\). The Weil bound gives \(|q-2k_z|\le 2a\sqrt q+2\) including that change. [Lean certificate](OddPowerMomentGuard.lean) · [Additive character sum bound, equation (1)](https://www.math.uci.edu/~dwan/IndexChar.pdf#page=1)

For even \(c\ge4\), put \(k=c-1\), set \(H=\mathbb F_q^k\), and let \(Q=q^2\) be a power of four comparable to the same small multiple of \(b\). Define
\[
 S=\{t(1,u,\ldots,u^{k-1}): u\in\mathbb F_q^*,\ t\in\mathbb F_q,
                              \ \operatorname{Tr}(u^k t)=1\}.
\]
Each direction \(u\) contributes \(q/2\) distinct nonzero vectors. No odd sum of at most \(k\) entries from \(S\) can vanish. Group its summands by direction. The Vandermonde system on those distinct directions makes each group sum of the scalars \(t\) zero. Taking \(\operatorname{Tr}(u^k\,\cdot\,)\) shows each group has even cardinality. Take \(g\in S\). In \(S+g\), a sum of \(j\le k\) entries equal to \(g\) yields an odd zero sum of entries from \(S\): use the \(j\) entries if \(j\) is odd and append \(g\) if \(j\) is even. In the even case \(j+1\le k\).

A nonzero character of \(H\) on the summands for direction \(u\) is \((-1)^{\operatorname{Tr}(t f(u))}\) for a nonzero polynomial \(f\) of degree at most \(k-1\). Its sum over the affine hyperplane of scalars is zero unless \(f(u)=0\) or \(f(u)=u^k\), with magnitudes \(q/2\) in those two cases. The number of exceptional directions is at most \(2k-1\) by the root bound. Translation preserves the magnitude of the character sum. List every vector of \(S+g\) twice and pad by \(q\) zero entries to reach length \(Q=q^2\). The normalized bias is \(O_c(1/q)\), and \(|H|=q^k=O_c(b^{\beta})\). Here the full list sums to zero, so use the fixed correction specified above. Inverting \(u\) and rescaling \(t\) puts the unshifted list in the form \(t'(v,v^2,\ldots,v^k)\) with \(\operatorname{Tr}(t')=1\), the higher-odd-girth version of Kopparty's trace construction. [Kopparty, §2](https://sites.math.rutgers.edu/~sk1233/courses/graphtheory-F11/cayley.pdf#page=2) · [Alon–Kahale, Proposition 5.6 and discussion](https://web.math.princeton.edu/~nalon/PDFS/indep7.pdf)

## Length-\(b\) lists with spread-out words

We build a randomized length-\(b\) list \(G\) with sum \(g\), described by \(O_c(b)\) bits. For each nonzero functional \(z\), read its evaluations \(z(G_i)\) as one binary word. After the permutation below, for each prescribed \(x\in\{0,1\}^b\),
\[
 \Pr[x=(z(G_1),\ldots,z(G_b))]\le C_c 2^{-b}.                    \tag{2}
\]

Use the degree-\(D_0=8\) Margulis–Gabber–Galil graph on the \(Q\) label indices, possible since \(Q\) is square. Choose a sufficiently large absolute constant \(C_0\). For \(c\ge3\) choose the largest power of four \(Q\le b/(2C_0D_0)\). For \(c=2\) and sufficiently large \(b\), the earlier choice also satisfies this upper bound. Set \(\ell=\lfloor b/(C_0D_0Q)\rfloor\) and \(w=2\ell D_0Q\), so \(b/C_0\le w\le 2b/C_0\). Let \(s\) be the length of the fixed correction representing \(g+\sum_j v_j\). Use four parts.

1. Take \(L\) full copies of the list \((v_j)\), with \(L\) the largest odd positive integer for which \(LQ+w+s\le b\).
2. For each of \(\ell\) copies of the directed arc list, choose one endpoint of each arc by an independent fair bit and include its vector twice. This fills \(w\) slots.
3. Write \(b-w-s-LQ=2r+e\), \(0\le r<Q\), \(e\in\{0,1\}\). Choose a uniform \(r\)-subset of label indices, use each of its vectors twice, and append \(e\) zero vectors.
4. Append the \(s\) correction vectors.

Give the subset rank \(\lceil\log_2\binom Qr\rceil+3\) bits and use only a whole number of complete rank ranges, marking other seeds invalid. The valid fraction is at least \(7/8\). Conditional on validity the subset is uniform and independent of the arc choices. The number of seed bits used so far is \(O(b)\). Every list sums to \(g\) by the fixed correction, the odd number of complete copies and even repetitions of all other nonzero contributions. [Margulis–Gabber–Galil graph and spectral gap, Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69)

Fix nonzero \(z\) and let \(W_z\) denote the weight of its word. By regularity \(\mathbb E W_z=(b-e-s)k_z/Q+w_z\), with \(w_z\) the fixed correction's weight. This is \(b/2+O_c(\sqrt b)\) by (1). The set on which \(z(v_j)=1\) has density between \(1/4\) and \(3/4\) for sufficiently large \(b\). The graph's spectral gap gives a constant fraction of directed arcs crossing this set by applying the energy bound to its indicator. The total number \(h\) of crossing arcs in the \(\ell\) copies is \(\Theta(b/C_0)\). The weight has the form
\[
 W_z=w_0+2X+2Y,\qquad X\sim\operatorname{Bin}(h,1/2),\quad
 Y\sim\operatorname{Hypergeom}(Q,k_z,r),
\]
where \(w_0\) is fixed and the variables are independent. The support differs from its mean by at most \(2(h+Q)\).

A fair binomial in \(h\) trials has maximum point mass \(O((h+1)^{-1/2})\). Split the trials into two halves, apply a Hoeffding tail on a deviating half and the maximum point mass bound on the other. This gives \(\Pr[X=j]\le K(h+1)^{-1/2}\exp[-(j-h/2)^2/(K(h+1))]\) with an absolute \(K\). The hypergeometric sample obeys \(\Pr[|Y-\mathbb EY|\ge u]\le 2\exp(-2u^2/r)\) for \(r>0\), by Hoeffding's sampling comparison. For \(r=0\) it is constant. In the convolution for \(\Pr[W_z=j]\), split at \(|Y-\mathbb E Y|=|j-\mathbb E W_z|/4\). On the first part apply the binomial local tail, and on the other apply its maximum point mass and the hypergeometric tail. With an enlarged absolute \(K\),
\[
 \Pr[W_z=j]\le \frac{K}{\sqrt{h+1}}
 \exp\!\left[-\frac{(j-\mathbb E W_z)^2}{K(h+Q+1)}\right].
\]
Choose \(C_0\) large enough that the denominator in the exponent is at most \(b/12\) for sufficiently large \(b\). The support then lies in \([b/4,3b/4]\). Stirling's bounds on this interval give \(2^{-b}\binom bj\ge c_1 b^{-1/2}\exp[-3(j-b/2)^2/b]\), with absolute \(c_1>0\). In the exponent the second derivative of binary relative entropy with natural logarithms is at most \(16/3\) on \([1/4,3/4]\). Combining \((j-\mathbb E W_z)^2\ge (j-b/2)^2/2-(\mathbb E W_z-b/2)^2\) with (1) yields \(\Pr[W_z=j]\le C_c 2^{-b}\binom bj\). This also holds off the support. [Hoeffding, sampling without replacement](https://www.jstor.org/stable/2282952)

Apply a lazy \(O(b)\)-step walk using [Kassabov's explicit bounded-degree symmetric-group expanders](https://arxiv.org/pdf/math/0505624#page=3) to permute the list. Add identity loops for a fixed power-of-two number of choices per step and nonnegative spectrum. The action is transitive on binary words of each fixed weight. The operator on that orbit is the restriction of the regular averaging operator to coset-constant functions, so it inherits the contraction bound on mean-zero functions. Conditional on an unpermuted word of weight \(j\), any prescribed word of that weight has probability at most \(\binom bj^{-1}+2^{-2b}\), since the pointwise mixing error is bounded by the \(O(b)\)-th power of the contraction. This estimate does not require mixing over all \(b!\) permutations. The pointwise weight comparison proves (2). The permutation needs \(O(b)\) additional seed bits.

## The tests and the fixed probe

The permuted list defines \(C_G=\{(z(G_i))_{i=1}^b:z\in H^*\}\). A mask \(u\in\mathbb F_2^b\) of weight greater than \(b-c\) cannot be in \(C_G^\perp\). Otherwise \(\sum_{i:u_i=1}G_i=0\), so its at most \(c-1\) omitted columns sum to \(g\). Thus the nonnegative penalty
\[
 e_G(x)=\sum_{u\in C_G^\perp}(-1)^{u\cdot x}
       =|C_G^\perp|[x\in C_G]
\]
has a signed expansion using at most \(b-c\) reads per summand, and \(e_G(0)>0\). By (2) and a union bound over nonzero linear functionals, each fixed nonzero \(x\) is penalized with conditional probability at most \(C_c b^\beta 2^{-b}\), enlarging \(C_c\) as necessary. If \(B>b\), multiply each summand by the indicator that the remaining \(B-b\) bits are all zero. Each summand reads at most \(B-c\) bits and an empty row still pays a positive penalty. Invalid seeds get a constant positive penalty. The list, subset, mask syndrome and explicit Cayley generators are computed from the public parameters. Binary finite-field construction can enumerate and test monic irreducibles of degree \(\log_2 q\) in time polynomial in \(b\).

For \(B\ge b_*(c)\), take \(b=\min(B,\max(b_*(c),\lceil2\log_2(m+1)\rceil))\) with a sufficiently large constant \(b_*(c)\ge 2c\). Divide the rows into consecutive blocks of length at most \(\lfloor 2^b/(8C_c b^\beta)\rfloor\). In a block without an empty row at least \(3/4\) of all seeds are valid and incur zero penalty on every row. This uses the valid fraction at least \(7/8\) and the union bound on collisions. With an empty row every seed pays a positive penalty. Enumerate walks with one seed per block, using the explicit constant-degree expander on the seed space from the [fixed-missing construction](ordered-rank-two-fixed-missing-reads.md). Its mean-zero contraction of at most \(1/8\) guarantees a walk through successive allowed sets of density \(3/4\). The enumeration is public and does not know the input rows.

For each walk, give each row \(2^b\) signed term slots and apply the separated-peak compilation from that construction. Every total penalty is nonnegative, and one candidate walk has zero penalty exactly when all rows are nonempty. The other catalog checks for an empty row in two groups of at most \(B-c\) cells each. Exactly one catalog attains the designated height, with signed span and terminal height as in the [rank-two clipping argument](OrderedRankTwoProbeCertificates.lean). The rank is exactly two, and swapping the catalogs reverses the forced label. A walk address contains \(O(b)\) starting bits and a constant number of bits per block. The excursion position uses \(O(b+\log(m+1))\) bits. There are \(O_c(1+mB^\beta/2^B)\) blocks if \(B=b\) and \(O_c(1)\) otherwise. Recovering a seed needs at most the number of edge labels in the address, so the decoder bound follows. In the finitely many widths \(c+1\le B<b_*(c)\) the [one-read construction](ordered-rank-two-forced-probes.md) has \(O_c(m+\log(m+1))\) address bits and supplies the same bounds with a larger constant.

## A succinct SAT application

Fix \(n\ge3\), encode up to \(n\) clauses on \(n\) Boolean variables as formula data \(X\) of length \(O(n\log n)\), and pad unused clause slots by tautologies. Take \(m=2^n\) and \(B=n+1\). The row address is one assignment. In column \(j\le n\), its bit tells whether clause \(j\) is false under that assignment. Set the last column to zero. A row is empty exactly when the assignment satisfies the formula. A cell is computed in polynomial time in \(n\) from \(X\) and its address. Every 3-CNF reduces to this form by padding to \(n\) at least the larger of its variable and clause counts.

With \(c=3\), the same template for each \(n\) uses \(O(n)\) layer and state bits, \(n-2\) raw cell reads per letter and polynomial-time transition decoding in \(n\). Every coherent cut reveals SAT at the public probe. For this promise family the forced-answer problem is NP-complete with the polarity that labels satisfiable formulas by one. A polynomial-size circuit family that outputs coherent cut labels jointly in the formula data and node address would place SAT in \(\mathsf P/\mathrm{poly}\), by fixing the probe address at each \(n\). A uniform polynomial-time evaluator on the same data would give polynomial-time SAT. The conclusion requires access to a common circuit or evaluator across formulas; individual graph instances have a single answer bit.

## Sharp bound for normalized row penalties

The upper bound on guard collisions is sharp even for nonlinear guards. Let \(p\) be any nonnegative real polynomial on the \(b\)-dimensional Boolean row cube, of degree at most \(b-c\), with \(p(0)>0\) and \(p(x)\le R p(0)\) everywhere. For normalized penalties take \(R=1\), so that zero is a maximizer. Put
\[
 D=\sum_{j=0}^{c-1}\binom bj,\qquad
 J(x)=D^{-1}\sum_{S\subseteq[b],\, |S|<c}(-1)^{\sum_{i\in S}x_i}.
\]
The tilt \(J\) has degree at most \(c-1\) and \(J(0)=1\). Since \(pJ\) has degree at most \(b-1\), its sum signed by full parity is zero. In the multilinear expansion, each term omits a coordinate and cancels upon flipping that coordinate. Isolate the contribution of the zero row, which equals \(p(0)\). The triangle inequality and the upper bound on \(p\) give
\[
 \sum_{x\ne0:p(x)>0}|J(x)|\ \ge\ 1/R.                            \tag{3}
\]
Choose a law \(\rho\) on nonzero rows proportional to \(|J(x)|\), independent of the chosen guard. Orthogonality of the distinct Walsh characters and Cauchy–Schwarz bound its normalizer by
\[
 Z=\sum_{x\ne0}|J(x)|\le 2^b/\sqrt D.
\]
Thus every guard has false-positive probability \(\rho[p>0]\ge 1/(RZ)\ge\sqrt D/(R2^b)\) on nonempty rows. For fixed \(c\), \(\sqrt D=\Theta_c(b^\beta)\). In particular, for any random choice of normalized guards there is a nonzero row with pointwise collision probability \(\Omega_c(b^\beta/2^b)\). The same argument applies to every distribution over valid binary linear guard codes, since a code indicator meeting the omitted-mask condition is normalized.

Lean verifies the finite support and normalized mass inequalities for the tilt \(J(x)=(1-2|x|/b)^{c-1}\), including the alternating cancellation for two multilinear expansions. Integrating the binomial tail in that case gives the same order for fixed \(c\). For a stronger bound with variable \(c\), use the product of the two normalized Walsh sums of orders \(\lfloor(c-1)/2\rfloor\) and \(\lceil(c-1)/2\rceil\). Their squared norms give \(Z+1\le 2^b/\sqrt{D_-D_+}\), where \(D_-,D_+\) count the masks in the respective sums. [Lean support inequality](BalancedGuardSupport.lean) · [Axiom audit](balanced-guard-support-audit.log)

Take \(b=B\) and draw all \(m\) rows independently from \(\rho\). A certificate accepting when a sum of normalized nonnegative row penalties is zero can cover at most \((1-1/Z)^m\) of these tables. The penalties can vary over rows and between certificates. Consequently a catalog of such certificates covering every nonempty table has \(\log s=\Omega_c(m B^\beta/2^B)\). For the other direction the construction above enumerates a catalog of size at most \(2^{O_c(\log(m+1)+m B^\beta/2^B)}\). The lower bound captures its exponent up to the address overhead. Large ratios \(R\), cancellation between signed row penalties, and mixed-row scores are outside the normalized zero-sum conclusion.

## A constraint on small weighted supports

If a nonnegative guard has only \(s\ge1\) nonzero patterns other than the zero row, its weights can be replaced by bounded weights on a subset of the same support. Normalize the value at zero to one. Vanishing Walsh coefficients of order greater than \(b-c\) is a linear system \(A y=-\mathbf1\) in the nonnegative weights on the other patterns, with entries of \(A\) in \(\{-1,1\}\). Choose a feasible vector with minimum support. Its used columns are linearly independent, since a null relation permits moving in one direction up to the first positive weight becoming zero. On \(r\le s\) independent rows, Cramer's rule and Hadamard's inequality give \(y_i\le r^{r/2}\le s^{s/2}\). Applying (3) to the replacement weights shows that the original support has \(\rho\)-mass at least \(\sqrt D/(2^b s^{s/2})\).

For example, at \(c=2\) a distribution over guards with pointwise collision \(O(\log b/2^b)\) must allow \(s=\Omega(\log b/\log\log b)\) if \(s\) bounds every support. Moderate support growth is required for that improvement even when the coefficients are arbitrary reals.

## Optimal order of the balanced syndrome space

Let \(\mu\) be the uniform distribution on a list's indices, pushed to its syndrome space \(H\). Suppose all nontrivial Fourier coefficients have magnitude at most \(A/\sqrt b\) and \(g\) is absent from sums of \(c-1\) list elements with repetitions allowed. Fourier inversion of the zero convolution probability gives
\[
 0=1+\sum_{z\ne 0}(-1)^{z(g)}\widehat\mu(z)^{c-1},
 \qquad |H|\ge 1+(\sqrt b/A)^{c-1}.
\]
The syndrome-space order in (1) is therefore optimal under the stated balance and short-sum conditions for fixed \(A,c\). The unrestricted clock problem with reads spanning different rows has a [threshold cover formulation](threshold-cover-clock-converse.md) beyond this code construction.
