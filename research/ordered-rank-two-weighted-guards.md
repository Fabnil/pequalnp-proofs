# Weighted guards with two unread bits

For \(m\ge1\) and \(B\ge3\), a uniformly addressable forced-empty-row clock with two saturated shifts can leave two bits unread at each letter. It has a singleton start, a fixed probe, a forbidden terminal top, and full product rank exactly two on every table. It realizes either polarity and satisfies
\[
 \log_2(T+2)=O\left(\log_2(m+1)+\frac{m\log_2(B+1)}{2^B}\right),
 \qquad \log_2(N+1)=O(\log_2(m+1)).
\]
Each letter reads only one predetermined row and is decoded in time polynomial in \(B\) and the address length. This improves the \(\sqrt B\) numerator from normalized guards. A polynomial horizon now holds at \(B=\log_2 m-\log_2\log_2 m+\log_2\log_2\log_2 m+O(1)\) as \(m\) grows.

## An addition identity for two missing coordinates

On \(b\) active coordinates, take \(r\) to be the smallest positive even integer with \(2^r\ge\sqrt b\). A label is \((x_0,\dots,x_{r-1},y_0,\dots,y_{r-1},e)\in\{0,1\}^{2r+1}\) with integer relation
\[
 \sum_{j=0}^{r-1}2^j x_j=\sum_{j=0}^{r-1}2^j y_j+e.
\]
List labels by taking all pairs \((Y,e)\) where \(0\le Y<2^r\), \(e\in\{0,1\}\), and writing \(X=Y+e\) in binary. Replace the unique overflow pair \((2^r-1,1)\) by the zero label, then double the entire list. This gives \(Q=2^{r+2}\) entries, a square power of two. Its bitwise sum modulo two is zero. Under a uniform position, every \(x_j\) is exactly fair because \(X\bmod 2^r\) is uniform for either value of \(e\) and the overflow replacement also has \(X=0\). Each \(y_j\) and \(e\) has probability of one exactly \(1/2-2/Q\).

Apply the list-based sampler in [balanced guard codes](ordered-rank-two-balanced-guards.md#length-b-lists-with-spread-out-words), with two fixed correction positions and any whole-number count of full list copies. The fixed positions hold the valid labels
\[
 (X,Y,e)=(2^{r-1},2^{r-1}-1,1),\qquad (2^{r-1},2^{r-1},0).
\]
Their bitwise XOR has all \(x_j\)-bits zero, all \(y_j\)-bits one, and \(e=1\). Full list copies, duplicated endpoint choices, the duplicated residual subset, and a possible zero pad all have XOR zero. Hence across the \(b\) positions the \(x_j\)-projections give even binary words \(u_j\), the \(y_j\)-projections give odd words \(v_j\), and the \(e\)-projection gives an odd word \(w\). Every position, including the two corrections and any pad, still satisfies binary addition as an integer identity.

The spread estimate only uses individual coordinate projections of these labels. In the sampler, \(Q=\Theta(\sqrt b)\), every projection has \(Q/2+O(1)\) ones on the base list, and the two corrections alter the projection weight by at most two. For each projection the mean word weight is \(b/2+O(\sqrt b)\). The directed expander arcs crossing its two label classes supply \(\Theta(b/C_0)\) independent fair binary choices with doubled contribution, for the constant \(C_0\) of the list-based sampler. The independent duplicated residual subset contributes a hypergeometric summand of size at most \(Q\), as in that sampler. Its local weight bound and the final orbit shuffle therefore give \(O(2^{-b})\) probability for each prescribed binary word as the result of each projection. This uses \(O(b)\) seed bits. Sampling whole \((Y,e)\) labels independently at all positions would instead use \(O(b\log b)\) bits and is unnecessary. The two corrections are fixed before the sampler chooses the other portions. They stay in the length budget, since \(Q\le b/(2C_0 D_0)\) for all sufficiently large \(b\).

Define the nonnegative penalty
\[
 P(a)=[a=0]+\sum_{j=0}^{r-1}2^j\bigl([a=u_j]+[a=v_j]\bigr)+[a=w].
\]
Its total mass on even words and on odd words is \(2^r\) each. The parity-signed first moment on every coordinate is zero by the displayed addition relation. Write \(\chi_S(a)=(-1)^{\sum_{i\in S}a_i}\). The parity balance kills the Fourier coefficient at \(S=[b]\). For \(S=[b]\setminus\{i\}\), use \(\chi_S(a)=\chi_{[b]}(a)(1-2a_i)\) and the same balance plus the first moment at \(i\). Thus \(P\) has degree at most \(b-2\). It satisfies \(P(0)=1\), because at least one full list appears and each projection has a one in the base list. A fixed \(a\ne0\) has probability at most \(O((r+1)2^{-b})=O(\log(b+1)2^{-b})\) of paying a positive penalty by a union bound over the projections. Terms may coincide and are counted with multiplicity. The maximum value is at most \(2^r\) because a word belongs to exactly one parity class and is at least \(2^{r-1}\) by taking \(a=u_{r-1}\). The ratio of the maximum to the value at zero is therefore \(\Theta(\sqrt b)\), accounting for the use of weights beyond the normalized guard model.

## Exact integer slots and the clock

Let \(M=2^{r+1}\). For each of the \(2^b\) masks \(S\), reserve \(M\) slots. Put \(A_S=\sum_a P(a)\chi_S(a)\), computed from the weighted list of just \(2r+2\) entries. This is an integer, \(|A_S|\le M\), and \(A_S=0\) whenever \(|S|\ge b-1\). Use \(|A_S|\) slots with term \(\operatorname{sgn}(A_S)\chi_S(a)\) and the rest with term zero. The padded signed terms sum to \(2^b P(a)\) by Fourier inversion. A nonzero slot reads just the cells in \(S\). If \(B>b\), multiply every term by the outside-zero indicator, using at most \((b-2)+(B-b)=B-2\) reads. The padded length remains \(M2^b\). For an invalid seed, decode the first slot as the constant one and every other slot as zero. An empty row always incurs positive penalty.

Use \(b=\min(B,\max(b_*,\lceil2\log_2(m+1)\rceil))\) for a sufficiently large absolute \(b_*\). Divide rows into blocks of length \(\max(1,\lfloor 2^b/(C\log_2(b+1))\rfloor)\) for a sufficiently large absolute \(C\). The same validity bound and union bound as in the balanced guard sampler give allowed-seed density at least \(3/4\) in every block of a table with no empty row. Enumerate the same constant-degree expander walks on seeds, one seed per block. The nonnegative total penalty of some walk is zero exactly when no row is empty.

For each walk use \(mM2^b\) padded signed slots in the separated-peak schedule from the balanced construction. Use the same independent empty-row catalog and final ascent. Thus exactly one catalog reaches the common peak and the same clipping argument gives safety, rank exactly two, and the forced probe. The starting seed costs \(O(b)\) bits, each block adds a constant number of edge-label bits, and the excursion position costs \(O(b+r+\log(m+1))\). The number of blocks is \(O(1+m\log(B+1)/2^B)\) if \(b=B\), and \(O(1)\) if \(B>b\). For \(3\le B<b_*\), the one-read construction gives the stated estimates after enlarging the absolute constant. The row, mask and repeat positions are decoded by division by public lengths. Computing \(A_S\), generating the label lists and decoding the expander prefixes take time polynomial in \(B\) and the address length. The scaled Walsh sum and the addition identity are verified here in text.

## Lower bound for arbitrary weighted row penalties

For comparison, even with unbounded nonnegative weights, every such zero-sum catalog must have
\[
 \log_2 s_{\mathrm{cat}}=\Omega\left(\frac{m\log B}{2^B\log\log B}\right)
\]
for sufficiently large \(B\), where \(s_{\mathrm{cat}}\) counts certificates of the form that a sum of nonnegative row penalties is zero. Each row penalty may vary across rows and certificates. Each has degree at most \(B-2\) and is strictly positive at zero.

To see this, let \(a^1,\ldots,a^s\in\{0,1\}^B\setminus\{0\}\) be the nonzero support words of one penalty \(p\), and let \(v_i=(a_i^1,\ldots,a_i^s)\). Write \(\alpha_j=(-1)^{|a^j|}p(a^j)\). The vanished top and all-but-one Fourier coefficients give \(\alpha\cdot\mathbf1=-p(0)\ne0\) and \(\alpha\cdot v_i=0\) for every \(i\). Thus \(\mathbf1\) lies outside the real span of the columns \(v_i\). Take \(d\) independent columns spanning that space. The matrix of those columns with \(\mathbf1\) appended has rank \(d+1\). Choose a nonsingular square minor on \(d+1\) rows and use the signed cofactors of its last column to obtain an integer vector \(h\) supported on these rows, orthogonal to all \(v_i\), with \(|h\cdot\mathbf1|\ge1\). Hadamard's bound gives \(\|h\|_1\le s^{1+s/2}\). Here \(s\ge1\) since the signed mass balance requires nonzero support. Evaluating \(h\) on \(\mathbf1/2-B^{-1}\sum_i v_i\) yields
\[
 \max_j\left|\frac{|a^j|}{B}-\frac12\right|\ge\frac1{2s^{1+s/2}}.
\]
Put \(s_0=\lfloor\log B/(10\log\log B)\rfloor\), using natural logarithms for this definition. For sufficiently large \(B\), a penalty with \(s<s_0\) therefore has a nonzero support word at Hamming weight distance at least \(\sqrt{B\log B}\) from \(B/2\). There are at most \(2^{B+1}/B^2\) such words by the binomial tail bound. Mix the uniform law on all nonzero words with the uniform law on those nonzero tail words, with weight one half each. A penalty with at least \(s_0\) nonzero support words collides under the first law with probability at least \(s_0/(2^B-1)\). A penalty with fewer collides under the second with probability at least \(B^2/2^{B+1}\). Under the mixture the collision probability is at least \(s_0/2^{B+1}\) for every penalty. Draw rows independently from this law and use nonnegativity to bound the accepting density of any one zero-sum certificate by \((1-s_0/2^{B+1})^m\). Summing over a cover gives the claimed size bound. This argument applies to the row-penalty architecture and allows arbitrary real weights.
