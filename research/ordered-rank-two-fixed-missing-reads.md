# A short rank-two clock with a fixed number of unread bits

Fix an integer \(c\ge1\). For \(m\ge1\) rows of width \(B\ge c+1\), there is a uniformly addressable forced-empty-row clock with at most \(B-c\) raw reads per letter. It uses the two full saturated shifts, a singleton start, a fixed probe, and a forbidden final top. Its product has rank exactly two on every table. The parameters satisfy
\[
 \log_2(T+2)=O_c\!\left(\log_2(m+1)+
                       \frac{m B^{c-1}}{2^B}\right),\qquad
 \log_2(N+1)=O_c(\log_2(m+1)).
\]
A letter is computed in time polynomial in \(B\) and the clock address length for fixed \(c\). Thus \(B=\lceil\log_2(m+1)\rceil\) gives polylogarithmic addresses for every fixed \(c\), and polynomial horizon already for \(c=1,2\). For all fixed \(c\), the horizon is polynomial when \(B\ge\log_2 m+(c-1)\log_2\log_2(m+1)+O_c(1)\).

The construction uses integer parity scores of a public linear code. It does not require finding a minimum-weight Reed–Muller word or any finite-field setup.

## A random short description of a valid code

For an active width \(b\ge c+1\), put
\[
 Q_c(b)=\sum_{j=0}^{c-1}\binom b j,\qquad
 r=\lceil\log_2(8Q_c(b))\rceil.
\]
A seed chooses a \(b\times r\) binary Toeplitz matrix \(G\) with independent fair diagonal bits \(g_{i-j}\), using \(b+r-1\) bits. Write \(C_G=\operatorname{im}G\subseteq\mathbb F_2^b\). Call the seed valid if \(G^\top u\ne0\) for every mask \(u\) of weight greater than \(b-c\). There are exactly \(Q_c(b)\) such masks.

For each nonzero \(z\in\mathbb F_2^r\), \(Gz\) is uniform on \(\mathbb F_2^b\). If \(j_0\) is the least nonzero index of \(z\), the \(i\)-th component equals \(g_{i-j_0}\) plus a linear combination of lower-index diagonals. In ascending \(i\), each component thus has a fresh fair pivot. Similarly \(G^\top u\) is uniform on \(\mathbb F_2^r\) for every nonzero \(u\). Use the largest nonzero index \(i_0\) of \(u\), then the fresh pivot of component \(j\) is \(g_{i_0-j}\) when \(j\) is processed in descending order. Consequently
\[
 \Pr[G\text{ is invalid}]\le Q_c(b)2^{-r}\le 1/8,
 \qquad
 \Pr[x\in C_G]\le(2^r-1)2^{-b}\quad(x\ne0).
\]
The second estimate is a union bound over nonzero preimages \(z\). It does not assume the matrix has full column rank.

For a valid seed, the integer character sum
\[
 e_G(x)=\sum_{u:G^\top u=0}(-1)^{u\cdot x}
       =|C_G^\perp|[x\in C_G]
\]
is a nonnegative row penalty, strictly positive at zero. The equality follows by pairing terms with an orthogonal-vector translate of odd inner product when \(x\notin C_G\). Every surviving mask has weight at most \(b-c\), so each summand needs at most \(b-c\) raw reads. Validity itself is checked by enumerating the \(Q_c(b)\) public masks and multiplying them by \(G^\top\).

If there are \(B-b\) additional coordinates, multiply this penalty by the indicator that all of them are zero. Each term still reads at most \((B-b)+(b-c)=B-c\) cells, and a nonempty row with any mark outside the active coordinates pays zero. For an invalid seed assign the constant penalty one, which disqualifies that candidate without any raw read.

## Covering every no-empty table

Choose \(b_*(c)\ge 2c\) large enough that \(b-r\ge3\) for every \(b\ge b_*(c)\), using \(Q_c(b)=O_c(b^{c-1})\). For \(B\ge b_*(c)\) use
\[
 b=\min\!\left(B,\max\!\left(b_*(c),
                              \lceil2\log_2(m+1)\rceil\right)\right).
\]
Partition the rows into blocks of length at most \(L=2^{b-r-3}\). For each block of a no-empty table, an allowed seed is valid and incurs zero penalty on every row in that block. Invalid seeds have probability at most \(1/8\). For each row with nothing marked outside the active coordinates its active vector is nonzero, and the code contains it with probability at most \(2^{r-b}\). A union bound over the block shows that the allowed set has density at least \(3/4\).

Add at most one ignored seed bit to make the bit count even. On this seed set use the constant-degree powered lazy Margulis–Gabber–Galil walk from the [near-full-read construction](ordered-rank-two-near-full-reads.md). Its normalized mean-zero norm is at most \(1/8\), so a walk visits the allowed set in each successive block. Enumerate all walks. Each has a starting seed and a constant number of bits per block for the edge labels. If no row is empty some walk incurs total penalty zero. If a row is empty every walk incurs positive penalty, since its seed is either invalid or its code contains zero.

## The clock and the actual query bound

Within each candidate walk use exactly \(2^b\) term slots per row, indexed by masks \(u\). For a valid seed and \(G^\top u=0\), the slot reads the outside-zero condition and the parity of the coordinates in \(u\); it contributes \(0\) if the outside test fails and otherwise \(1\) or \(-1\). Other valid-seed slots contribute zero without a read. For an invalid seed only the slot at \(u=0\) contributes one. The slot verdict on a valid seed can be computed after reading at most \(B-c\) bits; the code tests and graph arithmetic use only public data.

Let \(R=m2^b\), \(H=4R+2\) and \(N=H+1\). Use the same excursion pattern as the near-full-read clock. Begin with \(2R\) up steps, emit \(DD,UD,UU\) for the respective term values \(1,0,-1\), take \(H-2R\) up steps, then reverse and negate. The middle pair scan stays in \([0,4R]\) and ends at \(2R-2\sum_i e_i\). Therefore the excursion returns to zero in \(2(H+2R)\) letters and attains \(H\) exactly when the total penalty is zero. Concatenate these excursions before the probe. After the probe use the two-group empty-row excursions, with a first group of \(B-c\) cells and a second group of \(c\), both within the read budget by \(B\ge b_*(c)\ge2c\). Append \(H-1\) up steps.

The start and probe are both state 2 at their respective layers. Exactly one scan attains \(H\), the global signed span is \(H\), and the terminal signed height is \(H-1\). The rank-two separated-peak criterion gives safety and the forced label. Swapping the two catalogs before the final ascent reverses the label. [Lean clipping and cut certificate](OrderedRankTwoProbeCertificates.lean)

Each address yields the walk and the position in one excursion using division by public lengths. To recover a block seed, apply the specified walk prefix, then form its Toeplitz matrix and test validity in polynomial time. If \(B=b\) the number of blocks is \(O(1+m B^{c-1}/2^B)\). If \(B>b\) the number is \(O_c(1)\), since then \(b\ge2\log_2(m+1)\) and \(Q_c(b)=O_c(b^{c-1})\). The starting seed has \(O_c(b)=O_c(\log(m+1))\) bits. These estimates give the displayed address and width bounds. For the finitely many widths \(c+1\le B<b_*(c)\), use the [one-read tuple construction](ordered-rank-two-forced-probes.md#a-sharp-clock-bound-for-one-raw-read-per-letter). Its \(O(m\log B+\log(m+1))\) address is within the asserted \(O_c\) estimate for those widths. The Toeplitz, code and address estimates above are proved in the text.
