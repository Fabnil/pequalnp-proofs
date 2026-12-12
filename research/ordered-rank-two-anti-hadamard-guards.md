# Sharp weighted guards with two unread bits

The [two-missing-bit weighted clock](ordered-rank-two-weighted-guards.md) can use guards with just \(O(\log b/\log\log b)\) nonzero support words on its \(b\) active coordinates. Each prescribed nonzero word incurs a positive penalty with probability at most \(O(2^{-b}\log b/\log\log b)\). This matches the order of the determinant lower bound in that note, which permits arbitrary nonnegative real weights. The resulting clock still has full product rank two, reads at most \(B-2\) raw cells of one row per letter, and for \(B\ge4\) satisfies
\[
 \log_2(T+2)=O\left(\log_2(m+1)+\frac{m\log_2 B}{2^B\log_2\log_2 B}\right),
 \qquad \log_2(N+1)=O(\log_2(m+1)).
\]
Small widths can use the existing one-read schedule. The construction uses a finite list of near-balanced columns from an explicit ill-conditioned matrix, with fixed extra columns to set the parities needed for the Walsh cancellations.

In particular the row-certificate logarithm has lower bound \(\Omega(m\log B/(2^B\log\log B))\) and the explicit catalog has that upper bound up to \(O(\log(m+1))\) overhead. This optimality allows arbitrary row-specific real weights. It concerns certificates which accept at zero total nonnegative row penalty. For the clock upper bound the concrete weights are integers with polynomially bounded magnitudes in \(b\).

## Near-balanced Boolean vectors in a hyperplane

For large \(b\), let \(n\) be the least power of two satisfying \(n\log_2 n\ge4\lceil\log_2 b\rceil\). Thus \(n=O(\log b/\log\log b)\) and \(n\log n=O(\log b)\). Use the explicit \(n\times n\) invertible sign matrix \(A\) of [Alon and Vũ, Theorem 2.1.1](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=5), constructed in time polynomial in \(n\). Their inverse-entry bound is at least \(2^{n\log_2(n)/4}\) for sufficiently large \(n\). Compute a column \(c=A^{-1}e_h\) with \(\|c\|_1\ge b\) and let \(\mu_j=|c_j|/\|c\|_1\). Negate columns of \(A\) so that the corresponding inverse column is \(|c|\). Then negate rows to make a chosen column all minus ones. Denote the resulting matrix by \(M\). These operations give
\[
 M\mu=\frac{\pm e_h}{\|c\|_1},\qquad M e_{j_0}=-\mathbf 1.
\]
Take \(\alpha=|\det M|M^{-\mathsf T}\mathbf 1\), an integer vector, and \(D=|\det M|>0\). The Boolean labels \(v_j=(\mathbf1+M e_j)/2\) satisfy
\[
 \alpha\cdot\mathbf1=-D,\qquad \alpha\cdot v_j=0,\qquad
 \sum_j\mu_j v_j=\frac12\mathbf1+\frac{\pm e_h}{2\|c\|_1}.
\]
The first identity follows by evaluating \(\alpha\) on the all-minus-one column. The signed minors of \(M\) give \(D+\sum_i |\alpha_i|\le 2^{O(n\log n)}=b^{O(1)}\). Entries \(\alpha_i=0\) can be ignored.

## Parity correction with two extra projections per negative entry

The final label list will have \(b\) columns. A coordinate of a label specifies one bit of a future support word. We need this word to have parity even if its signed coefficient is positive and odd if the coefficient is negative. For each \(i\) with \(\alpha_i<0\), add two projections with signed coefficients \(-\alpha_i\) and \(\alpha_i\), respectively. Their contribution to the coefficient sum is zero. For a base label \(v_j\), give both new projections at every such index the same additional bit \(t\). Thus the new coefficient vector \(\widetilde\alpha\) still has sum \(-D\), and every augmented label is orthogonal to it. Equip the labels with the distribution \(j\sim\mu\), \(t\) a fair independent bit. The old projections are within \(1/(2b)\) of fair and the new ones are fair.

Choose the same length \(Q=\Theta(b)\), a power of four with sufficiently small absolute ratio \(Q/b\), as in the [balanced list-based sampler](ordered-rank-two-balanced-guards.md#length-b-lists-with-spread-out-words). Round \(\mu\) to a list of length \(Q/4\), rounding each multiplicity down and assigning the remaining slots to \(j_0\). For every occurrence use both values of \(t\), each twice. The base length is then \(Q\), its XOR is zero, and each projection bias is at most \(1/(2b)+O(n/Q)=O(b^{-1/2})\). All its labels remain orthogonal to \(\widetilde\alpha\).

For each negative index \(i\), reserve two correction columns. The first has ones only at the original projection \(i\) and its new positive projection. The second has ones only at the two new projections for \(i\). Both are orthogonal to \(\widetilde\alpha\). Their XOR marks exactly the original and new negative projections of that index. The total of at most \(2n\) fixed correction columns sets the desired parity vector. Use full copies of the base list, the duplicated endpoint choices, the duplicated residual subset and one parity pad as needed for all other positions. These parts contribute zero to the XOR. The full copies fit for sufficiently large \(b\), and the correction changes each projection weight by at most \(2n=O(\sqrt b)\). A final permutation preserves both the column equations and the projection parities.

The per-projection spread proof in the balanced sampler uses only its base-list bias and the fixed part's length and weight. Those hypotheses hold here. Consequently an individual projection gives any prescribed \(b\)-bit word with probability \(O(2^{-b})\) using \(O(b)\) seed bits. No simultaneous independence across projections is required.

## The nonnegative guard and its cost

Write \(a^i\) for the binary words supplied by the projections and define
\[
 P(x)=D[x=0]+\sum_i|\widetilde\alpha_i|[x=a^i].
\]
All nonzero-coefficient projections have a one in the full base list, so \(P(0)=D\). Their parities make the signed Walsh mass \(D+\sum_i\widetilde\alpha_i=0\). The signed first moment vanishes at every coordinate by orthogonality of its label to \(\widetilde\alpha\). Thus the Walsh coefficients at the full mask and all masks missing one position vanish, so \(P\) has degree at most \(b-2\). There are at most \(3n\) nonzero support words. A union bound gives probability \(O(n2^{-b})\) of penalizing a fixed nonzero word. Coefficients at duplicate words add, so collisions between projections do not invalidate the moment computation.

For each mask, allocate a public number \(b^{O(1)}\) of integer slots as in the weighted construction. The number may be the integer \(W=D+\sum_i|\widetilde\alpha_i|\), which depends only on \(b\). Compute the unnormalized Walsh coefficient from the weighted support and repeat its signed parity term its absolute value number of times. All nonzero terms read at most \(b-2\) active cells. When \(B>b\), multiplying by the outside-zero indicator preserves the total read bound \(B-2\). The total number of slots per row is \(W2^b\), and \(\log_2 W=O(\log b)\). All integer linear algebra, rounding, label construction and decoding are polynomial in \(B\) and the address length.

With the same active-width cap, divide the rows into blocks of length \(\Theta(2^b/n)\). At least three quarters of the seeds are valid guards avoiding each no-empty block, by the same union bound. Enumerating expander walks and comparing the two separated peaks gives the displayed horizon, exact rank, and width. The constant-degree walks, clipping and exact Fourier slots are the same as for the elementary weighted construction. The additional matrix and parity argument is verified in text.
