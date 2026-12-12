# A mixed threshold at the optimal additive boundary for odd row width

Let \(B=2b+1\) with \(b\ge1\), set \(d=B-2=2b-1\), and put \(\Gamma=\binom{B}{b}/2\). Whenever \(\Gamma\) is an integer, the no-empty-row predicate on exactly \(m=\Gamma\) rows is represented by a single mixed-row threshold of degree at most \(d\). An additive threshold reaches every smaller row count and fails at \(m=\Gamma\). The new score uses exact arithmetic over the rationals.

## The additive boundary and its two tie faces

Write \(h=b+1\), take the weights \(j=0,\ldots,B\), and set
\[
 \mu_j=(-1)^j\binom Bj(1-j/h).
\]
These weights annihilate polynomials through degree \(d\), by finite differences. They obey \(\mu_0=1\), \(\mu_h=0\), and have negative mass \(\Gamma\). To compute the mass, the identity \(j\binom Bj=B\binom{B-1}{j-1}\) and symmetry give \(\sum_j\binom Bj|1-j/h|=\binom B b\). Let \(N\) be the \(b\) weights with negative \(\mu_j\) and \(P\) the \(b\) nonzero weights with positive \(\mu_j\). They strictly interlace as \(n_1<p_1<\cdots<n_b<p_b\). This follows by reading the alternating signs up to \(h-1\), skipping \(h\), and reading the reversed signs thereafter.

Let \(F\) be the degree-at-most-\(d\) interpolant equal to one on \(N\) and zero on \(P\). Reflection about \(h\) swaps \(N\) and \(P\), so \(F(h)=1/2\). The moment identity gives \(F(0)=\Gamma\). At \(m=\Gamma\), the base score \(\Gamma-\sum_i F(w_i)\) is nonnegative on positives and nonpositive on negatives. The positive tie face has all row weights in \(N\). The negative tie face has exactly one zero and all other row weights in \(P\).

The same fractional trade shows that an additive score cannot strictly separate those two faces at \(m=\Gamma\). On the positive face use independent row weights with law \(-\mu_j/\Gamma\) on \(N\). On the negative face put one zero at a uniformly random row and sample all remaining row weights independently with law \(\mu_j/(\Gamma-1)\) on \(P\). Their one-row expectations match for every degree-at-most-\(d\) polynomial by the trade. One may symmetrize columns within each row to treat scores on Boolean bits, preserving the degree and each sign.

## Mixed polynomials separating the tie faces

Let \(L_N(z)=\prod_{n\in N}(z-n)\) and \(L_P(z)=\prod_{p\in P}(z-p)\). The partial fractions of \(L_N/L_P\) have positive residues at the roots of \(L_P\). At \(p_\ell\), the residue \(L_N(p_\ell)/L_P'(p_\ell)\) is positive because interlacing makes the numerator and denominator have the same sign.

For each \(0\le j<b\), choose the monic polynomial \(a_j\) of degree \(j\) orthogonal to all lower degrees for the discrete measure consisting of these residues at the nodes \(p_\ell\). The positive definite Gram matrix on degrees below \(b\) gives this polynomial over the rationals. Let \(b_j\) be the polynomial part of \(a_j L_N/L_P\), also monic of degree \(j\). The nonpolynomial part is the sum of the simple fractions with numerators equal to the residues times \(a_j(p_\ell)\). By orthogonality, its coefficients of \(z^{-1},\ldots,z^{-j}\) vanish in the expansion at infinity. Hence
\[
 \deg(a_j L_N-b_j L_P)\le b-j-1.
\]

On a table with row weights \(w_i\), define
\[
 A_j=\sum_i a_j(w_i)L_N(w_i),\qquad
 C_j=\sum_i b_j(w_i)L_P(w_i)-b_j(0)L_P(0).
\]
The polynomial \(Q=\sum_{j=0}^{b-1}(C_j^2-A_j^2)\) has total degree at most \(2b-1\). Each summand factors as the product of a degree-at-most-\(b-j-1\) difference and a degree-at-most-\(b+j\) sum. On the positive tie face every \(A_j=0\), so \(Q\ge0\). On the negative tie face every \(C_j=0\), so \(Q\le0\).

These inequalities are strict. For a table on the positive tie face, let \(\ell\) be its integer row-weight moment functional and suppose all \(C_j=0\). Then \(\ell-\operatorname{ev}_0\) annihilates \(L_P\) times any polynomial of degree at most \(b-1\), since the monic \(b_j\) form a basis of those degrees. By polynomial division by \(L_P\) and interpolation of the remainder, this functional is a real combination of the evaluations at \(P\). The table counts at \(N\), the coefficient one at \(0\), and this combination at \(P\) then form a normalized moment trade on \(\{0\}\cup N\cup P\). This trade is unique because the Vandermonde evaluation matrix through degree \(2b-1\) has rank \(2b\) on these \(2b+1\) nodes. It is therefore \(\mu\), which is impossible because \(-\mu_1=(2b+1)b/(b+1)\) is not an integer. On the negative face, the same argument starts with all \(A_j=0\). The moment functional is then a real combination of the evaluations at \(N\), yielding the same trade. Its coefficient \(\mu_B=b/(b+1)\) would have to be the integer count of weight \(B\), again impossible.

Add a sufficiently small positive rational multiple of \(Q\) to the base score. It separates the two tie faces by the preceding argument and preserves the signs at the finitely many nontied inputs. Substituting each row weight by the sum of its raw bits preserves the degree before Boolean multilinear reduction.

## The five-bit example

For \(B=5\) one has \(\Gamma=5\), \(N=\{1,4\}\), and \(P=\{2,5\}\). The base interpolant is \(F(w)=(w-2)^2(5-w)/4\). Write \(s_1=\sum_i w_i\), \(s_2=\sum_i w_i^2\). On five rows the explicit integer-coefficient score
\[
 1000\left(5-\sum_i F(w_i)\right)+(10-s_1)(s_2-6s_1+30)
\]
is strictly positive exactly when every row is nonzero. On the positive tie face the correction equals \((10-s_1)^2\), and on the negative tie face it equals \(-(10-s_1)^2\), with \(s_1\equiv2\pmod 3\) on both. Away from those faces the base score has magnitude at least \(500\), and the correction has magnitude at most \(450\). Lean checks both strict signs on all \(6^5\) possible weight tuples. At six rows the integer trade from \((1-t)^4(1+t)\) has mass six and forces every symmetric cubic score to have equal values on a positive and a negative table. Symmetrizing any single sign representation preserves its degree and its signs, so no cubic representation exists there. Appending fixed nonzero rows gives the same obstruction at every larger row count. [Lean check](OddFiveBitThreshold.lean) · [Axiom audit](odd-five-bit-threshold-audit.log).

## The seven-bit example

For \(B=7\), one has \(\Gamma=35/2\), so the additive construction gives a degree-five threshold on seventeen rows. At eighteen rows, there is a rational distribution on nine positive histograms and another on eleven negative histograms with equal joint moments in the centered power sums \(\sum_i(2w_i-7)^j\), for every product of weighted degree at most five. The exact certificate lists positive rational coefficients of total mass \(1/2\) on each side. Centered power sums of weighted degree at most five span the symmetric polynomials of that total degree by Newton's identities. Every symmetric degree-five score therefore has the same expectation on the two laws, ruling out strict separation. Appending fixed nonzero rows extends this obstruction to all larger row counts. The finite checker verifies every moment over the rationals and uses only the Python standard library. [Certificate and checker](verify-seven-bit-moment-trade.py).
