# Weighted guards of nearly minimum span contain a light word

Let \(g:\{0,1\}^B\to\mathbb R_{\ge0}\) be a nonnegative guard of multilinear degree at most \(B-c\), \(1\le c\le B\), with \(g(0)>0\). Suppose its support is contained in an \(r\)-dimensional binary linear space \(L\). The support can be any subset of \(L\), and the positive values can have arbitrary ratios.

Take an injective parametrization \(u\mapsto (u\cdot b_i)_{i=1}^B\) of \(L\) with \(u,b_i\in\mathbb F_2^r\). Put \(z=\sum_i b_i\), and let \(t\) be the least number of columns summing to \(z\). The degree assumption forces \(t\ge c\). The nonzero words of weight at most
\[
 B\frac{(r-c+1)(r-t+1)}{t}
       \ \le\ B\frac{(r-c+1)^2}{c}
\]
have total guard value at least \(g(0)\). In particular, when \(r-c+1\le\sqrt c/2\), the nonzero words of weight at most \(B/4\) carry that much weight.

## Frequency restriction to a basis containing a short representation

Write \(G(u)=g((u\cdot b_i)_i)\). The Walsh coefficient of \(g\) at a set of raw coordinates \(A\) is \(2^{r-B}\) times \(\widehat G(\sum_{i\in A}b_i)\), since \(g\) vanishes outside \(L\). The degree cap therefore makes \(\widehat G(z+\sum_{i\in I}b_i)=0\) for every \(I\) of cardinality less than \(c\). The zero-frequency coefficient \(\widehat G(0)\) is positive, so \(t\ge c\).

A shortest \(t\)-column representation is linearly independent, since any dependence could be deleted. Extend its columns to a basis by choosing further columns. Use this basis for frequencies, and its dual for the latent input \(u\). Then \(z=(\mathbf 1_t,0)\). Since all basis vectors are actual columns, every frequency \(v\) with \(|v+z|<c\) is forbidden. In the binary cube this means that the Fourier support of \(G\) lies within Hamming distance \(r-c\) of \(v_*=(0,\mathbf 1_{r-t})\). Multiplying \(G\) by the character at \(v_*\) shifts that ball to the origin. Thus \(G\) restricted to the last \(r-t\) latent bits being zero has degree at most \(r-c\), because the character is one there.

## A short representation makes its own coordinates sparse

For any raw column write \(b_i=(a_i,h_i)\) in the chosen basis, with \(a_i\) on its first \(t\) coordinates. Replacing the \(|a_i|\) first-basis terms in the representation of \(z\) by \(b_i\) and the \(|h_i|\) extra-basis terms preserves the sum. Even if the replacement repeats a column, cancelling repetitions only shortens it. Minimality of \(t\) gives
\[
 |a_i|\le 1+|h_i|\le r-t+1.
\]
Thus the total number of occurrences of the first \(t\) basis coordinates in the \(B\) raw columns is at most \(B(r-t+1)\).

If \(r-c+1>t\) or \(B(r-c+1)(r-t+1)/t\ge B\), use the whole cube. The equality of its even and odd guard sums gives the claim, since \(g\) has degree below \(B\). In the nontrivial case choose a set \(D\) of the \(r-c+1\) least-used first-basis coordinates. Only these latent input bits may now vary. The restriction still has degree at most \(r-c=|D|-1\), so its even and odd sums are equal. Its even sum is at least \(g(0)\) by nonnegativity. Every odd latent input maps to a distinct nonzero raw input, and every raw bit equal to one there uses a chosen coordinate. The total usage of \(D\) is at most its fraction \(|D|/t\) of the incidence bound. Thus all those nonzero raw inputs have the required weight and together carry at least \(g(0)\).

## Consequences for threshold and zero-penalty catalogs

Let \(L_B=\sum_{w=1}^{\lfloor B/4\rfloor}\binom Bw\), and take independent rows uniform on these \(L_B\) light nonzero words when the set is nonempty. Suppose each certificate accepts at a zero sum of nonnegative row guards of degree at most \(B-c\). If each row guard is positive at zero and its span obeys \(r-c+1\le\sqrt c/2\), its rejection probability under this law is at least \(1/L_B\). Each certificate accepts with probability at most \(\exp(-m/L_B)\). A catalog covering all nonempty tables needs at least \(\exp(m/L_B)\) certificates, with
\[
 L_B\le 2^{B H_2(1/4)},\qquad H_2(1/4)<1 .
\]
For \(m\asymp 2^B\) this excludes polynomial catalogs of these guards. For example if their span dimensions are at most \(\log_2 B+O(1)\), the bound applies in the range \(c=\log_2 B-O(\sqrt{\log B})\) satisfying the displayed slack condition. The restriction is on the binary span of the support, not on its coefficients or on whether the support fills the span.

The same conclusion holds for a sound row-additive strict threshold whenever its individual deficit polynomials obey the span condition. To see this, write \(p(X)=a+\sum_i f_i(X_i)\), \(M_i=\max f_i\), and \(C=a+\sum_i M_i\). A nontrivial threshold has \(C>0\), and \(g_i=(M_i-f_i)/C\) is nonnegative with \(g_i(0)\ge1\) by soundness on the table with row \(i\) zero and the other rows maximized. The light-word sum for \(g_i\) is at least one, and remains at least one after clipping each value at one. This gives mean at least \(1/L_B\) for each independent clipped deficit under the light-row law. Acceptance requires their sum less than one, so the exponential Markov bound gives \(\exp(1-(1-e^{-1})m/L_B)\). For a sum of nonnegative mixed terms with scope at most \(a_*\), one can instead use the [row-coding bound](row-coding.md) if each actual erasure witness in its one-row slice obeys the span condition. That bound gives the acceptance estimate \(\exp(-m/(a_*L_B))\).

The frequency computation starts from the same column-syndrome formulation used in the [balanced syndrome construction](ordered-rank-two-balanced-guards.md#optimal-order-of-the-balanced-syndrome-space). The new step is the incidence bound from a shortest representation. It finds a light word inside the actual weighted support even when the surrounding code contains words with zero weight in the guard. Lean checks the finite replacement inequality. [Lean](MinimalSyndromeExchange.lean) · [Audit](minimal-syndrome-exchange-audit.log)

## Minimum possible support

For any nonzero degree-at-most-\(B-c\) real multilinear polynomial, support size is at least \(2^c\). At equality the support is a binary affine flat. An elementary induction proves both assertions. For a coordinate the polynomial depends on, the difference between its restrictions is nonzero of degree at most \(B-c-1\), hence its support has size at least \(2^c\) in width \(B-1\). Every nonzero value of the difference occurs under a nonzero value in at least one restriction. Equality forces disjoint restriction supports and makes the support of their difference an affine \(c\)-flat by induction. If both restrictions are nonzero, each has at least \(2^{c-1}\) points and each must attain that minimum. For \(c\ge1\) their supports are then disjoint affine hyperplanes of the same \(c\)-flat, and so are parallel. Their lift is the graph of an affine bit on the flat. If one restriction vanishes, the lifted support lies in the other coordinate face and is an affine flat by the difference case. An irrelevant coordinate doubles the support size and adds a free affine dimension. The base cases are a nonzero constant and \(c=0\), where support size one is the equality case.

Applied to a nonnegative guard with \(g(0)>0\), equality means a linear support of dimension \(r=c=t\). The latent Fourier support is then only the zero frequency, so \(g\) is constant on its support. The column-incidence argument gives \(|a_i|\le1\), so each raw column is zero or one of the \(c\) distinguished basis types. Each basis type has odd multiplicity because their sum is the full-ones syndrome. Thus every minimum-support guard is a positive constant times the indicator of a repetition code on disjoint odd blocks, with any unused positions fixed zero.
