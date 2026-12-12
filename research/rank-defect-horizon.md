# Rank defect and horizon for a forced ordered cut

Let a raw Boolean table have \(m\ge 1\) rows and \(B\ge 1\) columns. Write \(U\) for the property that every row is nonempty. Consider a safe word of public length \(T\) over the two saturated unit shifts on \(0,\ldots,N\), with a public nonempty set of starts, terminal forbidden state \(N\), and one public probe. Assume full product rank at least two on every table and that the probe label in every coherent cut specifies \(U\). At each fixed address a decision tree can make at most \(d\) adaptive reads anywhere in the raw table and chooses one shift for the whole chain. Define
\[
 H=\max_X \bigl(N+1-\operatorname{rank}(\text{product on }X)\bigr).
\]
Put \(J=1\) when the forced label is one on \(U\) or when \(N>2H\), and put \(J=2\) otherwise. Then \(D=JHd\) satisfies \(D\ge m\) and
\[
 B^m\ \le\ (T+1)\,\frac{4^m}{(2m)!}\prod_{i=0}^{m-1}(D^2-i^2)
 \ \le\ (T+1)\left(\frac{\mathrm e D}{m}\right)^{2m}.
 \tag{1}
\]
In the first polarity \(T+1\) can be replaced by the suffix length plus one; in the second it can be replaced by the probe layer plus one. At \(D=m\) the sharper bound is \(B^m\le T+1\), with the same window replacements.
When \(D=m+s\) and \(1\le s\le m\), the factor multiplying \(T+1\) in (1) can also be bounded by \((4\mathrm e^2 m/s)^s\).

For example, on square tables, polynomial or quasipolynomial horizon requires \(H=\Omega(m^{3/2}/d)\). A cap \(H=O(m/d)\) instead needs \(\log(T+1)\ge m\log m-O(m)\). This applies even though the [modular construction](modular-hash-clocks.md) has quasipolynomial horizon for \(d\ge C\log m\) with no rank-defect cap. With unrestricted horizon there are clocks of defect \(O(1+m/d)\) on square tables, by grouping one chosen cell per row in each certificate. This shows that proximity to the smallest possible defect forces a large horizon.

## Accepted singleton tables and real degree

Call a Boolean predicate \(F\) on the raw cube sound if it is zero on every table with an empty row. Let \(F\) have real multilinear degree at most \(D\). Every nonzero monomial in its unique Boolean multilinear polynomial meets every row. Indeed, setting a row to zero deletes precisely the monomials meeting it. The remaining polynomial computes zero on its Boolean cube, so all of its coefficients are zero by multilinear uniqueness. In particular if \(D<m\), then \(F=0\).

Under independent Bernoulli-\(q\) raw cells, the expected value \(P(q)=\mathbb E_q F\) is a polynomial of degree at most \(D\) in \([0,1]\) on the whole interval \([0,1]\). Its coefficient of \(q^m\) equals the number \(A\) of accepted tables with exactly one one in each row. This also follows from
\[
 P(q)=\sum_X F(X)q^{|X|}(1-q)^{mB-|X|},
\]
since all terms with \(|X|<m\) vanish and the potentially nonzero terms of weight \(m\) are precisely the singleton-row tables.

Apply the higher-derivative Markov inequality to \(P((x+1)/2)\) on \([-1,1]\). Its norm is at most one, hence its \(m\)-th derivative at \(-1\) has absolute value at most \(T_D^{(m)}(1)\), where \(T_D\) is Chebyshev. The endpoint derivative equals \(\prod_{i=0}^{m-1}(D^2-i^2)/(2m-1)!!\), as follows by differentiating the Chebyshev equation at 1. Rescaling and dividing by \(m!\) gives
\[
 A=\frac{P^{(m)}(0)}{m!}
 \le \frac{4^m}{(2m)!}\prod_{i=0}^{m-1}(D^2-i^2)
 \le \left(\frac{\mathrm e D}{m}\right)^{2m}.
\]
At \(D=m\), \(P(q)=Aq^m\), so \(A=P(1)\le1\). A nonzero sound Boolean predicate of degree \(m\) is exactly the AND of one fixed cell in each row. Its only possible nonzero monomials are transversals, and the coefficient of each is the zero or one value on its corresponding singleton table. [Higher-derivative Markov inequality](https://encyclopediaofmath.org/wiki/Markov-Bernstein-type_inequalities)

For \(D=m+s\), let \(Q(q)=P(q)/q^m\), a polynomial of degree at most \(s\) with \(Q(0)=A\). On \([a,1]\) its absolute value is at most \(a^{-m}\). The extremal inequality for Chebyshev extrapolation outside this interval gives
\[
 A\le a^{-m}T_s\!\left(\frac{1+a}{1-a}\right)
   \le a^{-m}\left(\frac{1+\sqrt a}{1-\sqrt a}\right)^s.
\]
With \(a=(1-s/(2m))^2\) and \(1\le s\le m\), the first factor is at most \(\mathrm e^{2s}\) and the second at most \((4m/s)^s\). This uses the order of vanishing at zero even when \(D\) is only slightly larger than \(m\).

The univariate reduction is related to degree versus block sensitivity. The order of differentiation here is \(m\), using the vanishing on every empty-row table. This controls the size of the accepted set of singleton-row tables for an individual sound certificate, which can then be added over an entire cover. [Nisan and Szegedy](https://web.vu.lt/mif/s.jukna/boolean/Nisan-Szegedy.pdf)

## From bounded rank defect to low-degree certificate indicators

The [finite-spectrum reduction](rank-defect-read-obstruction.md) gives a cover of \(U\) by at most \(T+1\) sound certificates. Each certificate is the intersection of at most \(J\) comparisons. Its comparison score is a public offset plus a difference between two fixed signed heights. This window difference belongs to \([-H,H]\), since before rank one the full rank defect is the signed height span. Its parity is fixed by the window length. Thus each score has at most \(H+1\) values over the whole input cube and has real degree at most \(d\), by expanding each letter's raw query tree. Lagrange interpolation of the pass indicator on the score's actual spectrum, followed by multiplication over the comparisons, gives a degree-at-most-\(JHd\) Boolean certificate. Multilinearization on the raw cube can only decrease degree.

Every singleton-row table is in \(U\), so at least one certificate is nonzero, proving \(D\ge m\). Sum the bound for \(A\) over the cover to get (1). The proof uses one uniform defect bound for all tables, including those with an empty row. An input-dependent bound only on the accepting tables would not bound the global score spectra.

## A limit of using only degree and soundness

For \(m=B=6^j\), take each row predicate to be the \(j\)-fold composition of Kushilevitz's six-input Boolean function that is fully sensitive at zero and has degree three. Its degree is \(3^j\) and it accepts every singleton row while rejecting the zero row. The product of these predicates over all rows is sound with \(D=m3^j\) and accepts all \(B^m\) singleton tables. Thus a bound of the form \(A\le(CD/m)^{\alpha m}\) for all sound Boolean predicates would need \(\alpha\ge\log_3 6\). Improving the exponent to one would require further structure of the clock certificates. [Kushilevitz's example and composition](https://arxiv.org/pdf/2101.08600)
