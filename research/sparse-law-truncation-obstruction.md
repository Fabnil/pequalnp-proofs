# Sparse activation cannot by itself make a hard law for threshold covers

Take an \(m\times B\) Boolean table with row weights \(w_i\), and let \(2\le s\le B\) be even. The integer row penalty
\[
 Q_s(w)=\sum_{j=0}^{s}(-1)^j\binom{w}{j}
\]
equals one at \(w=0\), and equals \(\binom{w-1}{s}\) for positive integer \(w\) by the alternating binomial partial-sum identity. Hence it is nonnegative, and vanishes exactly on weights \(1,\ldots,s\). Since \(\binom{w_i}{j}\) on Boolean inputs is the sum of the size-\(j\) square-free monomials in row \(i\), the sound score \(1-\sum_i Q_s(w_i)\) has degree \(s\), coefficient norm at most \(1+m2^B\), and accepts every table whose weights lie in \(1,\ldots,s\). The score and exact sign condition are checked in Lean at the level of integer weights. [Lean](TruncatedBinomialGuard.lean) · [Audit](truncated-binomial-guard-audit.log)

This gives a no-go condition for a proposed hard law on no-empty tables, with no assumption of independence. Suppose \(1\le h<d\le B\) and each fixed set of \(h+1\) cells in a single row is all ones with probability at most \(\varepsilon\). The smallest even \(s\ge h\) is at most \(d\). A union bound shows that this one degree-\(s\) guard accepts with probability at least
\[
 1-m\binom B{h+1}\varepsilon .
\]
Indeed, if the event quantified by the union bound fails, every row has weight at most \(h\) and remains nonempty. At \(m=2^B\), the norm is polynomial in the \(mB\) raw bits. In particular, a uniform bound \(\varepsilon=2^{-\omega(B)}\) strong enough for a degree-truncation argument based on absolute coefficient norm and suppression of every degree-\((h+1)\) monomial makes the positive law easy for a permitted threshold. This remains true for correlated rows or random restriction choices. A bound adapted to the signs or supports of the terms in a specific score is a different hypothesis.

For example, if rows have common law \(\operatorname{Bernoulli}(p)^{\otimes B}\) conditioned to be nonzero, then for a fixed \((h+1)\)-subset the activation probability is at most \(p^h\), since the conditioning event has probability at least \(p\). Whenever \(h\ln(1/p)-\ln m-B\ln 2\) grows to \(+\infty\), the explicit guard accepts almost all positive tables. This includes strongly sparse product laws at the truncation parameters needed for uniformly superpolynomial activation suppression.
