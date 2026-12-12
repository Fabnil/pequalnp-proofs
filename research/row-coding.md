# A coding bound for mixed-row zero certificates

Consider \(m\) rows of \(B\) Boolean bits. A certificate is sound if its acceptance implies that every row is nonzero. A local penalty has a public scope \(S\) of rows and is a nonnegative real function on those rows. It has row degree at most \(d\) if each restriction to one row, with the other rows in \(S\) fixed, is a real multilinear polynomial of degree at most \(d\). A certificate accepts when a sum of its local penalties is zero. Thus every local penalty vanishes at an accepted table. No sparsity assumption is needed on the graph of pairs of rows used together by these penalties.

Let \(\rho\) be the law from [the truncated-deficit bound](row-additive-threshold-truncation.md): an equal mixture of the uniform nonzero row law and the uniform nonzero law on \(\{x:||x|-B/2|>\sqrt{B\log B}\}\). For absolute sufficiently large \(B\) and \(1\le c\le B\), put
\[
 \eta(B,c)=\max\left\{\frac{1}{2^{B+1}}\left\lfloor
 \frac{(c-1)\log B}{16\log(2+(c-1)\log B)}\right\rfloor,
 \frac{2^c-1}{2(2^B-1)}\right\} .
\]
Every nonnegative row polynomial of degree at most \(B-c\) which is positive at zero is positive on a set of \(\rho\)-mass at least \(\eta(B,c)\). For the first term, normalize the value at zero to one and apply the truncated-deficit bound. For the second term, a nonzero degree-at-most-\(d\) multilinear polynomial on \(B\) bits has support size at least \(2^{B-d}\). To see this, pick a variable on which it depends and take the difference of its two restrictions. The nonzero difference has degree at most \(d-1\). Each input in its support gives at least one supporting input of the original polynomial. Induction, and doubling for an irrelevant variable, give the count. At most one word of the support is zero.

The uniform odd-row law also gives a pointwise exclusion bound \(2^{c-B}\) in place of \(\eta(B,c)\). Indeed, a nonzero signed measure on a Boolean cube that annihilates every monomial of degree at most \(t\) has at least \(2^t\) points of each sign. For \(t=0\) this is zero total mass. Otherwise choose a coordinate separating two support points. Both fiber restrictions are nonzero and annihilate monomials through degree \(t-1\), as is seen by multiplying by the bit or its complement. Induction adds the support counts. Apply this to \((-1)^{|x|}p(x)\) with \(t=c-1\) for a nonnegative row polynomial \(p\) of degree \(B-c\), positive at zero. Its negative support lies on odd rows. The odd-law bound is sharp for the indicator of a \(c\)-dimensional coordinate subcube through zero.

## The product-law coding inequality

Let \(A\) be a subset of a finite product space with product measure \(\mu\). Assume that for every \(x\in A\) in the support of \(\mu\) and every coordinate \(i\), a finite set \(S_i(x)\) containing \(i\) has the following property. Among extensions in \(A\) agreeing with \(x\) on \(S_i(x)\setminus\{i\}\), the allowable values in coordinate \(i\) have marginal mass at most \(1-\delta_i(x)\). Then
\[
 \sum_{x\in A}\mu(x)\exp\!\left(\sum_i
       \frac{-\log(1-\delta_i(x))}{|S_i(x)|}\right)\le 1 .       \tag{1}
\]
All logarithms in this formula are natural. Only positive-mass \(x\) need appear, so \(\delta_i(x)<1\).

Fix a reveal order and at each step sample the next coordinate from its marginal law restricted to values which permit an extension in \(A\) of the prefix. Along a positive-mass \(x\in A\), this process assigns probability \(\mu(x)\) times the product of the reciprocals of the allowed masses. If coordinate \(i\) is last in \(S_i(x)\), its allowed mass is at most \(1-\delta_i(x)\), even if the rest of the prefix imposes further requirements. For a uniform random permutation, the last event has probability \(1/|S_i(x)|\). Jensen's inequality gives the exponential in (1) as a lower bound on the average probability ratio for this \(x\). Sum over \(A\); the decoder has total mass at most one. This is the product-measure version of the last-variable argument in the [Satisfiability Coding Lemma of Paturi, Pudlák and Zane](https://cjtcs.cs.uchicago.edu/articles/1999/11/contents.html). The decoder is a counting device and can use full extendibility in \(A\), without any computational assumption about testing extendibility.

Lean checks the corresponding average-log statement for a finite reveal tree with common row law. The sum over accepting leaves of their product weights times their cumulative negative log allowed mass is at most \(-\mu(A)\log\mu(A)\). Averaging over the orders gives the same uniform bounds used below. The pointwise exponential form (1) and the witness choice are proved in the text. [Lean](FiniteRevealEntropy.lean) · [Audit](finite-reveal-entropy-audit.log)

For a sound zero certificate and accepted table \(x\), erase row \(i\). The total penalty is then strictly positive. Some penalty with \(i\) in its scope becomes positive, since all penalties were zero at \(x\). Freeze the other rows of this penalty to their values in \(x\). Its restriction in row \(i\) is nonnegative and positive at zero. If its row degree is at most \(B-c\), the set of forbidden nonzero alternatives has \(\rho\)-mass at least \(\eta(B,c)\), regardless of the other rows outside the scope. This supplies \(S_i(x)\) and \(\delta_i(x)\) for (1).

If every penalty has scope of size at most \(a\) and row degree at most \(B-c\), the accepted set of a single certificate therefore has \(\rho^{\otimes m}\)-mass at most
\[
 (1-\eta(B,c))^{m/a}.
\]
In particular a cover of the nonempty tables by such sound certificates requires \(\log_2 s\ge(m/a)\log_2(1/(1-\eta(B,c)))\). This uses the same law for every certificate. For \(c=2\) the main term in the lower bound is \(\Omega(m\log B/(a2^B\log\log B))\).

## Removing the scope factor for one-row erasure terms

Suppose each penalty has total raw degree at most \(B-c\), and for each penalty with scope \(S\) there is one designated row \(i\in S\) such that the penalty vanishes identically if any row in \(S\setminus\{i\}\) is zero. Such a penalty can witness erasure only of its designated row. Its multilinear expansion has at least one bit from every nondesignated row in each nonzero monomial. Thus after those rows are fixed, the degree in the designated row is at most \(B-c-(|S|-1)\). One can replace the designated-row assumption by this same slice-degree bound for the actual erasure witnesses.

In (1), a witness of scope size \(a_i\) now contributes at least \(-\log(1-\eta(B,c+a_i-1))/a_i\). For \(c=2\), this is \(\Omega(\log B/(2^B\log\log B))\) uniformly in the scope size of every usable witness. If \(a_i\le2\log_2\log_2 B\), use the first term of \(\eta\), whose numerator grows linearly in \(a_i\) up to the logarithm in the denominator. If \(a_i>2\log_2\log_2 B\), use the support-size term and monotonicity of \(2^{a_i}/a_i\). A penalty with \(c+a_i-1>B\) cannot be such a witness since its required nondesignated bits would exhaust the degree. Consequently \(\log_2 s=\Omega(m\log B/(2^B\log\log B))\) for covers of this form, with no scope factor. The [row-local weighted clock](ordered-rank-two-anti-hadamard-guards.md) attains the order up to logarithmic address overhead.
