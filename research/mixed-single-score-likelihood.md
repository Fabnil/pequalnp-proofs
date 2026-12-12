# Mixed raw queries in one exact threshold for nonempty rows

Let \(U_m(X)=1\) if every row of a binary \(m\times m\) table \(X\) contains a one. Fix \(0<\delta<1/2\) and let \(d=\lfloor\delta m\rfloor\). Two product laws \(P_m,Q_m\) on the tables have the following properties.

1. \(P_m(U_m=1)=1\) and \(Q_m(U_m=1)\le\exp(-\tfrac12\ln^2m)\).
2. The answer transcript of every deterministic adaptive decision tree reading at most \(d\) raw bits has total variation distance at most \(m^{-(1-\delta)/\delta+o(1)}\) between these laws. The queries may switch rows at any step. The exponent error is uniform over the trees for fixed \(\delta\).

Consequently, suppose an integer score \(S(X)=b+\sum_j c_j f_j(X)\) satisfies \(S(X)>0\) exactly when \(U_m(X)=1\), where each \(f_j\) is bounded in \([-1,1]\) and evaluated by one of the trees above. Then

\[
\sum_j |c_j|\ge m^{(1-\delta)/\delta-o(1)}.
\]

For a real score, the same lower bound applies to \(\sum_j|c_j|/\gamma\) when the minimum score on a positive input is \(\gamma>0\). Scores formed by sums of unit signed terms pay at least this many terms. The conclusion applies to a single exact threshold.

## Row laws

Write \(r=(1-\delta)/\delta\), \(r'=(1-\delta/2)/(\delta/2)\), and \(d'=\lfloor d/2\rfloor\). Take \(\eta=\ln^2(m)/m\). The analytic witness and sampling-without-replacement transfer give one signed measure \(\mu\) on weights \(0,\ldots,K\), for \(K=O_\delta(\ln^2m)\), with \(\mu_0=\eta\), \(\|\mu\|_1\le1\), and signed count norms \(m^{-r+o(1)}\) and \(m^{-r'+o(1)}\) after sampling \(d\) and \(d'\) bits respectively. The proof uses \(\ln(1/\eta)=\Theta(\ln m)\) and works at the present value of \(\eta\). The witness before truncation is independent of the sampling rate. Choose the truncation constant large enough for both rates and apply the transfer at each rate. The construction starts from the lossy population recovery witness. [The single-score note](single-score-hypergeometric.md) · [Polyanskiy, Suresh and Wu, Proposition 9](https://proceedings.mlr.press/v65/polyanskiy17a/polyanskiy17a.pdf#page=13)

The untruncated generating function at \(1\) is \(\exp(-\Omega(\ln^2m))\), and the truncation error there is \(O_\delta(m^{-r'-2})\) with a sufficiently large truncation constant. Subtract the total mass from the atom at weight \(1\) and divide the signed measure by two. The corrected \(\mu\) still has the two count norm bounds and has \(\mu_0=\eta/2\), \(\|\mu\|_1\le1\), and total mass zero. Its Jordan masses are \(a=\|\mu\|_1/2\le1/2\).

Turn any weight law into an exchangeable row law by placing the ones in a uniformly random subset of the given weight. Let \(\rho\) be an exchangeable reference law on nonempty rows, constructed below. Define the probability laws on one row

\[
P=(1-a)\rho+\mu^-,\qquad Q=(1-a)\rho+\mu^+.
\]

Thus \(P\) is supported on nonempty rows and \(Q\) has empty-row mass \(\eta/2\). The table laws are \(P^{\otimes m}\) and \(Q^{\otimes m}\). For \(0\le q\le d\), denote by \(\epsilon_q\) the signed count norm of \(\mu\) at sample size \(q\). Sampling a uniformly random \(q\)-subset of a larger sample gives a stochastic map on its count. Therefore \(\epsilon_q\le\epsilon_{d'}\) for \(q\le d'\) and \(\epsilon_q\le\epsilon_d\) for \(q\le d\).

## Reference mass at every query scale

We need a constant \(c>0\) such that, for \(1\le q\le d\) and \(0\le j\le\min(q,K)\), \(\rho\) assigns the count \(j\) in a fixed \(q\)-subset probability at least

\[
\frac{c}{(K+1)(1+\log m)}.
\]

Use half the reference mass for a uniform singleton row. This gives probability at least \(1/4\) to the count zero. Split the other half equally over integers \(u=0,\ldots,\lceil\log_2 d\rceil\). In component \(u\), draw \(\theta\) uniformly from \([0,h_u]\), where \(h_u=\min(1,8(K+1)2^{-u})\). Draw independent Bernoulli\((\theta)\) bits and condition the component on a nonempty row. Conditioning can only increase the count probabilities for \(j\ge1\).

For the given \(q\), use \(u=\lceil\log_2 q\rceil\). If \(h_u=1\), the mixed binomial count probabilities before conditioning are \(1/(q+1)\), and \(q\le8(K+1)\). If \(h_u<1\), the count probability is the integral of \(\binom{q}{j}\theta^j(1-\theta)^{q-j}\) over \([0,h_u]\), divided by \(h_u\). The full integral over \([0,1]\) is \(1/(q+1)\). After normalization this integrand is the beta density with mean \((j+1)/(q+2)\le h_u/4\), because \(q>2^{u-1}\) and \(j\le K\). At least three quarters of its mass lies in \([0,h_u]\) by Markov's inequality. Since \(h_u(q+1)\le16(K+1)\), the component probability is at least \(3/(64(K+1))\). Multiplying by its mixture weight proves the claim.

## Likelihood along an adaptive path

For a prescribed answer string of length \(q\) queried at distinct positions of one row, the probability under either row law is the count probability divided by \(\binom qj\). Their difference has magnitude at most \(\epsilon_q/\binom qj\), and it is zero if \(j>K\). Since both row laws contain at least half the reference law, the relative difference in likelihood of any such string of positive probability is at most \(O((K+1)(1+\log m)\epsilon_q)\). Strings of zero probability under one law have zero probability under the other. For \(q=0\) the likelihood ratio is one.

Fix a path through a deterministic adaptive tree. Its event is the intersection of the specific raw bit answers prescribed on that path. A table agrees with those answers exactly when it follows the path. Repeated reads contribute only one constraint. Hence the probability of the path factors over the independent rows. Write \(q_i\) for its number of distinct positions queried in row \(i\). Since \(\sum_i q_i\le d\), at most one \(q_i\) exceeds \(d'\). The logarithm of the transcript likelihood ratio in absolute value is at most

\[
O((K+1)(1+\log m))\bigl(\epsilon_d+m\epsilon_{d'}\bigr)=m^{-r+o(1)},
\]

uniformly over the paths with positive probability. Here \(r'-r=1/\delta>2\). Exponentiating the ratio and summing over paths bounds total variation by \(m^{-r+o(1)}\). The same bound holds for randomized trees with any fixed independent seed law by conditioning on the seed.

Lean checks that fixing a realized adaptive path fixes exactly its raw answers, that its weight under a product law factors over the rows, and that the total read budget permits a single large row log-ratio term in the bound. The analytic witness, hypergeometric estimates and reference law estimates are given in text. [Lean](AdaptiveRowLikelihood.lean) · [Axiom audit](adaptive-row-likelihood-audit.log)

## Threshold consequence

Put \(L=\sum_j|c_j|\). A positive input and a nonpositive input both exist, so exactness gives \(|b|\le L\). Then \(\mathbb E_{P_m}S\ge1\) and

\[
\mathbb E_{Q_m}S\le 2LQ_m(U_m=1)\le 2L\exp(-\tfrac12\ln^2m).
\]

Indistinguishability of bounded tree outputs gives \(|\mathbb E_{P_m}S-\mathbb E_{Q_m}S|\le Lm^{-r+o(1)}\). Combining the inequalities proves the coefficient bound. For a real score replace the first lower bound by \(\gamma\).

For a bank of sound partial thresholds, an individual score can be negative on most of the support of \(P_m\) and can have negative expectation even when it accepts a substantial set. The expectation comparison above gives no lower bound on its acceptance probability in that case. Products of the terms can be evaluated by concatenating their decision trees, so bounding a moment of degree \(t\) uses the sampling bound for up to \(td\) queries and changes the exponent.

## A limit of arguments using only low moments of the scores

For large integer \(W\) and \(k<c\log W\) for a sufficiently small absolute \(c>0\), there are two laws on \(\{-W,\ldots,W\}^2\) with identical mixed moments of all total degrees at most \(k\). One is supported on \(\max(S_1,S_2)>0\) and the other is supported on \(S_1,S_2\le0\).

Map each point of either sign class to the vector of all monomials of total degree at most \(k\). If the two convex hulls of points in feature space were disjoint, strict separation would give a polynomial of degree at most \(k\) representing the sign of the disjunction on the score grid. Take the largest odd \(n\le W\) and substitute a sum of \(n\) signed bits for each score. Reflect the bits and change the polynomial sign to obtain a sign representation of the intersection of two independent majorities. This contradicts its \(\Omega(\log n)\) threshold degree. The convex hulls therefore intersect, and the two finite convex representations of an intersection point are the required laws. [Sherstov, Theorem 1.10](https://www.cs.cmu.edu/~odonnell/hits09/sherstov-threshold-degree-of-ltf-intersections.pdf#page=10)

The example concerns laws on score values. The lower bound for mixed raw trees controls sufficiently short products of the terms, which by itself yields only moment comparisons in this score description. Applying it to a bank with unbounded spectra would require information beyond those comparisons. A uniform bound on the number of attainable scores gives a separate way to handle banks by exact interpolation. [Rank defect and finite spectra](rank-defect-read-obstruction.md)
