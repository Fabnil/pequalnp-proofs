# A distribution-free barrier to truncating whole-column terms

Let \(U\) be the set of \(m\times k\) raw Boolean tables with no empty row, with \(m\ge1\) and \(k\ge2\). Player \(j\) sees all columns except \(j\). For a finite signed measure \(\xi\) on the tables, put
\[
 \tau=\xi(U)>0,\qquad M=\|\xi\|_1,\qquad
 \nu=|\xi|/M,\qquad
 \Delta=\max_{C}|\xi(C)| ,
\]
where \(C\) ranges over cylinder intersections. The measure need not have a product structure, and its signs need not be determined by the number of empty rows. Let \(\operatorname{tr} P\) discard every monomial of a multilinear score \(P\) that uses at least one variable in every column.

**Theorem.** With \(\epsilon=\max_i\Pr_\nu[X_i=\mathbf1]\), one has
\[
            4^k\Delta\ \ge\ \tau-Mm\epsilon .                 \tag{1}
\]
Also, for every fixed raw coordinate \(x\), at least one of the three fixed sound scores
\[
        P_0=1-R,\qquad P_1=x-R,\qquad P_2=1-x-R,
        \qquad R(X)=\#\{i:X_i=0\},
\]
satisfies
\[
        \frac M\tau\Pr_\nu\bigl([P_j>0]\ne[\operatorname{tr}P_j>0]\bigr)
         \ \ge\ \frac{1-4^k\Delta/\tau}{4}.                   \tag{2}
\]
Their degree is \(k\), their coefficient norm is \(O(m2^k)\), and all three accept some no-empty tables. If \(k\) is odd, \(P_0\) alone satisfies the same estimate with denominator \(1\).

When \(k=O(\log m)\) and \(\Delta/\tau\) is superpolynomially small in \(m\), (1) gives \((M/\tau)\epsilon\ge1/(2m)\) eventually. Therefore a uniform truncation analysis based only on the coefficient norm and the maximum absolute-law activation probability of a discarded monomial cannot supply superpolynomially small error after all-yes normalization. Since the scores in (2) are independent of \(\xi\), restricting that analysis to sound scores also leaves a worst-case error of constant order. The statement applies in a degree-bounded model when the allowed degree is at least \(k\), as in an attempted reduction from fewer than \(B\) reads to a substantially smaller effective number of players.

## Finite algebra and proof

Define the adjusted count
\[
 S(X)=R(X)-(-1)^k\#\{i:X_i=\mathbf1\}.
\]
The monomial using all \(k\) columns in \(\prod_j(1-X_{ij})\) is exactly \((-1)^k\prod_j X_{ij}\). Thus \(S=\operatorname{tr}R\). Every surviving monomial can be assigned to a player who sees it, so \(S\) is a sum of \(k\) local integer functions. The same conclusion follows by telescoping each product difference \(\prod_j(1-X_{ij})-\prod_j(-X_{ij})\), using the constant difference \(1\) in the factor at the player who misses it. [Lean](CountPatternProtocol.lean) · [Audit](count-pattern-protocol-audit.log)

Write \(E=[S=0]\). Use an integer modulus \(L>2m\); \(E\) is the uniform Fourier average of \(\exp(2\pi i aS/L)\) over residues \(a\). Each summand is a product of \(k\) local complex phases of magnitude one. Split each phase into four nonnegative functions taking values in \([0,1]\), corresponding to the positive and negative real and imaginary parts. A product of \(k\) such functions is an average of cylinder indicators, by independently taking their level sets, so its \(\xi\)-integral has absolute value at most \(\Delta\). Expanding the \(4^k\) terms and averaging the phases gives \(|\xi(E)|\le4^k\Delta\). This is the standard exact-sum reduction. [Details of the reduction](ordered-rank-two-nof-clock.md)

Outside the event that some row is all ones, \(S=R\), so \(E=1_U\). Hence
\[
 \tau-4^k\Delta\le \xi(U)-\xi(E)
       \le M\Pr_{\nu}[\exists i:X_i=\mathbf1]\le Mm\epsilon ,
\]
which proves (1).

For any integer \(n\) and any bit \(x\),
\[
 2[1-n>0]-[x-n>0]-[1-x-n>0]=[n=0].
\]
For \(n<0\) all three thresholds are positive. At \(n=0\) the first threshold and exactly one of the others are positive. For \(n>0\) each is nonpositive. Applying the identity with \(n=R\) and \(n=S\) expresses \(1_U-E\) as a signed sum of the three threshold changes. Integrating against \(\xi\) and bounding each change by its absolute-law error gives (2). For odd \(k\), \(S=R+\#\{i:X_i=\mathbf1\}\) is nonnegative and \(E=[\operatorname{tr}P_0>0]\), yielding the stronger one-score estimate. Lean checks the exact threshold identity. [Lean](CountPatternProtocol.lean)

## One-score obstruction for arbitrary locally additive approximations

Suppose \(T(X)\) is any sum of local integer scores with \(|T|\le W\), where \(W\ge1\) is an integer. Its strict sign is the indicator of the interval \(\{1,\ldots,W\}\) modulo \(L=2W+1\). The Fourier coefficients of this periodic indicator satisfy
\[
 |\widehat f(0)|=\frac WL,\qquad
 |\widehat f(a)|\le\frac{1}{L|\sin(\pi a/L)|}
       \le\frac{1}{2\min(a,L-a)}\quad (1\le a<L).
\]
The first inequality for a nonzero coefficient follows from the geometric sum. The second follows from the concavity of sine on the half period. Consequently \(\sum_a|\widehat f(a)|\le1+\sum_{j=1}^W 1/j\). Applying the phase estimate term by term gives
\[
 |\xi(T>0)|\le 4^k\left(1+\sum_{j=1}^W \frac1j\right)\Delta.
\]
As \(P_0>0\) is exactly \(U\), this gives a one-score obstruction for any such approximation to \(P_0\), whether obtained by truncation or by another transformation:
\[
 \frac M\tau\Pr_\nu\bigl([T>0]\ne[P_0>0]\bigr)
 \ \ge\
 1-4^k(1+H_W)\Delta/\tau,\qquad H_W=\sum_{j=1}^W\frac1j.
\]
For truncation itself take \(T=1-S\) and \(W=2m+1\). This bound works for both parities of \(k\), at the cost of the harmonic factor.

The obstruction concerns uniform score-by-score approximation by locally additive thresholds followed by a correlation estimate with the same signed law. A method exploiting the actual structure of a threshold cover or a reduction that changes the raw input and the local views is outside the theorem.
