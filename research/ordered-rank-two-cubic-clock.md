# Three raw reads still require an exponential rank-two clock

Use the two saturated unit shifts on \(\{0,\ldots,N\}\) and forbid state \(N\) at the final layer. Fix the horizon \(T\), nonempty start set, and probe \((t,a)\), independently of all \(mB\) entries of an \(m\)-row table. At every fixed address a decoder makes at most three adaptive reads of individual entries, with arbitrary computation on the address and answers. On every table require safety and full product rank at least two. Require every coherent cut to label the probe by one if the table has an empty row and by zero if every row is nonempty.

**Theorem.** There are absolute constants \(c>1\) and \(\eta>0\) for which \(t\ge\eta c^m\) whenever \(B\ge512\) and \(m\ge 2^{511}\). The chain size is arbitrary. Therefore with \(m=2^n\) and \(B\ge512\), the clock needs \(\Omega(2^n)\) address bits. The same exponential lower bound holds for the opposite polarity, with \(T-t+1\) in place of \(t\) and \(B\ge16\).

## Reduction to sound cubic inequalities

Let \(P_i\) be the signed height at time \(i\), let \(z=P_T,\ q=a-P_t\), and let \(s\) be the largest start. Put \(A=q+z-N\) and \(R=q-s\). Each letter is a degree-at-most-three polynomial on the raw Boolean cube: express it as a signed sum of leaf indicators of its three-read decision tree. Each height and difference of heights therefore has that degree as well.

As in the [two-read argument](ordered-rank-two-quadratic-clock.md), two facts from the [rank-two cut geometry](OrderedRankTwoProbeCertificates.lean) yield a cover of the no-empty tables:

- The sound residual certificate is \(A\ge 0\) and \(R>0\).
- The \(t\) other sound certificates are \(Q_i=q+P_i-N>0\), \(0\le i<t\).

In detail, forced zero entails \(A\ge0\) and either \(R>0\) or some \(P_i>z\) before \(t\). In the latter case \(Q_i=A+P_i-z>0\). On every table with an empty row the probe is reachable, so its shifted state is at most the upper clipping endpoint \(N-\max_{i\le t}P_i\). This gives \(Q_i\le0\) independently of \(A\). The residual is sound by the forced-zero criterion. The degree of the scores is the only use of the decoder bound.

## A cubic moment trade with a same-set lower bound

For now keep \(k\) active bits in each row, fix every other bit to zero, and put
\[
G=\mathbb F_2^{km},\qquad
\mathcal U=(\mathbb F_2^k\setminus\{0\})^m,\qquad p=1-2^{-k}.
\]
Suppose \(f:G\to\mathbb R\) is represented by a polynomial of degree at most three and \(f\le0\) outside \(\mathcal U\). Write \(S=\{X:f(X)>0\}\) and \(\alpha=|S|/|\mathcal U|\).

Sample a uniform raw table \(X\). Independently for each bit \(b\), choose a type \(d_b\), with \(d_b=0\) of probability \(1/2\) and each \(d_b\in\{1,2,3,4\}\) of probability \(1/8\). Make sixteen raw tables, indexed by \(v\in\mathbb F_2^4\), by setting
\[
 X_v[b]=X[b]+v_{d_b},\qquad v_0=0.
\]
For fixed \(X,d\), each original raw coordinate in \(f(X_v)\) is a literal in one of the four variables of \(v\), or a constant. The degree is still at most three, so every monomial misses a variable. Alternating over that variable yields
\[
 \sum_{|v|\ {\rm even}}f(X_v)=\sum_{|v|\ {\rm odd}}f(X_v).
\tag{1}
\]

The following probability is the point of the random types:
\[
 \Pr[\,X_v\in S\ \text{for all even }v\,]\ \ge\ (|S|/|G|)^8.
\tag{2}
\]
To see this, condition on the mask \(M=\{b:d_b\ne 0\}\) and the values of \(X\) outside \(M\). At the four even vertices of the form \(v=(u,w,u+w,0)\), the active bits are a uniform affine parallelogram. Indeed, the type at each active bit is uniform on the four nonzero types, which contribute precisely the four linear forms \(u,w,u+w,0\). The two direction bits of this parallelogram are consequently independent fair bits at each active coordinate. The four other even observations are the active complements of the first four, obtained by adding \((1,1,1,1)\) to their labels.

With the mask and inactive values fixed, let \(g(y)\) indicate that both the table with active vector \(y\) and the table with its active complement are in \(S\). The probability all four parallelogram points pass \(g\) is at least \((\mathbb E_y g(y))^4\). This follows by conditioning on one direction and applying Cauchy–Schwarz to the squared two-point correlation, as in the two-read argument. Jensen's inequality on the mask and inactive values gives a lower bound \((\mathbb E_{M,X}g(X|_M))^4\). Before conditioning, the original table and its active complement are independent uniform tables. The mask is an independent fair bit at each coordinate. Thus this last lower bound is \((|S|/|G|)^8\), proving (2). The random mask and the affine parallelogram are both used in this step.

## Upper bound on any sound cubic certificate

For a raw row, every observation is a uniform \(k\)-bit vector. Two distinct even observation indices differ in at least two of the four type positions. The probability that both bits in a fixed coordinate are zero is at most \((1/2)(1-2/8)=3/8\). The first two inclusion–exclusion terms show that the probability all eight even rows are nonzero is at most
\[
 1-8\cdot 2^{-k}+28(3/8)^k .
\]
Fix a designated odd vertex \(w\). The probability that all eight even rows are nonzero and \(X_w\) has a zero row is at least
\[
 \gamma_k=2^{-k}\bigl(1-4(7/8)^k\bigr).
\]
For this subevent it suffices that all four active types occur in the row and \(X_w\) is zero there. The first event has probability at least \(1-4(7/8)^k\). Given the types the second event fixes the uniformly random base row and has probability \(2^{-k}\). Every even index differs from \(w\) in at least one type, so none of its rows is zero on this event.

Define
\[
 \beta_k=1-8\cdot 2^{-k}+28(3/8)^k-\gamma_k,\qquad
 \rho_k=\frac{\beta_k}{(1-2^{-k})^8}.
\]
For \(k\ge16\) we have \(0<\rho_k<1\). In fact \(28(3/4)^k+4(7/8)^k<1\) at \(k=16\) and decreases thereafter. Hence \(\beta_k<1-8\cdot 2^{-k}\le(1-2^{-k})^8\), with \(\beta_k\ge 1-9\cdot 2^{-k}>0\).

The row experiments are independent. The probability that eight even tables are in \(\mathcal U\) and a designated odd table is also in \(\mathcal U\) is at most \(\beta_k^m\). If all eight even observations are in \(S\), their sum of \(f\) is positive and (1) implies some odd observation lies in \(\mathcal U\). The union bound over the eight odd labels and (2) now give
\[
 \alpha^8 p^{8m}\le 8\beta_k^m,\qquad
 \alpha\le 8^{1/8}\rho_k^{m/8}.
\tag{3}
\]
More generally, distinct fixed active widths \(k_j\ge16\) in the individual rows give \(\alpha\le8^{1/8}\prod_{j=1}^m\rho_{k_j}^{1/8}\). All probability comparisons are rowwise and the lower bound (2) holds for an arbitrary set on the resulting Boolean cube.

## Residual start certificate and the prefix bound

Let \(k=512\) and \(r=2^{k-1}\). Use active width \(k\) for \(r\) reserved rows, and width \(16\) elsewhere. Index the reserved rows by the odd \(w\in\mathbb F_2^k\), and substitute the row vector \(y+w\) into row \(w\). Each entry is a literal in \(y\), and an even \(y\) makes all these rows nonzero. For odd \(y\) the row indexed by \(y\) is zero.

Fill the remaining rows uniformly and independently with nonzero vectors. If the residual failed on less than
\[
 \delta=\frac{1}{r(2^k-1)^r}
\tag{4}
\]
of the full nonempty product domain, some common filling would make it accept every even \(y\). For each fixed even \(y\), conditioning on all \(r\) prescribed row values costs the probability factor \((2^k-1)^r\), and there are \(r\) even inputs. Soundness would make this same filling reject every odd \(y\). The residual would express parity as an intersection of two cubic polynomial threshold functions (PTFs). The scores remain cubic under literal substitution, and integer weak/strict thresholds can be made strict by half-integer shifts.

Here is an explicit obstruction for \(k=512\). If \(I_d(n)\) denotes the largest average sensitivity of an \(n\)-bit degree-at-most-\(d\) PTF, the [combinatorial sensitivity argument](https://theoryofcomputing.org/articles/v010a001/) gives the estimates
\[
 I_1(n)\le \sqrt n,\qquad
 I_d(n)^2\le n+n I_{d-1}(n-1).
\tag{5}
\]
For the precise constant in (5), use sign variables \(x_i\) and let \(G_i\) be the sign of the coefficient of \(x_i\) in the score polynomial. It is a degree-at-most-\((d-1)\) PTF independent of \(x_i\). The contribution of \(i\) to sensitivity is \(\mathbb E[F x_iG_i]\), where \(F\) is the original sign function. Cauchy–Schwarz bounds the square of the sensitivity by \(\mathbb E(\sum_i x_iG_i)^2\). Each diagonal term is one. Conditional on variables other than \(i,j\), an off-diagonal term is \((D_jG_i)(D_iG_j)\), where \(D\) is a half difference. Its expectation is at most \(I_j(G_i)\). For the linear base case the \(G_i\) are constants and the off-diagonal terms vanish. Both arguments allow fixed conventions at tied scores.

Now \(I_2(511)\le\sqrt{511+511\sqrt{510}}<127\), since \(\sqrt{510}<23\) and \(511\cdot24<127^2\). Thus \(I_3(512)^2<512+512\cdot127=256^2\). The intersection can change on a coordinate flip only if one of its inputs changes and hence has sensitivity at most \(2I_3(512)<512\). Parity has sensitivity 512. This proves the residual failure lower bound (4).

The residual and the \(t\) peak tests cover all nonempty tables. The fraction \(\delta\) failing the residual is covered by peak tests, each of density at most \(8^{1/8}\rho_{16}^{(m-r)/8}\rho_k^{r/8}\) by (3). Therefore
\[
 t\ \ge\ \frac{\rho_{16}^{-(m-r)/8}\rho_{512}^{-r/8}}
 {8^{1/8}r(2^{512}-1)^r},\qquad B\ge512,\quad m\ge r=2^{511}.
\]
For the opposite polarity the forced-one suffix criterion gives only the globally sound certificates \(-A>0\) and \(P_j-z>0\) for \(t\le j<T\); the last index \(T\) always gives equality. They cover the no-empty tables with no residual intersection. Equation (3) with \(k=16\) then gives \(T-t+1\ge8^{-1/8}\rho_{16}^{-m/8}\).

The prefix bound also allows deterministic preprocessing making \(\ell\) raw reads before fixing the graph parameters, with three further raw reads per fixed letter address. Fix a preprocessing transcript on a table with no empty row and freeze the touched rows. The bound then applies with the number of untouched rows in place of \(m\), provided that number is at least \(r\). The result is a statement about raw table access.

Lean checks the clipping and cut certificates, the equality (1) for every cubic score, and the even-vertex pairing used in (2). It also checks that the active types correspond bijectively to the two direction bits. The probability estimates, sensitivity bound and asymptotics are proved in the text. [Lean moment identities](CubicMomentTrade.lean) · [Axiom audit](CubicMomentTrade.audit.log)

## Why the same samples stop at degree three

Fix the base table and the coordinate types, and let \(\mu\) be uniform on the eight even observations, with multiplicity. Every probability distribution on raw tables matching its moments through degree four is supported on those even observations. Degree one moments fix the inactive bits. Degree two moments fix equality or complementation between each active bit and a representative of its type. Indeed the product of their two signs \(1-2x\) has constant expectation \(1\) or \(-1\), which forces that relation on every table with positive probability. If a type is absent, any assignment to the represented types extends to an even vertex. If all four types occur, the product of the four representative signs, after accounting for the fixed base bits, is always one. Matching this degree-four moment forces the same even parity. Together these constraints characterize the support of \(\mu\).

In particular, when all eight even observations have no empty row, replacing the odd observations with any other moment-matching distribution of degree four cannot produce an empty row. Extending the clock lower bound to four reads requires a different choice of positive observations or a different certificate bound.
