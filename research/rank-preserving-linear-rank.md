# Rank-preserving exact padding at linear rank

Fix a finite field \(F=\mathbb F_q\) and an integer \(t_0\ge1\).
There is \(\rho_0=\rho_0(q,t_0)>0\) such that for every fixed
rational \(0<\rho<\rho_0\) the following construction is deterministic
and polynomial-time. Given \(A\in F^{m\times m}\), \(0\le s\le m\),
and integer \(0\le d\le m^2\), it outputs a matrix \(C\) of
power-of-two order \(N=\Theta(m^4)\) and sets \(r=\lfloor\rho N\rfloor\).
For every specified \(1\le t\le t_0\) and either exact Desk threshold
\(D=D_{r,t}(N)\), the resulting matrix satisfies
\[
                    R_r(C)=D+R_s(A)-d .
                    \tag{1}
\]
This holds for all sufficiently large \(m\) with the other parameters
fixed. The output is binary over \(\mathbb F_2\). Over other fields
the field-coded parts can contain values outside \(\{0,1\}\).

The two code anchors play different roles. A dense rank-\((r-s)\)
anchor leaves room for at most \(s\) exterior row directions of
small cross cost. A separate, much smaller rank-\(s\) anchor retains
the exact payload objective. The independence of those two charges
permits \(r\) to grow linearly with \(N\).

## Parameters and the sparse pad

Use a fixed \(\varepsilon=1/(2^{22}t_0)\), and let \(Q\) be the
least power of two at least \(2t_0/\rho\), so
\(2t_0/\rho\le Q<4t_0/\rho\). Choose \(\rho_0\) small enough that
\(\rho_0<1/16\), \(2\rho_0 4^{t_0}\le1\), and
\[
                    \log Q>16t_0\log q/\varepsilon^2
                    \tag{2}
\]
throughout \(0<\rho<\rho_0\). All logarithms in (2) are natural.
A further constant-size restriction on \(\rho_0\) for the dense
anchor is given below.

Take the least power of two \(N\) at least
\(\max\{(m+1)^4,2Q^2\}\). Set \(h=N/4,\ p=N/2,\ a=r-s\),
where for large \(m\) one has \(1\le a\le r\).
The remaining \(N/4\) positions hold the payload and its
small anchor. The two threshold conventions are
\[
\begin{aligned}
 D_+&=\min\left(\left\lfloor N(N-r)/4\right\rfloor,
              \left\lfloor Nt(N-r)/(2(r+1))\right\rfloor\right),\\
 D_-&=\left\lfloor (N/2)\min\left(\left\lfloor(N-r)/2\right\rfloor,
                         \left\lfloor t(N-r)/(r+1)\right\rfloor\right)
                   \right\rfloor .
\end{aligned}
\]
Admissibility follows from \(2r4^t\le2\rho N4^{t_0}\le N\).
For large \(m\), \(2t\le r+1\), so the second threshold term
applies in both roundings and
\[
   N/(8\rho)-N/2-1\le D_-\le D_+
        \le Nt_0/(2\rho)\le pQ.
        \tag{3}
\]
For the lower bound use \(r+1\le2r\), \(N-r\ge N/2\), and
the at most \(N/2+1\) loss from the two floors. For the upper
bound use \(r+1>\rho N\).

Tile the \(p\times p\) pad with disjoint \(Q^2\times Q^2\)
affine incidence blocks, whose rows are affine functions
\(x\mapsto ux+v\) over \(\mathbb F_Q\), columns are \((x,y)\),
and entries are one iff \(y=ux+v\). The divisibility
\(Q^2\mid p\) holds by the choice of \(N\).
Every row and column has weight \(Q\); rows in the same block
intersect in at most one one, and rows in different blocks
have disjoint supports. Trim arbitrary ones to the exact
required weight \(K=D-b-d\), where \(b\) is the small core
border baseline defined below. Since \(b=O_q(m^3)=o(N)\),
(3) gives \(0\le K\le pQ\) for large \(m\). Denote the pad by \(P\).

The global gain on \(P\) against every predictor of rank at most
\(r\) is at most \(3\varepsilon pQ\). For completeness,
take \(k=\lfloor\varepsilon Q\rfloor\), which is at least
\(\varepsilon Q/2\), and call a row high if its support gain
over zero exceeds \(2k-1\). If \(u_j\) is the number of high
rows in block \(j\) and \(H=\sum_j u_j\), count subsets choosing
at most \(k\) high rows from every block. The sequence
\(\log J_k(u)\), for \(J_k(u)=\sum_{i=0}^k\binom ui\), is
concave. Indeed \(J_k(u+1)/J_k(u)=1+J_{k-1}(u)/J_k(u)\);
for \(u\ge k\) each \(\binom ui/\binom uk\) with \(i<k\)
decreases with \(u\), and before that the ratio is two.
Hence the logarithm of the number of subsets is at least
\[
            (H/Q^2)\log\binom{Q^2}k
            \ \ge\ (Hk/Q^2)\log Q.
\]
If \(H\ge\varepsilon p\), then (2) implies this exceeds
\(r\log q\). Two different subsets therefore have the same
sum of predicted rows. Their difference gives a nonempty
linear dependence using at most \(2k\) rows in each block.
In any column in that dependence, the number of nonzero
predicted entries cannot be one. If at most one selected
true entry is one, its support gain is nonpositive. Otherwise
the gain is at most twice the number of unordered pairs of
selected true ones. The sum of gains is bounded by twice
the sum of pairwise intersections, at most \(2k-1\) per
row because of the block quotas. This contradicts the cutoff
on high rows. Thus \(H<\varepsilon p\), and the total gain is
at most \(H Q+(2k-1)p\le3\varepsilon pQ\). Actual Hamming gain
does not exceed support gain over any field.

## The exact exterior objective at rank \(s\)

Use the explicit constant-distance linear code from
[the polynomial-rank construction](rank-preserving-polynomial-rank.md).
For dimension \(u\ge1\), its length is \(h_0(u)\le C_q u\)
and its relative Hamming distance is at least \(1/8\).
It is built by concatenating field polynomial evaluations
with a short inner code constructed by conditional expectation.
The cases \(u=0\) below use no code.

Assume first \(s\ge1\). Repeat the \(s\)-dimensional code so its
length after repeating every column for all \(q\) labels \(\xi\in F\)
is \(h_c\ge2^{16}m^2\), choosing the least positive number of
repetitions with this property. Then \(h_c=O_q(m^2)\).
Let \(V_c\) be the generator matrix after these balanced copies,
and \(U_c=V_c^\mathsf T\). Use \(U_cV_c\) as the rank-\(s\)
small anchor. Both factors have nonzero coefficient weight
at least \(d_c=h_c/8\). In the border from any data row,
set the target entry for a copy with label \(\xi\) to \(\xi\).
Use the transpose for the border from the anchor to data.
All copies of each anchor factor are identical, so when the
anchor is exact, each set of \(q\) copies is given a single
predicted value by any rank-\(s\) factorization. It matches
exactly one target, irrespective of the value of that factor.
Thus the two border costs total
\(b=2m(q-1)h_c/q\le 2mh_c\). No restrictions on data coefficients
are needed, because the exterior rank bound is already \(s\).
Write \(B\) for the resulting payload-and-small-anchor block.

The deterministic upper bound \(R_s(B)\le b+R_s(A)\) follows
by extending a rank-at-most-\(s\) optimum on \(A\) with
\(U_c,V_c\). To prove equality, apply the
[clean-pivot restoration argument](deterministic-exact-padding.md).
Here are the bounds for this use, and for the pad below.
If the anchor cost \(E_c\) is at most \(d_c^2/(16s)\),
use cutoff \(T=4E_c/d_c\). Fewer than \(d_c/4\) anchor
rows and columns exceed it. The remaining rows of \(U_c\)
span, since a nonzero coefficient cannot be supported on
fewer than \(d_c\) coordinates. Choose \(s\) independent
low-error rows. They have errors in at most \(sT\le d_c/4\)
anchor columns. Excluding those and the high-error columns,
one can choose \(s\) independent remaining columns of \(V_c\).
The resulting pivot is clean and invertible. Normalizing
the factors by this pivot, at most \(sT\) anchor factors
on each side differ from their intended values. Restoring
them saves \(E_c\) and can create at most \(2msT\le E_c/2\)
extra border errors, preserving the payload. At \(E_c=0\)
there is nothing to restore. On the restored anchor the
border charge is \(b\), and the payload still has rank at most
\(s\). All these bounds apply to an optimum on \(B\),
because \(E_c\le b+m^2\le d_c^2/(16s)\) for large \(m\).

Next consider the exterior matrix \(C_{\rm ext}\) obtained
from \(\operatorname{diag}(B,P)\) by filling any remaining
positions outside those blocks with zero. A rank-at-most-\(s\)
prediction on \(P\) has gain at most \(2sQ^2\): keep only its
positive-support-gain rows, choose a basis of at most \(s\)
among them, and note that each such basis vector weighs less
than \(2Q\). The union of basis supports contains all kept
supports and at most \(2sQ\) columns. The true pad has at most
\(Q\) ones per column, which bounds the kept gain by \(2sQ^2\).

In an optimum of rank at most \(s\) on \(C_{\rm ext}\), compare
with a prediction attaining \(b+R_s(A)+K\) by zeroing the pad.
The anchor errors satisfy \(E_c\le b+m^2+2sQ^2\le d_c^2/(16s)\)
for sufficiently large \(m\). This uses \(h_c\ge2^{16}m^2\),
\(s\le m\), and fixed \(Q\). A clean pivot exists as above.
In that gauge, every active pad row has a nonzero coefficient
vector and agrees with its predicted anchor codeword on all
but at most \(sT\) anchor columns. It thus costs at least
\(3d_c/4\) cross errors. Active pad columns have the same
charge in the other strip. Any nonzero pad predictor has
gain at most \(Q\) times the smaller active count, which
cannot pay the cross charge. As the \(B\) cost is at least
\(b+R_s(A)\), a nonzero pad predictor would contradict
optimality. We conclude that
\[
                  R_s(C_{\rm ext})=b+R_s(A)+K .
                  \tag{4}
\]
When \(s=0\), take \(B=A\), \(b=0\), and no exterior anchor.
Then (4) follows by comparison with the only rank-zero matrix.

## The dense anchor and the exterior rank charge

Construct the dimension-\(a\) code above of length
\(h_0(a)\le C_q a\). Impose \(C_q\rho_0\le1/8\) so
\(h_0(a)\le h/2\). Repeat its coordinates
\(\lfloor h/h_0(a)\rfloor\) times and pad to length \(h\) with
zero columns. Let \(V\) be this generator and \(U=V^\mathsf T\).
Use \(UV\) as the dense anchor. It has rank \(a\), and the
nonzero coefficient weights of either factor are at least
\(d_*=h/16=N/64\). This uses that the repetitions cover at
least half of the intended length.

Form \(C=\operatorname{diag}(UV,C_{\rm ext})\), with zero
cross strips. The direct-sum upper bound is \(R_s(C_{\rm ext})\).
For any optimum \(Y\) of rank at most \(r\), let \(E_A\) denote
its dense anchor error. Its exterior cost on \(B\) is
nonnegative, and its cost on \(P\) is at least
\(K-3\varepsilon pQ\). Thus by (4)
\[
   E_A\le b+m^2+3\varepsilon pQ
        \le o(N)+6\varepsilon t_0 N/\rho
        < \frac{N}{65536\rho}\le \frac{d_*^2}{16a}
\]
for sufficiently large \(m\). The final numerical constant uses
\(d_*=N/64\) and \(a\le\rho N\).

Now choose \(a\) independent intended anchor rows with at
most \(T=4E_A/d_*\) errors per row. This is possible because
fewer than \(d_*/4\) rows are above the cutoff and nonzero
coefficient vectors of \(U\) weigh at least \(d_*\).
These rows together have errors in at most \(aT\le d_*/4\)
anchor columns. On the other columns they coincide with the
true anchor. Their restrictions to the anchor are therefore
linearly independent with every nonzero combination of
weight at least \(d_0:=3d_*/4\), by the code distance of \(V\).
Let \(W\) be the span of the corresponding full predicted
rows, including the exterior. It has dimension \(a\) and
the same lower bound on the weight of its nonzero anchor
restrictions.

Call an exterior row cheap if its number of nonzero predictions
crossing into the anchor is less than \(d_0/(s+1)\).
The cheap rows span a space of dimension at most \(s\):
otherwise take \(s+1\) linearly independent cheap rows.
Their images modulo \(W\) are dependent because the full
row space has dimension at most \(a+s\). A nonzero combination
thus belongs to \(W\), and its anchor weight is less than
\(d_0\) by the triangle inequality. This contradicts the
restriction-distance bound for \(W\).

Lean checks this quotient argument and the Hamming weight bound for linear combinations. [Lean](CheapExteriorRows.lean) · [Axiom audit](cheap-exterior-audit.log)

Zero all rows of the exterior prediction that are not cheap
and keep only the exterior columns of the remaining rows.
The resulting exterior prediction has rank at most \(s\).
Each zeroed row can incur at most its target exterior weight
in extra cost, bounded above by \(\max(m+h_c,Q)\) when
\(s\ge1\), and by \(\max(m,Q)\) when \(s=0\).
This is \(O_q(m^2+Q)<d_0/(s+1)\) for large \(m\), since
\(N\ge(m+1)^4\). The old cross errors of the zeroed rows
pay for these costs. The exterior rank-\(s\) competitor
therefore costs at most the original total error of \(Y\).
This proves \(R_r(C)\ge R_s(C_{\rm ext})\). Equation (4)
now proves (1).

All field-code generation, incidence, copying, trimming, and
zero-padding operations have deterministic polynomial-time
implementations. Using \(s=1\) and the binary rank-one
Hamming approximation problem as source gives coNP-completeness
of exact far membership at the stated linear rank fractions.
Its source hardness transfers to any fixed \(F_q\) by
rounding rank-one supports to rectangles.
[Dan, Hansen, Jiang, Wang and Zhou, Theorem 7](https://doi.org/10.4230/LIPIcs.MFCS.2018.41)
