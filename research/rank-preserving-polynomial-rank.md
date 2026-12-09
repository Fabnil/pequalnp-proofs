# Rank-preserving exact padding at every fixed polynomial rank exponent below one

Fix a finite field \(F=\mathbb F_q\) and a rational number
\(1/2<\alpha<1\). Choose integers \(\nu>\omega\ge2\) such that
\(\alpha=\nu/(\nu+\omega)\). Given \(A\in F^{m\times m}\),
\(0\le s\le m\), and \(0\le d\le m^2\), set \(r=m^\nu\) and
\(R=m^\omega\). There is a deterministic polynomial-time matrix
construction of power-of-two order
\(N=\Theta_q(m^{\nu+\omega})\), with
\(r=\Theta_q(N^\alpha)\), that satisfies
\[
                  R_r(C)=D+R_s(A)-d.
                  \tag{1}
\]
Here \(R_j\) denotes Hamming distance to rank at most \(j\)
over \(F\). Either exact Desk rounding of \(D\) is allowed for
every integer \(1\le t\le\lfloor(\log_2 r)^{1/4}\rfloor\)
and all sufficiently large \(m\) depending on the fixed
parameters. The output is binary over \(\mathbb F_2\), and
field-valued over other fields.

The anchor and exact restoration use the
[dense-anchor padding proof](deterministic-exact-padding.md).
There are two quantitative changes. An elementary concatenated
code makes the dense anchor shorter, and the sparse pad uses
many small disjoint incidence blocks. The low-rank gain bound
uses subset sums with a separate quota in each block, rather
than a global pairwise-intersection estimate.

## A short explicit constant-distance linear code

Let \(\ell=\lceil\log_q(4r)\rceil\) and
\(G=\mathbb F_{q^\ell}\). Pack \(r\) field symbols into
\(k_{\mathrm{out}}=\lceil r/\ell\rceil\) symbols of \(G\),
padding the final block by zeros. Interpret them as coefficients
of a polynomial of degree less than \(k_{\mathrm{out}}\). Evaluate
at \(2k_{\mathrm{out}}\) distinct points of \(G\), possible
since \(|G|\ge4r\). Any nonzero polynomial has at least
\(k_{\mathrm{out}}+1\) nonzero evaluations.

For the inner code of dimension \(\ell\) over \(F\), let
\(L_{\mathrm{in}}=16\ell\lceil\log_2 q\rceil\).
Construct its generator columns one at a time. At each step
minimize the current potential
\(\sum_{0\ne x\in F^\ell}2^{-\mathrm{wt}(xG_{\mathrm{in}})}\)
over all \(q^\ell\) possible next columns. Averaging over
a uniform next column multiplies every term by
\((q+1)/(2q)\le3/4\). Thus the final potential is at most
\(q^\ell(3/4)^{L_{\mathrm{in}}}<2^{-L_{\mathrm{in}}/4}\).
Every nonzero message has weight at least \(L_{\mathrm{in}}/4\).
All potentials can be computed exactly as dyadic rationals.
Since \(q^\ell=O_q(r)\), enumerating the columns and messages
for this greedy construction takes polynomial time.

The resulting concatenated code is \(F\)-linear, has dimension
\(r\), length \(h_0=2k_{\mathrm{out}}L_{\mathrm{in}}
=\Theta_q(r)\), and minimum distance at least \(h_0/8\).
A generator for it can be obtained by encoding every standard
basis message in \(F^r\). The field \(G\) has polynomial order
and can be constructed by searching defining polynomials.
The same code construction applies equally to any rank parameter
in place of \(r\).

## The dense anchor

Repeat each coordinate of the generator \(R\) times. Take two
families of these columns, each further indexed by a copy label
\(\xi\in F\). In kind 0 use the whole column and in kind 1 set
its first \(s\) coordinates to zero. Let \(V\) be the resulting
\(r\times h\) matrix, where \(h=2qR h_0\), and \(U=V^\mathsf T\).
Use \(UV\) as the anchor. Every nonzero \(xV\), and likewise
every nonzero \(Uy\), has weight at least \(d_*=h/16\), from
the kind-0 half alone.

The data-to-anchor border target in a kind-0 copy is its
label \(\xi\), and in kind 1 it is zero. The other border is
the transpose. For every coefficient vector, each set of
\(q\) kind-0 copies pays exactly \(q-1\) errors, since the
prediction is constant across copies. In kind 1 the cost
is zero for the first \(s\)-coordinate subspace, and at least
\(d_*\) otherwise. Thus the common baseline for both borders
is \(b=2m(q-1)R h_0\le mh\).

For the core matrix \(B\) consisting of \(A\), this anchor, and
these borders, one has
\[
                   R_r(B)=b+R_s(A).
                   \tag{2}
\]
Here are the relevant bounds for the previous restoration argument.
An optimal rank-at-most-\(s\) payload factorization extends
using the first \(s\) coordinates, so the upper bound in (2)
holds. The anchor cost in a competing optimum is at most
\(mh+m^2=o(h^2/r)\), since \(h/r=\Theta_q(R)\) and
\(m/R\to0\). Write \(E_A\) for this anchor cost and
\(T=4E_A/d_*\). Choose \(r\) independent low-error rows of \(U\);
fewer than \(d_*/4\) anchor rows have more than \(T\) errors,
so the remaining rows span. Exclude the columns hit by errors
in the selected rows and all columns above the cutoff \(T\).
At most \(rT+d_*/4<d_*\) columns are excluded. Thus some
\(r\) remaining columns of \(V\) are independent and give a
clean invertible pivot. The case \(E_A=0\) has no exclusions.
At most \(rT\) anchor factors on each side differ from their
intended values in the pivot gauge. Replacing them reduces
the anchor cost by \(E_A\) and costs at most
\(2mrT=8mrE_A/d_*=o(E_A)\) on the two data borders.
Then any data factor outside the first \(s\) coordinates
can be set to zero to save \(d_*\) on its border and lose at
most \(m\) payload matches. This forces rank at most \(s\)
on the payload and proves the lower bound in (2).

This argument also works in the presence of an external pad
whenever its presence leaves \(E_A=o(h^2/r)\). In that case
every active pad row must have a nonzero row factor in the
pivot gauge. On all but at most \(rT\) anchor columns its
values agree with that factor applied to \(V\). Its cross cost
to the anchor is consequently at least \(d_*-rT\), and the
same holds for every active pad column in the other cross
strip.

## Small incidence blocks and a separate quota in each block

Set \(N\) to the least power of two at least \(4(m+h)\),
and \(p=N-m-h\). Let \(D\) be either exact Desk threshold,
\[
 \begin{aligned}
 D_+&=\min\left(\left\lfloor N(N-r)/4\right\rfloor,
             \left\lfloor Nt(N-r)/(2(r+1))\right\rfloor\right),\\
 D_-&=\left\lfloor (N/2)\min\left(\left\lfloor(N-r)/2\right\rfloor,
                         \left\lfloor t(N-r)/(r+1)\right\rfloor\right)
                   \right\rfloor .
 \end{aligned}
\]
The conditions \(r+1\le N\) and \(2r4^t\le N\) hold for
large \(m\), since \(N/r=\Theta_q(R)\) and
\(t\le(\log_2 r)^{1/4}\). In both minima the second term
applies because \(2t\le r+1\). In particular
\[
       \frac{N^2t}{8r}-\frac N2-1
            \ \le\ D_-\le D_+\le\frac{N^2t}{2r}.
\]
The target pad weight \(K=D-b-d\) is nonnegative for large
\(m\), because \(b+d=O(mh)=o(N^2/r)\).

Let \(Q_0\) be the least power of two at least \(2Nt/r\).
Use disjoint square incidence blocks of side \(Q_0^2\), with
rows \((a,b')\in\mathbb F_{Q_0}^2\), columns
\((x,y)\in\mathbb F_{Q_0}^2\), and a one iff \(y=ax+b'\).
Inside each block each row and column has weight \(Q_0\),
and distinct rows share at most one positive column. Use
\(\lfloor p/Q_0^2\rfloor\) full blocks and fill unused
positions with zeros. Indeed
\[
  Q_0^2/p=O_q(Rt^2/r)=o(1)
\]
because \(\nu>\omega\). At least \(p/2\) rows lie in full
blocks, so the weight is at least \(p Q_0/2\), which exceeds
\(N^2t/(2r)\) since \(p\ge3N/4\). Trim ones in a fixed order
until precisely \(K\) remain; the pad \(P\) retains maximum
row and column weight \(Q_0\) and the indicated within-block
row intersections. There are no intersections between
different blocks.

For any rank-at-most-\(r\) predictor on \(P\), the support
gain of row \(i\) is \(g_i=2|S_i\cap T_i|-|S_i|\), where
\(S_i,T_i\) are its predicted and true supports. The Hamming
gain over zero is no larger than their sum. In a nonzero
linear dependence, take only rows whose coefficients are
nonzero. A column cannot contain exactly one nonzero
prediction in those rows. A column with at most one true
one consequently contributes nonpositive gain. If there
are \(z\ge2\) true ones, that column contributes at most
\(z\le2\binom z2\). Thus the total gain in the dependence
is at most twice the total pairwise intersection of the
true row supports. This holds in every characteristic.

Put \(\delta=\sqrt{t/\log Q_0}\),
\(k=\lceil Q_0\delta\rceil\), with natural logarithms.
For large \(r\), \(\delta=o(1)\) and \(k\le Q_0\), since
\(\log Q_0=\Theta(\log r)\). Call a row high if
\(g_i>2k-1\). Let \(u_j\) be the number of high rows in
block \(j\), and \(H=\sum_j u_j\). A row outside all blocks
has no true ones, so is never high.

Use subsets of high rows with at most \(k\) elements from each
block. The number of choices is
\(\prod_j J_k(u_j)\), where \(J_k(u)=\sum_{i=0}^k\binom ui\).
The sequence \(\log J_k(u)\) is concave: its successive ratios
before taking logs are
\(J_k(u+1)/J_k(u)=1+J_{k-1}(u)/J_k(u)\).
For \(u<k\) this is two. For \(u\ge k\), the ratios
\(\binom ui/\binom uk\) for \(i<k\) decrease with \(u\),
so \(J_{k-1}(u)/J_k(u)\) decreases. Since
\(J_k(0)=1\), concavity yields
\[
 \log\prod_j J_k(u_j)
    \ \ge\ \frac{H}{Q_0^2}\log\binom{Q_0^2}k
    \ \ge\ \frac{H k}{Q_0^2}\log Q_0 .
\]
If \(H\ge\lceil16(\log q)p\delta\rceil\), the last
bound is at least \(16(\log q) pt/Q_0 \ge 3r\log q\).
Here \(Q_0<4Nt/r\) and \(p\ge3N/4\). Hence two distinct
subsets have the same sum of predicted rows, since there are
at most \(q^r\) possible sums. Their difference is a nonempty
dependence with at most \(2k\) rows in each block. Because
true support intersections are zero across blocks and at
most one within a block, the gain inequality for a dependence
bounds its sum of gains by \((2k-1)\) times the number of its
rows. This contradicts the high-row cutoff.

Every row gains at most \(Q_0\) in any event. We obtain
\[
  \sup_{\operatorname{rank}Y\le r}G(P,Y)
       =O_q\bigl(pQ_0\sqrt{t/\log Q_0}\bigr)
       =O_q\!\left(\frac{N^2}{r}
                 \frac{t^{3/2}}{\sqrt{\log Q_0}}\right)
       =o_q(h^2/r)
       \tag{3}
\]
as \(t\le(\log_2 r)^{1/4}\). The constants may depend
on the fixed choice of \(\nu,\omega\).

## Exact addition of the pad

Take \(C=\operatorname{diag}(B,P)\). A core optimum and zero
on the pad gives cost \(R_r(B)+K\). For any optimum \(Y\) on
\(C\), its core cost plus cross-strip cost is at most
\(R_r(B)+G(P,Y_P)\). Thus the anchor errors satisfy
\(E_A=o(h^2/r)\) by (2) and (3). The earlier pivot argument
charges at least \(d_*-rT\) for every active pad row and for
each active pad column, in two disjoint cross strips. The
pad gain itself is at most \(Q_0\) times the smaller number
of active rows and columns, by maximum degree.
Since \(Q_0=O_q(Rt)=o(h)\), any nonzero pad predictor would
cost strictly more in the cross strips than it gains.
This contradicts optimality, as the core already costs at
least \(R_r(B)\). Thus the optimum is exactly
\(R_r(B)+K=D+R_s(A)-d\), proving (1).

All matrices and copy labels are generated explicitly with
polynomially many entries. A fixed finite number of source
sizes excluded by the asymptotic estimates can be handled
by exact search. Setting \(s=1,t=1\) gives deterministic
coNP-hardness of the exact far predicate for every prescribed
fixed rational rank exponent \(\alpha\in(1/2,1)\); membership
in coNP supplies completeness. The source rank-one distance
on binary matrices is the same over \(F_q\) as over
\(\mathbb F_2\), by rounding rank-one supports to
rectangles. The concatenated-code estimates and block quota
argument above are written proofs. Prior Lean checks cover
the balanced border and support gain under a linear dependence.
[Rank-one hardness source, Theorem 7](https://doi.org/10.4230/LIPIcs.MFCS.2018.41)
