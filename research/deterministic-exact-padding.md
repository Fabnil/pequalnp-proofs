# Deterministic exact-threshold padding at growing rank

Fix a finite field \(F=\mathbb F_q\). Let \(R_s(A)\) denote Hamming
distance from \(A\) to matrices of rank at most \(s\) over \(F\).
Given \(A\in F^{m\times m}\), an integer \(0\le s\le m\), and
\(0\le d\le m^2\), set \(r=m\). Take the least power \(Q\) of \(q\)
with \(Q\ge128qr\), put \(h=2qQ^2\), and let \(N\) be the least
power of two at least \(4(m+h)\). Write \(p=N-m-h\). Then
\(N=\Theta_q(m^2)\) and \(r=\Theta_q(\sqrt N)\).

There is a constant \(c_q>0\) such that for every integer
\(1\le t\le c_q\sqrt{\log r}\) and all sufficiently large
\(m\) depending only on \(q\), the parameters
are admissible and the construction below gives a deterministic
polynomial-time map to a matrix \(C\in F^{N\times N}\) satisfying
\[
                     R_r(C)=D+R_s(A)-d .
                     \tag{1}
\]
Here \(D\) may be either exact Desk threshold
\[
\begin{aligned}
 D_+&=\min\left\{\left\lfloor\frac{N(N-r)}4\right\rfloor,\,
                 \left\lfloor\frac{Nt(N-r)}{2(r+1)}\right\rfloor\right\},\\
 D_-&=\left\lfloor\frac N2
          \min\left(\left\lfloor\frac{N-r}{2}\right\rfloor,\,
                     \left\lfloor\frac{t(N-r)}{r+1}\right\rfloor\right)
                    \right\rfloor .
\end{aligned}
\]
Over \(\mathbb F_2\) all output entries are binary. Over a larger
field the anchor and its borders may have nonbinary entries.
The pad is always binary.

## The dense anchor and the exact border cost

Let \(G=\mathbb F_Q\) be an extension of \(F\), and choose a
nonzero \(F\)-linear functional \(\lambda:G\to F\). For
\(x,y\in G\) define the column \(v(x,y)\) of length \(r\)
whose \(j\)-th entry is \(\lambda(yx^{j-1})\).
Let \(\pi\) be the coordinate projection that sets the first
\(s\) entries of a vector in \(F^r\) to zero. Construct a matrix
\(V\in F^{r\times h}\) with two kinds of columns, indexed
in each kind by triples \((x,y,\xi)\in G^2\times F\).
In kind 0 use \(v(x,y)\) and in kind 1 use \(\pi v(x,y)\).
Thus every local column in each kind is copied \(q\) times.
Take \(U=V^\mathsf T\) and use \(UV\in F^{h\times h}\) as the anchor.

For a coefficient vector \(c\in F^r\), the entry of \(cV\)
at a kind-0 column is \(\lambda(y f_c(x))\), where
\(f_c(X)=\sum_{j=1}^r c_j X^{j-1}\).
For \(c\ne0\), at most \(r-1\) values of \(x\) are roots of \(f_c\).
All other \(x\) give a uniform \(F\)-value as \(y\) ranges
over \(G\). Thus the kind-0 part alone has Hamming weight at
least
\[
       (1-(r-1)/Q)(1-1/q)h/2\ \ge\ d_*:=h/8 .
       \tag{2}
\]
The same holds for \(Uc^\mathsf T\). This is Reed–Solomon
evaluation followed by the linear Hadamard inner encoding.
Both factors have rank \(r\),
and so does \(UV\). If fewer than \(d_*\) rows of \(U\) are deleted,
its remaining rows still span \(F^r\), since a nonzero
annihilating coefficient would otherwise have weight less than
\(d_*\). The transpose statement holds for columns of \(V\).
[Reed–Solomon and Hadamard concatenation](https://www.cs.cmu.edu/~venkatg/pubs/papers/frozen.pdf#page=167)

In the data-to-anchor border, at every data row use target
\(\xi\) in the kind-0 column \((x,y,\xi)\), and target zero
at every kind-1 column. Take the transpose border for
anchor-to-data. In a predicted row \(cV\), the value across
the \(q\) copies of each kind-0 coordinate is constant, so it
agrees with exactly one target. The resulting baseline is
\(b_0=(q-1)Q^2\), independent of \(c\). The kind-1 cost is
zero if \(c\) lies in the first \(s\)-coordinate subspace.
Otherwise, applying (2) to the nonzero vector \(\pi c\) gives
at least \(d_*\) extra errors in the kind-1 columns. The same
conclusions hold for the other border. Write \(b=2mb_0\le mh\)
for the total baseline.

## Clean pivots and exact restoration

Consider any matrix \(Y\) of rank at most \(r\) on an instance
containing this anchor. Write \(E_A\) for the number of errors of
its anchor block relative to \(UV\). Suppose
\[
                    E_A\le d_*^2/(16r).
                    \tag{3}
\]
Use the cutoff \(T=4E_A/d_*\). If \(E_A=0\), no row or
column exceeds the cutoff. Otherwise fewer than \(d_*/4\)
anchor rows and fewer than \(d_*/4\) anchor columns have more
than \(T\) errors. Choose \(r\) low-error anchor rows \(I\)
with \(U_I\) invertible, possible by (2). These rows have errors
in at most \(rT\le d_*/4\) anchor columns. Exclude those columns
and all high-error columns. Fewer than \(d_*\) columns were
excluded, so choose \(r\) remaining columns \(J\) with \(V_J\)
invertible. Then \(Y_{I,J}=U_I V_J\) is a clean invertible minor.
Both selected sets have at most \(rT\) errors on their full
anchor row or column strips.

The pivot factorization gives, for every row \(i\) and column \(j\)
of the full matrix,
\[
       a_i=Y_{i,J}V_J^{-1},\qquad
       c_j=U_I^{-1}Y_{I,j},\qquad Y_{ij}=a_i c_j .
       \tag{4}
\]
The selected minor has rank \(r\), so its columns generate
every column of \(Y\), and agreement on its \(r\) rows
determines the coefficients. An anchor row factor \(a_i\) equals
the intended \(U_i\) unless some selected anchor-column entry in
that row was erroneous. Thus at most \(rT\) anchor row factors
differ from their intended values. At most \(rT\) anchor column
factors differ by the same argument. In the core instance
consisting of the anchor and data, replacing these factors by
the intended ones fixes the whole anchor, preserves the
data-to-data entries, and increases the errors on the data
borders by at most
\(2mrT=8mrE_A/d_*\le E_A/2\), using \(h=2qQ^2\).

There is also a consequence for a pad attached outside the
anchor and data, with zero target cross strips. An active pad
row must have \(a_i\ne0\). On all but at most \(rT\) anchor
columns, (4) gives the corresponding entry of \(a_iV\).
Thus an active pad row has at least \(d_*-rT\ge3d_*/4\)
nonzero entries crossing into the anchor. Any active pad
column has the same lower bound in the other cross strip.
These two costs add.

## Exact rigidity of the core

Write \(B\) for the matrix of order \(m+h\) containing \(A\),
the anchor \(UV\), and the two specified borders. Taking a
best rank-at-most-\(s\) approximation to \(A\), its factors
can be embedded into the first \(s\) coordinates. Extend them
with \(U,V\) at the anchor. The new border cost is exactly
\(b\), so \(R_r(B)\le b+R_s(A)\le mh+m^2\).

For any optimal competitor to \(B\), its anchor errors
satisfy (3), because \(mh+m^2\le h^2/(4096r)\) at the
chosen parameters. Restore the anchor using (4), without
increasing the overall cost. If a data row coefficient
is outside the first \(s\)-coordinate span, change it to
zero. This saves at least \(d_*\) on that row's border
and changes at most \(m\) payload entries, a strict
improvement since \(d_*>m\). The same applies to a data
column coefficient. Therefore an optimum with restored
anchor uses only the first \(s\) coordinates at the payload
and pays exactly \(b\) on its borders. Its data block has
rank at most \(s\), and hence
\[
                       R_r(B)=b+R_s(A).
                       \tag{5}
\]

## A deterministic sparse pad of the exact required weight

The assumptions on \(r,t,N\) imply \(r+1\le N\),
\(2r4^t\le N\), and \(2t\le r+1\) for all sufficiently large \(r\).
The second term in each minimum defining the two thresholds therefore
applies. In particular
\[
  \frac{N^2t}{8r}-\frac N2-1\ \le\ D_-\le D_+
      \ \le\ \frac{N^2t}{2r}.
\]
Since \(N\ge4h\), \(b\le mh\), \(r=m\), and \(h\ge8192r^2\),
the required integer weight \(K=D-b-d\) is nonnegative.
Also \(K\le N^2t/(2r)\).

Let \(Q_0\) be the largest power of two with \(Q_0\le r/t\),
and let \(\mathbb F_{Q_0}\) be an auxiliary field used only to
specify the pad's binary incidence pattern.
Put \(J_0=\lceil p/Q_0^2\rceil=\Theta_q(t^2)\).
For sufficiently large \(r\), \(J_0\le Q_0\), so choose
\(J_0\) distinct elements as quadratic coefficients. Form a
square binary incidence matrix of order \(J_0Q_0^2\). A row
is a polynomial \(x\mapsto ax+b'+cx^2\), with \(a,b'\) arbitrary
and \(c\) in the chosen set. The columns are \(J_0\) copies of
the evaluation pairs \((x,y)\). Put a one exactly when
\(ax+b'+cx^2=y\). Each row and column has weight \(J_0Q_0\),
and two distinct rows intersect in at most \(2J_0\) ones,
by the root bound for a nonzero polynomial of degree at most
two.

Take any \(p\) rows and then the \(p\) columns with largest
weight on those rows. By averaging the resulting square
submatrix has weight at least \(p^2/Q_0\). As \(p\ge3N/4\),
\[
        p^2/Q_0\ge\frac{9N^2t}{16r}>\frac{N^2t}{2r}\ge K .
\]
Delete fixed excess ones until exactly \(K\) remain, calling
the pad \(P\). Deletion cannot increase its degree or row
intersections. Thus every row and column weighs at most
\(\Delta=J_0Q_0=O_q(rt)\), and distinct rows intersect
in at most \(\Lambda=2J_0=O_q(t^2)\) ones.

## Global gain bound using short dependencies

For any \(Y\) of rank at most \(r\) on \(P\), let \(g_i\)
be the support gain of its \(i\)-th row relative to zero.
If \(S_i,T_i\) are the predicted and true supports then
\(g_i=2|S_i\cap T_i|-|S_i|\). Actual Hamming gain is at
most \(\sum_i g_i\), since predicting a nonzero value other
than one on a true one cannot improve upon predicting one.

Suppose a subset of \(\ell\) predicted rows has a linear
dependence with every coefficient nonzero. In any column,
the number of nonzero predictions in those rows cannot be
one. If that column has at most one true one in the selected
rows, the combined support gain in that column is therefore
nonpositive. If there are \(z\ge2\) true ones, it is at most
\(z\le2\binom z2\). Summing over columns shows that the total
support gain of the dependent rows is at most twice the
sum of pairwise intersections of their true supports, hence
at most \(\Lambda\ell(\ell-1)\). This bound uses no assumption
on the field characteristic.

Put \(H_0=\lfloor p/\log r\rfloor\) and
\(k=\lceil4r\log q/\log r\rceil\), using natural logarithms.
For large \(r\), \(H_0/k\ge\sqrt r\) and therefore
\(\binom{H_0}k\ge(H_0/k)^k>q^r\).
If at least \(H_0\) rows had gain strictly larger than
\(\Lambda(2k-1)\), then two distinct \(k\)-subsets of these
rows would have equal sums in the predicted row space.
Subtracting their sums and removing the common rows gives
a nonempty dependence among at most \(2k\) rows with all
coefficients nonzero. The preceding bound contradicts
the cutoff on each row's gain. Consequently the pad gain
satisfies
\[
 G(P,Y)=K-d_H(P,Y)
    \ \le\ H_0\Delta+p\Lambda(2k-1)
    \ =\ O_q(p r t^2/\log r)
    \ \le\ C_q\frac{h^2}{r}\frac{t^2}{\log r}.
    \tag{6}
\]
The last estimate uses \(p,h=\Theta_q(r^2)\). Fix
\(c_q>0\) small enough that \(C_q c_q^2\le1/2048\).
Then (6) is at most \(h^2/(2048r)\) throughout the claimed range.
[Lean column bound for a dependence](SparsePadDependence.lean)

## Adding the pad without changing the core optimum

Set \(C=\operatorname{diag}(B,P)\). The direct-sum competitor
gives
\[
 R_r(C)\le R_r(B)+K=D+R_s(A)-d .
\]
For any optimal \(Y\) on \(C\), let \(E_B\) be its cost on the
core and \(E_X\) the cost on both cross strips to the pad.
The same comparison gives
\[
               E_B+E_X\le R_r(B)+G(P,Y_P).
\]
By (5) and (6), its anchor errors are at most
\(mh+m^2+h^2/(2048r)\le d_*^2/(16r)\). If its pad
prediction \(Y_P\) has \(u\) active rows and \(v\)
active columns, (4) and (3) give
\(E_X\ge(3d_*/4)(u+v)\). But its pad gain is at most
\(\Delta\min(u,v)\le\Delta(u+v)/2\), since every true pad
line has degree at most \(\Delta\). Here
\(\Delta=O_q(rt)=o(h)\), so \(E_X>G(P,Y_P)\) whenever its
pad prediction is nonzero. This contradicts the preceding
comparison because \(E_B\ge R_r(B)\). Thus \(Y_P=0\),
which gives the matching lower bound and proves (1).

All entries are deterministically generated in polynomial time
in the explicit input size. Both extension fields have
polynomial order in \(m\) for fixed \(q\), so one can even
find their defining irreducible polynomials by enumeration and
trial division. The rectangle crop uses column degree counts,
and deleting excess ones uses a fixed order. Constant-size
source instances below the proof's threshold can be handled
by an exact search.

## Consequence for exact membership

The rank-one binary Hamming-approximation predicate is NP-complete.
Its distance on binary inputs is the same over every fixed \(F_q\):
a rank-one matrix has rectangular support, and replacing its two
vectors by binary support indicators preserves that support and
cannot increase disagreement with binary entries. This argument
compares source problems before any border is attached. For the
upper bound in (5) one independently extends a nearest
rank-at-most-\(s\) factorization using only the first \(s\)
coordinates.

Setting \(s=1\) in (1) gives deterministic coNP-completeness
for the exact far predicate over every fixed \(F_q\) already
at \(t=1\), power-of-two order and \(r=\Theta_q(\sqrt N)\),
and the same map works for the stated growing \(t\)-range.
Membership in coNP has the rank-at-most-\(r\) competing matrix
as a witness. Over \(\mathbb F_2\) this is a binary output
reduction. For larger fields it applies to field-valued output
instances, as permitted by the membership question.
[Rank-one source, Dan, Hansen, Jiang, Wang and Zhou, Theorem 7](https://doi.org/10.4230/LIPIcs.MFCS.2018.41)

The hardness concerns deciding membership in the entire set of far
matrices. A natural proof can use a suitably large, efficiently
decidable subproperty of that set and reject the far instances
produced by this reduction. The construction uses the dense anchor
with its exact border penalty and an algebraic incidence pad in
place of the [randomized sparse pad](randomized-exact-padding.md).
Lean checks the balanced copy cost and the gain inequality for a
nonzero dependence. The code-distance estimates, border restoration,
incidence construction and complexity reduction are proved above.
[Lean](SparsePadDependence.lean) · [Axiom audit](SparsePadDependence.audit.log)
