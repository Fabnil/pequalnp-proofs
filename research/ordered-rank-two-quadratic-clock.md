# Two raw reads still require an exponential prefix for rank-two forced probes

Fix a chain \(\{0,\ldots,N\}\), horizon \(T\), nonempty set of starts, and probe \((t,a)\), independently of an input table \(X\) with \(m\) rows of \(B\) bits each. The transitions are the two full saturated unit shifts. The one forbidden vertex is state \(N\) at time \(T\). At each fixed letter address the decoder can make up to two adaptive reads of entries of \(X\), with arbitrary computation on the address and the answers. There is no preprocessing of \(X\). Assume that on every table the start set is safe, the full word has rank at least two, and every admissible cut labels the probe one exactly when some row is empty.

**Theorem.** There are absolute constants \(b_0,m_0,\eta>0\) and \(c>1\) such that \(t\ge\eta c^m\) whenever \(B\ge b_0\) and \(m\ge m_0\). The constants below give \(b_0=24\) and \(m_0=2^{23}\). In particular, the clock requires \(\Omega(m)\) bits even when the width has arbitrary size. If \(m=2^n\) and \(B\ge24\), the model cannot have an address of length polynomial in \(n\). For fixed \(B\ge24\), the order of the address bit length matches the [one-read construction](ordered-rank-two-forced-probes.md#a-sharp-clock-bound-for-one-raw-read-per-letter).

## Which negative certificates are globally sound

Let \(P_i\) be the signed prefix height, \(z=P_T\), \(q=a-P_t\), and \(s\) the largest start. Write \(A=q+z-N\) and \(R=q-s\). Each letter, as a function of the bits at a fixed address, has a deterministic decision tree of depth at most two. The signed value of the letter is a sum of signed indicators of its leaves. A leaf indicator is a product of at most two literals. Each \(P_i\), hence each of the expressions below, is an integer-valued multilinear polynomial of degree at most two on the raw cube.

The rank-at-least-two geometry gives full height span less than \(N\). In shifted coordinates the prefix clips to
\[
[-m_-,N-M_-],\qquad
m_-=\min_{i\le t} P_i,\quad M_-=\max_{i\le t}P_i.
\]
For either label, a forced one is equivalent to reachability from some start. The reachable vertices themselves form an admissible cut by safety. A forced zero is equivalent to reaching the forbidden vertex. Otherwise the set of vertices whose successors avoid the forbidden vertex forms a cut containing the probe. For the forced-zero label the [prefix certificate](ordered-rank-two-forced-probes.md#certificates-from-opposite-sides-of-the-probe) has the form
\[
 A\ge0\quad\text{and}\quad
 \left(R>0\quad\text{or}\quad
             \exists\, i<t,\ P_i>z\right).
\tag{1}
\]
For completeness, the suffix clips to its intersected interval and sends the probe to the forbidden top exactly when \(q\ge N-z\) and \(\max_{j\ge t}P_j=z\). If this occurs and \(s\ge q\), safety implies a prefix peak above \(z\), since a full maximum of \(z\) would send \(s\) to the forbidden top. Such a peak must precede \(t\). Conversely, \(A\ge0\) implies the prefix lower clipping bound is strictly below \(q\) by the full span bound. If \(s<q\) or an earlier \(P_i>z\), the trajectory from \(s\) is strictly below the probe in shifted coordinates. The saturated shifts are monotone, so no start reaches it, and forcing gives the zero label.

For \(i<t\) define
\[
 Q_i=A+P_i-z = a-P_t+P_i-N .
\]
Whenever a peak alternative in (1) holds, \(Q_i>0\). Moreover \(Q_i\le0\) on **every** table with an empty row, irrespective of \(A\). Those tables have label one and hence a reachable probe. Its shifted state lies in the prefix clipping interval, giving \(q\le N-M_-\le N-P_i\). Thus each threshold \(Q_i>0\) is itself a sound certificate for the absence of an empty row. The residual certificate \(A\ge0\) and \(R>0\) is also sound by (1). The \(t\) individual quadratic thresholds and this one intersection of two thresholds cover all tables without an empty row.

## Density of a sound quadratic threshold

Keep only \(k=24\) active bits in each row by fixing its other bits to zero. Put
\[
 G=(\mathbb F_2^k)^m,\qquad
 \mathcal U=(\mathbb F_2^k\setminus\{0\})^m,\qquad
 Q=2^k,\qquad p=1-Q^{-1}.
\]
Let \(f\) be any real polynomial of degree at most two with \(f(X)\le0\) for every \(X\in G\setminus\mathcal U\). Let \(S=\{X:f(X)>0\}\subseteq\mathcal U\) and \(\alpha=|S|/|\mathcal U|\).

Take \(X,u,v\) uniform independent in \(G\) and consider the four observations \(X,X+u,X+v,X+u+v\). The probability that they all lie in \(S\) is
\[
 \mathbb E_{u}\bigl(\mathbb E_X 1_S(X)1_S(X+u)\bigr)^2
 \ \ge\ \bigl(\mathbb E_X1_S(X)\bigr)^4
 \ =\ \alpha^4p^{4m}.
\tag{2}
\]
The first equality conditions on \(u\) and uses the independence of \(X,X+v\). The inequality is Cauchy–Schwarz followed by the independence of \(X,X+u\).

In each coordinate of the raw table the column of four observations has even weight. Apply the matrix \(H=J/2-I_4\) to each column, where \(J\) is the \(4\)-by-\(4\) all-ones matrix. It fixes each constant column and complements each column of weight two. In particular, the four resulting observations are again Boolean tables. Since \(H\) is orthogonal and fixes the all-ones vector, it preserves the sum of every column and the inner product of every pair of columns. Hence the sum of \(f\) over the four observations equals its sum over the four transformed observations.

For one row, the probability that all four original row values are nonzero is at most \(1-4/Q+6/Q^2\). Each of the four zero events has probability \(1/Q\), each pair has probability \(1/Q^2\), and the first two inclusion–exclusion terms bound their union from below. For a designated vertex among the four, the probability of the subevent that all original row values are nonzero and its transformed row is zero is at least
\[
 \gamma=\frac{1-3(3/4)^k}{Q}.
\tag{3}
\]
Indeed the transformed row adds, in \(\mathbb F_2^k\), the bitwise disjunction \(u_i\vee v_i\) of the directions in that row. Require that the pairs of direction bits contain each of \((1,0),(0,1),(1,1)\). This has probability at least \(1-3(3/4)^k\). Given the directions, set the original row at the designated vertex to \(u_i\vee v_i\), an event of probability \(Q^{-1}\). The other original row values are its sums with \(u_i,v_i,u_i+v_i\). Each of the four values is nonzero because all three indicated bit patterns occur.

Set
\[
 \beta=1-4/Q+6/Q^2-\gamma,\qquad \rho=\beta/p^4 .
\]
The above row events are independent between rows. The probability that all four originals lie in \(\mathcal U\) and the designated transformed table also lies in \(\mathcal U\) is at most \(\beta^m\). A union bound over the four designated vertices bounds the probability that all original tables lie in \(\mathcal U\) and at least one transformed table does by \(4\beta^m\). If all originals lie in \(S\), their \(f\)-sum is positive. The preserved sum implies some transformed observation is in \(\mathcal U\). Consequently (2) gives
\[
 \alpha\ \le\ 4^{1/4}\rho^{m/4}.
\tag{4}
\]
Here \(0<\rho<1\). To verify the strict upper bound, \(k=24\) gives \(1-3(3/4)^k>1/2\) and \(Q^2>8\). Thus \(\gamma>4/Q^3\), whereas \(p^4=1-4/Q+6/Q^2-4/Q^3+1/Q^4\). Positivity of \(\beta\) follows from \(\gamma\le1/Q\) and \(Q>5\).

## The residual cannot cover almost every table

Fix \(r=2^{k-1}\) distinct rows and index them by all the odd-parity vectors \(w\in\mathbb F_2^k\). Project the entries of row \(w\) to the vector \(y+w\), where \(y\in\mathbb F_2^k\). Each active raw bit is then a literal in \(y\). Odd \(y\) gives an empty row, because the row indexed by \(y\) is zero. Even \(y\) gives \(r\) nonzero rows.

Let \(\epsilon\) be the failure probability of the residual \(A\ge0\) and \(R>0\) under the uniform distribution on \(\mathcal U\). For each fixed even \(y\), conditioning on the \(r\) specified rows costs a factor exactly \((Q-1)^r\) in probability. Fill the other rows independently and uniformly with nonzero row vectors. The probability that any of the \(r\) even vectors \(y\) fails the residual is at most \(r(Q-1)^r\epsilon\), with the same random filling used for all \(y\). If this bound were less than one, some common filling would make the residual accept every even \(y\) and reject every odd \(y\) by soundness. The resulting two scores are still polynomials of degree at most two because each bit was replaced by a literal or a constant. On the cube, the integer scores \(A,R\) can be compared strictly using \(A+1/2\) and \(R-1/2\).

Even parity on \(k=24\) bits is not an intersection of two quadratic polynomial threshold functions. For a Boolean function \(F\), let \(I(F)\) be the sum over coordinates of the probability that flipping that coordinate changes \(F\) under uniform input. If \(F=\operatorname{sgn} h\) with \(h\) quadratic, the estimate
\[
 I(F)\ \le\ \sqrt{k+k\sqrt{k-1}}
\tag{5}
\]
follows from the elementary average-sensitivity argument of [Harsha, Klivans and Meka, Section 2](https://theoryofcomputing.org/articles/v010a001/). In detail, use the \(\{-1,1\}\) cube and let \(G_i\) be the sign of the coefficient of \(x_i\) in \(h\), with any fixed convention at zero. This is a linear threshold function independent of \(x_i\). With \(D_i\) denoting the half difference between the two restrictions in \(x_i\), a change of \(F\) has sign \(G_i\) in the increasing \(x_i\) direction. Hence \(I_i(F)=\mathbb E[F x_i G_i]\). Cauchy–Schwarz bounds \(I(F)^2\) by \(\mathbb E(\sum_i x_iG_i)^2\). For \(i\ne j\), condition on coordinates other than \(i,j\). The cross term becomes \(\mathbb E[(D_jG_i)(D_iG_j)]\le I_j(G_i)\). Finally a linear threshold on at most \(k-1\) bits has \(I(G_i)\le\sqrt{k-1}\). Its coordinate influences are the absolute values of its first-order Fourier coefficients by unateness, and the bound follows by Cauchy–Schwarz and Parseval. This proves (5), including constant or tied derivative scores.

The sensitivity of an intersection is at most the sum of the sensitivities of its two inputs, since any flip changing the intersection changes at least one input. But even parity has sensitivity \(k\) and \(2\sqrt{k+k\sqrt{k-1}}<k\) at \(k=24\). This proves
\[
 \epsilon\ \ge\ \delta,\qquad
 \delta=\frac{1}{r(Q-1)^r}.
\tag{6}
\]

## Prefix and clock bounds

A table in \(\mathcal U\) that fails the residual must pass one of the \(t\) peak thresholds \(Q_i>0\). Each covers at most \(4^{1/4}\rho^{m/4}\) of \(\mathcal U\) by (4). Combining (4) and (6) proves the explicit bound
\[
 t\ \ge\ \frac{\rho^{-m/4}}{4^{1/4}r(Q-1)^r},
 \qquad B\ge24,\quad m\ge r=2^{23}.
\]
All constants are independent of \(N,B\) and the promised defect, and the lower bound is on the probe time itself. Binary addresses must have at least \(\log_2(t+1)\) bits. The use of independent raw rows is essential to the probability estimates. A model that gives the decoder unrestricted access to a compact source circuit for the table is outside these hypotheses.

The argument also allows a deterministic preprocessing phase with \(\ell\) direct raw reads if it fixes the graph parameters, and thereafter each fixed letter address makes at most two further direct reads. Fix one transcript on a table with all rows nonempty and fix each touched row to its value on that table. Every completion of the remaining \(h\ge m-\ell\) rows has the chosen transcript. The same bound then holds with \(h\) in place of \(m\), provided \(h\ge r\).

The clipping and forced-certificate facts have [Lean proofs](OrderedRankTwoProbeCertificates.lean). Lean also verifies that the four-point reflection keeps the columns Boolean, preserves their sums and dot products, and has a zero first transformed bit precisely at the disjunction of the two direction bits. The covering argument, sensitivity calculation and clock bounds are proved in the text. [Lean moment identities](QuadraticMomentTrade.lean) · [Axiom audit](QuadraticMomentTrade.audit.log)

## A two-read construction with shorter witness addresses

There is a uniform construction of exact full rank two with
\[
\log(T+2)=O\bigl(\log(B+2)+m\log\log(B+2)\bigr).
\]
It keeps a fixed probe, a singleton start, and a single forbidden top. It uses a succinct family of candidate walks, whose existence on a table is checked locally by the word.

Let \(K\) be the least power of two at least \(\lceil\log_2 B\rceil+1\). Label the columns by distinct elements of \(\mathbb F_{2^K}\). A seed consists of a uniformly chosen affine map \(z\mapsto az+b\) in this field and a dyadic level \(j\in[1,K]\). Include a column if the first \(j\) bits of its image are zero. For a row with \(w>0\) marks choose the level with \(\mu=w2^{-j}\in[1/4,1/2]\). The mark count \(Y\) retained at that level obeys \(\mathbb EY=\mu\), \(\mathbb E[Y(Y-1)]\le\mu^2\) by pairwise independence, and \([Y=1]\ge Y-Y(Y-1)\). Thus the density of seeds retaining exactly one mark of any nonempty row is at least \(\alpha=3/(32K)\).

Use a Cayley graph on the \(s=2K+\lceil\log_2 K\rceil\) seed bits, written as \(\mathbb F_2^s\). For every pair \(a,b\) in a binary field of order \(Q'\ge4s/\alpha\), use the increment
\[
\bigl(\lambda(ba^j)\bigr)_{0\le j<s},
\]
with \(\lambda\) any nonzero binary linear functional. Choose the least such power of two \(Q'\). For any nonconstant character the average over \(b\) is zero unless the corresponding nonzero polynomial of degree at most \(s-1\) vanishes at \(a\). Thus the nontrivial eigenvalues of the normalized adjacency operator are at most \(\alpha/4\) in absolute value. Fourier characters diagonalize the operator. If a reached subset has density at least \(\alpha/2\), the part of the next allowed set with no neighbor in that subset has density at most \(2(\alpha/4)^2/\alpha\), by Cauchy–Schwarz on the centered indicators. Induction shows that a walk can hit any sequence of \(m\) allowed seed sets each of density at least \(\alpha\). The walk address specifies its starting seed and \(m-1\) increments, using \(s+2(m-1)\log_2 Q'\) bits.

For each candidate walk let \(k_i\) be the number of marks retained in row \(i\). Put \(K_*=m(B+1)^2\) and \(H=4K_*+2\). Before the probe enumerate the candidate walks. A block for one walk starts with \(2K_*\) up steps. In row \(i\) use a coefficient list consisting of a \(-1\) followed by the \(B\) binary indicators of retained marks. For each ordered pair of coefficients emit two letters of net signed sum minus twice their product. This uses at most two raw reads, and zero products use \(UD\). The full pair scan has length \(2K_*\), stays at signed heights in \([0,4K_*]\), and ends at \(2K_*-2\sum_i(k_i-1)^2\). Take \(H-2K_*\) up steps, then reverse and negate the entire excursion. The resulting block attains \(H\) exactly when every row retains exactly one mark. By the walk argument some candidate does so exactly when all rows are nonempty.

After the probe, scan each row using the [empty-row excursions](ordered-rank-two-forced-probes.md#a-sharp-clock-bound-for-one-raw-read-per-letter) scaled to height \(H\), then append \(H-1\) up steps. Exactly one scan reaches \(H\). All heights lie in \([0,H]\). Use width \(N=H+1\), start state 2, probe state 2 at the scan boundary, and forbid \(N\). The [separated peaks](OrderedRankTwoProbeCertificates.lean) give safety and the forced value, and the full range gives rank two. The word decoder reconstructs the selected row's seed by adding the specified walk increments and computes the inclusion indicators before reading the corresponding coefficient bits. Its description is generated in time polynomial in \(m+\log(B+2)\). For the larger field use a tower of quadratic extensions. Over each intermediate binary field choose a basis element \(c\) of absolute trace one and adjoin a root of \(z^2+z+c\). This polynomial is irreducible because the image of \(z^2+z\) is exactly the trace-zero space: it is contained there and has codimension one. Arithmetic and the trace search through the tower take polynomial time in \(K\). The smaller field of order \(Q'\) can be constructed by enumeration, since \(Q'\) is polynomial in \(K\).
