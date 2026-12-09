# Linear address lower bounds from balanced disjointness blocks

Keep the [fixed-probe model](ordered-rank-two-nof-clock.md): \(m\) independent \(B\)-bit rows, two saturated unit shifts on \(0,\ldots,N\), the top state forbidden, and safety and full product rank at least two on every table. The horizon, start set, state set and probe are fixed before the input. A letter can make \(d\) adaptive raw reads. Let \(U\) mean all rows are nonempty.

**Theorem.** If \(1\le d<B\), the polarity that labels \(U\) by zero requires
\[
\log_2(t+1)\ \ge\ c\,m/4^{d+1}-O\bigl(d\log(m(d+1)+1)\bigr)
\]
at the probe layer \(t\), for an absolute \(c>0\). The polarity that labels \(U\) by one gives the same lower bound for \(\log_2(T-t+1)\). In particular both exponents are linear in \(m\) at fixed \(d\), independently of the state width and the other window. This strengthens the earlier square-root bound using a different hard law.

More generally, for \(d<k\le B\), a cover of \(U\) by \(s\) sound intersections of at most \(J\) real degree-\(d\) polynomial threshold tests requires
\[
\log_2 s+O\bigl(k+J(d\log(mk+1)+\log k)\bigr)\ \ge\ c\,m/4^k .
\tag{1}
\]
The intersection as a whole must imply \(U\). Coefficient magnitudes are unrestricted. The density under the uniform law on nonempty tables also has an exponential bound at fixed \(B,d,J\).

## Conditional discrepancy on all-yes inputs

Fix all columns outside \(k\) active ones to zero. Complement the active columns to view \(U\) as \(k\)-party set disjointness, with player \(i\) missing column \(i\). Take blocks of \(L=16(2^{k-1}-1)^2\) rows. Let \(w=\lfloor m/L\rfloor\) be the number of full blocks and fix the remaining rows to nonempty values.

On each block use the balanced distribution in Figure 1 of Rao and Yehudayoff. In set coordinates their first \(k-1\) sets have exactly one common position. The last set is uniform and independent, so the block is disjoint with probability \(1/2\). Draw the blocks independently and let \(H\) be the product of their signed answers, multiplied by a public sign so that \(H=1\) when every block is disjoint. The probability of this event is exactly \(2^{-w}\). Their Theorem 2.1 bounds the correlation of \(H\) with a \(C\)-bit deterministic protocol by
\[
2^C\left((2^{k-1}-1)/\sqrt L\right)^w=2^C\,4^{-w}.
\]
An indicator of a cylinder intersection can be computed with \(k+1\) communicated bits. Public padding and complementation preserve each player's view. Thus the cylinder discrepancy against this signed law is at most \(2^{k+1}4^{-w}\). This is the same product distribution and all-yes normalization as in their deterministic lower bound. [Rao–Yehudayoff, Figure 1, Theorem 2.1 and proof of Theorem 1.1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2015.88)

The preceding bound controls any intersection of exact equalities of integer sums visible to the players. Choose a modulus larger than all possible absolute mismatches. The indicator of all equalities is a finite average of products of local complex phases. Splitting each phase into four nonnegative real parts and integrating their indicator level sets gives the additional factor \(4^k\). If the intersection is sound, \(H=1\) throughout its support, so its conditional mass on \(U\) is at most \(2^{3k+1-w}\). The magnitude of the integers and the number of equalities do not affect this bound. [Exact-equality reduction](ordered-rank-two-nof-clock.md#exact-sums-and-the-weight-of-a-sound-certificate)

A positivity test of a sum of \(k\) bounded integer addends has a witness consisting of a binary position and a positive truncated sum of size at most \(k\). For bit bound \(b\), there are at most \(kb\) choices. Every choice yields an exact equality that implies the test. A sound conjunction of \(J\) such tests is the union of at most \((kb)^J\) sound equality intersections. [Lean digit witness](DigitSignWitness.lean)

For arbitrary real coefficients of degree \(d\), make the signs strict and integerize through the unit-margin linear program. With \(D=\sum_{i\le d}\binom{km}{i}\) multilinear monomials, Cramer's rule gives addend bit bound \(O(D\log(D+1))\). Each monomial misses a column and is assigned to a player who sees it. The conditional mass of one sound certificate is consequently at most
\[
 (kb)^J 2^{3k+1-w}, \qquad \log_2(kb)=O(d\log(mk+1)+\log k).
\tag{2}
\]
Summing gives (1). A single sound cylinder itself has conditional mass at most \(2^{k+1-w}\) by Theorem 2.1, illustrating why the all-yes condition can be used even though its unconditioned mass is small.

## Clock consequences

The rank-two clip geometry gives at most \(t+1\) sound tests in the prefix polarity, with one intersection of two tests and all remaining tests single comparisons. The reverse polarity has at most \(T-t+1\) single tests in the suffix. Any comparison is of degree at most \(d\) because a letter is a sum of signed indicators of its read-tree leaves. Apply (1) with \(k=d+1\), \(J=2\) or \(J=1\) respectively. This argument does not depend on the unused clock window or the original score magnitudes. [Exact covers](ordered-rank-two-nof-clock.md#from-the-cover-to-the-two-clock-bounds)

The same strengthening applies with unlimited reads when each leaf omits a whole active column. Assign a leaf to a player missing an omitted column. A window of \(L'\) letters then gives integer subtotals of bit length \(O(\log(L'+2))\). In the prefix polarity, one residual comparison uses the other window. Applying the conditional equality estimate before integerization gives
\[
 t\,k\log_2(t+2)+k^2\log_2(t+2)\log_2(T-t+2)
 \ \ge\ 2^{w-O(k)}.
\]
The reverse polarity needs only the suffix. For fixed \(k\), in the first polarity a prefix with \(t<2^{c_k m}\), for a sufficiently small \(c_k>0\), forces \(T-t+2\ge 2^{2^{\Omega_k(m)}}\). The second polarity requires \(\log_2(T-t+1)=\Omega_k(m)\).

For fixed \(B\) and \(1\le d<B\), the order of the lower bound is attained by a simple one-read schedule. Enumerate the \(B^m\) choices of one witness column per row. The corresponding sum of selected zero-bit indicators is zero exactly when that choice gives a one in each row. Compare against zero via one signed peak excursion per choice. An independent catalog tests for empty rows by summing their ones. Both scans use the same separated-peak construction, have total length \(B^m\operatorname{poly}(m,B)\) and only read individual bits. [Peak compilation and faster clocks at \(d=B-1\)](ordered-rank-two-near-full-reads.md)

## Uniform nonempty tables via two counts

The yes law of a Rao–Yehudayoff block has a particularly simple shape after column complementation. There is one special row \(x_*=(0^{k-1},1)\) at a uniform position. All \(L-1\) other rows are independent uniform draws from the nonzero \(k\)-bit patterns other than \(x_*\). In fact the first \(k-1\) original sets have a unique common position, and conditioning on disjointness sets the last bit there to zero without changing any other bit.

For \(B\ge k\), embed each active row by appending zeros. Put \(A=2^B-1\), \(S=2^k-1\). Under uniform nonempty rows, separately count the rows equal to the embedded \(x_*\) and the rows in the other \(S-1\) embedded patterns. These counts have means \(m/A\) and \(m(S-1)/A\). Except with probability at most \(2\exp(-m/(8A))\), both counts exceed half their means. On each such choice of the two counts use
\[
 w'=\left\lfloor\frac{m(S-1)}{2A(L-1)}\right\rfloor
\]
hard blocks. Their yes rows consume \(w'\) special positions and \((L-1)w'\) positions in the second category. As \(L\ge S\), both counts can be filled to the requested values by independently sampling the remaining rows uniformly within each category. Also sample the required number of rows outside the embedded nonempty patterns, if any. All padding is nonempty and independent of the hard input. Finally apply a uniform permutation of whole rows.

For each fixed padding and permutation the restricted certificate is sound and has the same degree bound on the active variables, so (2) applies with \(w'\). Conditional on yes, after averaging the padding and the permutation the resulting table is uniform given the two counts. This follows because every row other than the special row is independently uniform within its prescribed category and the locations are uniform over all prescribed category sizes. Summing over the counts bounds the uniform nonempty density by
\[
 2e^{-m/(8A)} + (kb)^J 2^{3k+1-w'}.
\]
In particular it is \(2^{-\Omega_{B,d,J}(m)}\) when \(B,d,J\) are fixed. When \(B\) grows, the earlier [quadratic certificate](ordered-rank-two-nof-clock.md#uniform-nonempty-tables) still gives a counterexample to a uniform exponent independent of the row width.

Lean verifies the finite digit step and the clipping rules. The transfer from the communication bound and the conditional density estimates are proved in the text.
