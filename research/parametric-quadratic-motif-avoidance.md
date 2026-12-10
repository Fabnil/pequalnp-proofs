# Parameterized avoidance of local motifs in a scalar quadratic clock word

Let \(a\in\mathbb F_2^n\) be a parameter and let \(r\) range over the entire \(q\)-bit numerical clock in increasing order. The clock mark is a joint quadratic Boolean polynomial
\[
 Q(a,r)=Q_2(r)+b(a)\cdot r+c(a),
\]
where \(Q_2\) is a fixed homogeneous quadratic clock part, \(b\) is affine, and \(c\) is quadratic. Given a list of forbidden contiguous binary patterns of maximum length \(L\), one can count exactly the choices of \(a\) whose word avoids every pattern. This takes \(2^{O(L)}\) times a polynomial in the input size. In particular it is polynomial time for fixed, or logarithmic, maximum motif length.

The clock here is the full cube of each candidate block. Both the single scalar mark and the fact that a motif is contiguous matter to the argument.

## A pattern case has one affine guard

Let \(k=\min(q,\lceil\log_2 L\rceil)\) and write \(r=(h,z)\) with \(k\) low bits \(z\). Short or empty pattern conventions can be handled directly, and patterns longer than the word can be discarded. Enumerate the \(k\) low coordinates of \(b(a)\). Each pattern fits into one or two consecutive aligned blocks of length \(2^k\). Enumerate its initial low offset.

If a placement stays within one block, all differences from the first sample are affine in the shared high bits \(h\), independent of the remaining candidate parameters: their common \(c(a)\), high linear terms \(b_{\mathrm{hi}}(a)\cdot h\), and pure high quadratic terms cancel. Thus requiring the pattern's relative bits leaves an affine subspace \(U\) of high values. The case is active for every candidate with the chosen low coefficients.

If a placement crosses into the next high block, enumerate the carry position \(i\) of \(h\mapsto h+1\), numbered from zero at the low end of the high field. Before the carry the bits below \(i\) are all one and bit \(i\) is zero. Above \(i\) there is an unchanged free high prefix \(y\). Differences against the first sample are affine in \(y\), except for the same candidate-dependent affine value on every sample in the second block,
\[
 S_i(a)=\sum_{j\le i} b_{\mathrm{hi},j}(a).
\]
For each value of \(S_i\), the relative pattern equations now describe a fixed affine subspace \(U\) of the unchanged high prefix. The case is active precisely when a single affine equation \(S_i(a)=\varepsilon\) holds. Discard empty \(U\)'s.

Each retained case has codimension at most \(L-1\) within its free prefix space, because there are only \(L-1\) relative pattern tests. The number of cases is polynomial in the size of the pattern list and the clock dimensions.

## Avoidance on one case pins the high tail

All the relative pattern bits hold on \(U\). To avoid a pattern in an active case, its first evaluated mark must have the opposite value from the first bit of the pattern at every point of \(U\). Parametrize \(U\) affinely. If the restricted pure quadratic part in its free coordinates is nonzero, this is impossible. Otherwise the linear coefficients of the restriction must vanish, and its value at one representative must equal the opposite bit.

For a crossing case the variable coefficients involving the high prefix come from \(b_{\mathrm{hi},>i}(a)\). For a case wholly within a block they come from the entire \(b_{\mathrm{hi}}(a)\). In either case the requirement that the linear coefficients vanish pins this tail to an affine coset of dimension \(\operatorname{codim} U\le L-1\). This is a system of independent coefficient equations along the direction space of \(U\). Enumerate the at most \(2^{L-1}\) tail values allowed by the system. The additional requirement at the chosen representative is one equation with quadratic part equal to that of \(c(a)\).

## Choose the first active case

Order the cases wholly within one block first, then the crossing cases in increasing carry position. Break ties arbitrarily. Enumerate which retained case is the first active one, with one extra case for none. Force every earlier guard false and the selected guard true. Each is an affine condition, since a guard is a single affine equation or is automatically true. With no active case these conditions already suffice.

Otherwise enumerate the allowed high tail of the selected case. If it is a within-block case, all the high clock slopes are now known. If it is a crossing case at \(i\), its guard pins \(S_i(a)\) and the tail enumeration pins every \(b_{\mathrm{hi},j}(a)\) with \(j>i\). Every later guard \(S_{i'}(a)\) for \(i'\ge i\) is thus determined, since
\[
 S_{i'}(a)=S_i(a)+\sum_{i<j\le i'} b_{\mathrm{hi},j}(a).
\]
Check every later active case's polar test and its linear restriction on the now-known tail. The representative-value equations that remain share the same \(c(a)\) and differ by affine terms. Subtract one reference equation to leave affine constraints and at most one quadratic equation in \(a\).

The branches partition the candidates by their low slopes, first active case and tail slopes. Thus exact counting reduces to summing the solution counts of these disjoint systems. After eliminating the affine equations, count the zeros of one quadratic \(P\) on a Boolean cube via its Walsh sum \(\sum_x(-1)^{P(x)}\). For a remaining mixed term write \(P=x_1x_2+x_1A(y)+x_2B(y)+C(y)\) and sum over \(x_1,x_2\). The result is \(2(-1)^{A(y)B(y)+C(y)}\), which leaves a quadratic polynomial in fewer variables. With no mixed term the final sum is zero for a nonconstant affine polynomial and otherwise is its signed cube size. The zero count is half the sum of the cube size and the Walsh sum. The whole enumeration has the claimed bound.

In particular an approach that tries to encode a certificate only by the absence of a fixed set of local motifs in a full scalar quadratic clock block cannot give an NP-hard test unless \(\mathsf P=\mathsf{NP}\). The argument leaves open variable-length gaps and multiple quadratic colour channels. With several colour bits a guard becomes a conjunction of affine tests, and forcing every earlier guard false is no longer a system of linear equations. [Finite replay](check-motif-cases.py) · [Replay output](motif-case-replay.log)
