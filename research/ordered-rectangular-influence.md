# Ordered rectangular decoders cannot consume many freshly written bits

Let \(F:\{0,1\}^n\to\{0,1\}^m\) be nondecreasing in numerical binary order with every output bit of exact degree at most \(d\) over a field. The least significant input coordinate has index zero. If an input bit at index \(i\) influences any output bit, then
\[
i\ge n-m-d+1.
\]
In particular, a quadratic ordered decoder from \(s+k\) bits to an \(s\)-bit upper register can use at most the most significant of its \(k\) lower input bits, even when the other bits are made available as fresh data at every layer.

## A breakpoint bound for one input bit

Take an output bit influenced by input \(i\). Its \(i\)-difference is a nonzero multilinear polynomial of degree at most \(d-1\) in the remaining \(n-1\) inputs. It is nonzero on at least \(2^{n-d}\) Boolean assignments. To see the support bound, choose an inclusion-maximal nonzero monomial in the difference polynomial. Every fixing of the other variables preserves the coefficient of that monomial, so every assignment outside the monomial extends to at least one nonzero assignment.

Each assignment in this support gives two ordered inputs \(x\) and \(x+2^i\) with distinct outputs. Their interval contains at least one breakpoint, an integer \(b\) with \(F(b-1)<F(b)\) and \(x<b\le x+2^i\). A fixed breakpoint is available to at most \(2^i\) such pairs because the lower endpoints lie in \([b-2^i,b-1]\). There are at most \(2^m-1\) breakpoints. Therefore
\[
2^{n-d}\le (2^m-1)2^i < 2^{m+i},
\]
which gives the claim. When \(s+j\) upper output bits are retained from \(s+k\) input bits, at most the top \(j+d-1\) of the \(k\) added bits can affect those outputs.

For quadratic maps there is also a proof using ranks of blocks. A nonzero quadratic coefficient between two lower bits would give at least one increase in each of the \(2^s\) upper-prefix blocks. The range has room for only \(2^s-1\) increases. Thus in each upper block the lower-bit map is affine. The nonzero input columns of an ordered affine map form a most-significant suffix, and each contributes a distinct image pivot. Any column which is nonzero for some upper prefix is nonzero in at least half the prefixes, since its coordinate functions are affine in the prefix. A second nonzero column would then give at least three increases on at least half the blocks, exceeding the available range.

## Consequence for a fixed rectangular upper update

Suppose the whole transition word on \(s+k\) state bits has the form
\[
(y,a)\longmapsto \bigl(\Phi(y,a),\tau(t)\bigr)
\]
with the same ordered rectangular upper map \(\Phi\) of degree \(d\) at each time. The \(k\)-bit scratch \(\tau(t)\) depends only on the address and has bounded clock degree \(D\). These hypotheses permit arbitrary initial scratch at the queried layer. For fixed \(d,D\), if \(2^s\) is polynomial in the description length then a suffix trajectory and its suffix-safe cut are computable in deterministic polynomial time.

First, the upper trajectory is monotone after its first strict move, regardless of the sequence on the scratch register. If it moves from \(y\) to \(y'>y\) on scratch \(a\), then \(\Phi(y',b)\ge\Phi(y,a)=y'\) for all scratch values \(b\), since every input with upper part \(y'\) exceeds every input with upper part \(y\). This property persists while the upper state remains at \(y'\), and applies again at each later strict increase. The analogous argument holds for a strict decrease. So at most \(2^s-1\) strict changes occur.

Next, at any fixed upper state \(y\) the predicate \(\Phi(y,\tau(t))\ne y\) depends on at most \(d-1\) scratch bits by the breakpoint argument. Represent its Boolean truth table multilinearly over the clock polynomials' coefficient field. Composing gives a clock polynomial of degree at most \((d-1)D\). One can find its first nonzero in any interval in polynomial time. Partition the interval into binary-prefix subcubes. On each subcube a bounded-degree multilinear polynomial vanishes if and only if it vanishes at all points with Hamming weight at most its degree in the free bits. Binary search then locates the first strict change. The lag of one letter in \(\tau\) only shifts the endpoints of the addresses searched, after explicitly evaluating the first step from its supplied scratch. The bottom bits at the terminal layer are given by the last local \(\tau\), or by the initial scratch if the suffix is empty. This gives the claimed trajectory algorithm without evaluating all times.

## Scope for Gray-clock tests

A reflected binary Gray sequence has linear coordinate functions over \(\mathbb F_2\) in the binary address. Its adjacent codewords differ at one coordinate, and every coordinate appears among these changes. For an NAE-3SAT formula with literal values \(a_j(x),b_j(x),c_j(x)\) in clause \(j\), define its two quadratic time taps as
\[
\left(\sum_j \operatorname{Gray}(t)_j(a_j(x)+b_j(x)),\
      \sum_j \operatorname{Gray}(t)_j(b_j(x)+c_j(x))\right).
\]
The sums are in \(\mathbb F_2\). If coordinate \(j\) flips, the two adjacent tap vectors are equal exactly when all three literals in clause \(j\) agree. Thus satisfying the formula is equivalent to absence of an equal adjacent pair of tap vectors. This shows how numeric adjacency evades the affine-cylinder argument for direct degree-two witness scans.

The rectangular result blocks a natural ordered implementation of this test. An upper register with fixed quadratic \(\Phi\) cannot read both freshly written tap bits, and at polynomial persistent width such a fixed rectangular pipeline admits the explicit suffix algorithm even if more tap bits are supplied. The general joint-degree-two model can vary the upper map with time. These arguments do not decide that model.

The breakpoint arithmetic and the monotone-after-a-strict-move lemma are checked in Lean. The support-union argument, Gray construction and algorithm are proved in text. [Lean](OrderedRectangularInfluence.lean) · [Axiom audit](rectangular-influence-audit.log)
