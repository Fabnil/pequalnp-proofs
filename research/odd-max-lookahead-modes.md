# A bounded set of control bits for extremal lookahead over odd fields

Fix \(d\ge2\) and a field of characteristic other than two. Let \(F_t\)
be a binary-indexed word of nondecreasing maps on the full \(s\)-bit
numerical chain, with Boolean output rows of joint degree at most \(d\).
Assume that the legal time range is a complete aligned clock cube. Number
state positions from most to least significant and put \(r=d-1\).
The [ordered influence bound](ordered-rectangular-influence.md) permits
row \(i\) to read at most through raw bit \(x_{i+r}\). Call its difference
in that bit the **extremal derivative**, when \(i+r\le s\).

There are at most
\[
  2^r\bigl(r+\lfloor r/2\rfloor+1\bigr)
\]
distinct nonzero extremal derivatives on the entire joint clock and
state cube. Each reads at most \(r+\lfloor r/2\rfloor\) raw state and
clock bits in total. In the cubic case there are at most **twelve**
distinct nonzero derivatives and at most **thirty-six** relevant raw
bits across all of them. There is no block or fibre-size promise.

## The extremal support is exactly a signed equality system

Fix a clock. Every higher output row misses \(x_{i+r}\), and monotonicity
makes the derivative \(D_i\) Boolean. It depends on the \(i+r-1\) bits
above this bit. If the derivative is nonzero, it has support of size at
least \(2^{i-1}\), since it has degree at most \(r\). Each supporting raw
prefix gives two images differing first in row \(i\). Two such prefixes
cannot have the same output prefix above row \(i\), by comparing the upper
endpoint of the earlier pair with the lower endpoint of the later pair.
Thus the active input prefixes enumerate *all* \(2^{i-1}\) possible
output prefixes above row \(i\), in order. This is the extremal-prefix
exhaustion used in the characteristic-two
[capacity argument](max-lookahead-capacity.md).

Choose a nonzero degree-\(r\) monomial in the state variables of \(D_i\).
One exists, since a polynomial of smaller state degree would have support
larger than \(2^{i-1}\). Its coefficient is independent of the clock
because the joint degree of the derivative is at most \(r\). Hence if the
row is extremal at any clock, it is extremal at every clock of this cube.
Write its chosen variables as \(v_1,\ldots,v_r\) and the other raw
variables, including clock bits, as \(z\). After fixing \(z\), the same
nonzero top monomial survives on the \(r\)-cube. Exhaustion forces exactly
one active assignment \(\alpha(z)\) on each such cube. In its unique
squarefree representation the restricted derivative is
\[
  \prod_{j=1}^r \bigl(1-\alpha_j(z)+(2\alpha_j(z)-1)v_j\bigr).
\]
The coefficient \(c\) of the full product of the \(v_j\)'s is
\(\prod_j(2\alpha_j(z)-1)\) and is constant. The coefficient of the
product omitting \(v_j\) is \(-c(1-\alpha_j(z))\). The latter coefficient
is affine in \(z\) by the joint degree bound. Hence \(\alpha_j\) is a
Boolean affine function, and is a constant or one literal over any odd
field. For the rigidity statement, two nonzero affine slopes on a
two-variable Boolean face would force a third value beyond zero and one.
The constant sign of \(c\) requires every relevant variable of \(z\) to
occur in an even number of the literals \(\alpha_j\). There are therefore
at most \(\lfloor r/2\rfloor\) additional variables.

Equivalently, \(D_i=1\) imposes fixed pin values and groups of equal or
complementary bits. Each variable of \(z\) used by these equations is
joined to its own group of pins. At a fixed clock a group with a clock
variable becomes a set of fixed raw pins. Every essential **state**
variable has the same status at every clock. Given the clock and a
higher raw prefix, the fraction of completing states with \(D_i=1\)
is either zero or a fixed \(2^{-h}\). The number \(h\) depends on the
prefix boundary and the group locations. It does not depend on the
clock or on the actual values of the prefix. To see this, each group
with some fixed member forces the remaining group values, and an entirely
free group of \(k\) bits contributes a factor \(2^{-(k-1)}\). Inconsistent
requirements give zero.

For \(d=3\), a fixed clock activation is either a two-bit pin pattern
or equality of three signed raw bits. A pinned pair can vary with one raw
clock bit, in which case its sign parity is fixed and the two clock
values choose complementary pairs.

## Weighted fibres and disjoint activation modes

Take two extremal rows \(i<j\), and put \(b_i=x_{i+r}\). At a fixed
clock, a fibre of the rectangular projection from the first \(i+r\)
raw bits to the first \(i\) output bits has exactly one distinguished
raw prefix coming from an active \(D_i\)-pair. The remaining raw
prefixes in the fibre are paired, differing only in \(b_i\). Indeed each
output prefix above row \(i\) gets one active pair, with the two endpoints
sent to the two different row-\(i\) values. Every inactive pair is sent
to one row-\(i\) value. In particular each such fibre has odd size.

Fix an output prefix \(p\) through row \(i\), and for an input prefix
\(a\) through \(b_i\), let \(w(a)\) be the fraction of extensions
activating \(D_j\) on its \(j+r-1\)-bit context. Exact prefix exhaustion
for \(D_j\) gives precisely \(2^{j-1-i}\) active \(j\)-prefixes with
output prefix \(p\). A prefix through \(b_i\) has \(2^{j-1-i}\)
extensions on that larger context. Therefore
\[
   \sum_{a\text{ in the fibre for }p} w(a)=1 .
\]
This also holds for consecutive extremal rows.

Suppose that \(D_j\) ignores \(b_i\). Then every paired inactive
contribution is repeated twice. Scale by \(2^h\), where
\(w(a)\in\{0,2^{-h}\}\). The distinguished active prefix contributes
zero or one, and every other contribution is even. If \(h=0\), its
contribution must be one and all others zero, giving \(D_j=D_i\).
If \(h\ge1\), parity forces its contribution to be zero, giving
\(D_jD_i=0\). Since \(h\) is fixed across the clock cube, one of these
outcomes holds on the entire joint cube.

Take one representative row for each distinct extremal derivative.
Connect representatives whose joint supports intersect. For row \(j\),
every earlier neighbor's pivot \(b_i\) must occur among the controls of
\(D_j\), since the equations above otherwise force equality or
disjointness. Distinct \(i\)'s have distinct \(b_i\)'s. Greedy coloring
in output row order uses at most \(r+\lfloor r/2\rfloor+1\) colors.
Every color consists of pairwise disjoint subsets of density
\(2^{-r}\), so contains at most \(2^r\) representatives.

For a cubic row with two raw pin controls there are at most two
earlier neighbors. For a triple equality test, its most significant
control cannot be a pivot of an earlier extremal row. If it were,
on every prefix through that pivot the two remaining controls are
free and exactly one joint assignment activates the test. All weights
would be \(1/4\), requiring a fibre of size four contrary to its odd
size. Hence a triple also has at most two earlier neighbors, and
three colors give twelve representatives.

All nonzero derivatives and their control sets can be extracted by
squarefree coefficient inspection. For a legal interval, apply this
statement separately to its aligned clock cubes. The result describes
which inputs control the farthest rightward dependencies. It leaves
possible one-bit dependencies unrestricted, including the
[one-bit-lookahead hardness family](one-bit-lookahead-hardness.md).
Lean checks the omitted-pin coefficient identity and the weighted
fibre parity used in the proof.
[Lean](OddExtremalLookahead.lean) · [Axiom audit](odd-extremal-lookahead-audit.log)

