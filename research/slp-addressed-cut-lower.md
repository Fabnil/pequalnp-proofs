# Binary addresses can force exponential DNNF cuts at width three

The input to the cut decoder is the binary layer address and a state.
A straight-line program specifies the sequence of ordered transition
tables by a finite acyclic grammar with letter and concatenation rules.
The grammar and its expansion are fixed for each family member.

There is a family on \(a\) layer address bits with \(O(a)\) grammar
productions and a fixed alphabet of four width-three tables. The graphs
are safe, with fixed start state \(1\) and fixed forbidden state \(2\).
Every nonempty contiguous product has rank exactly two. Every coherent
cut requires \(2^{\Omega(a)}\) DNNF size. One coherent cut has an
\(O(a)\)-gate ordinary Boolean circuit. The grammar contains no raw
data queries. Every fixed layer and state has a constant cut label
in a chosen cut, yet the labels cannot all be represented by one
small DNNF on the binary address.

Width two has a polynomial full-address decoder. This upper bound
also permits an SLP over parameterized tables whose individual
coordinates read one raw input bit each, provided that the graph is
safe over the full data cube.

## An SLP for a subset-sum graph

Take a read-three monotone 2-CNF \(F\) from the expander family of
Bova, Capelli, Mengel and Slivovsky, with \(v\) variables and \(m\)
clauses. Its DNNF size is \(2^{\Omega(v+m)}\). Each clause has
two positive literals on distinct variables. [Bova et al., Theorem 5](https://arxiv.org/pdf/1411.1995v3#page=10)

Use \(N=v+m\) selection bits \(b\), consisting of the original
assignment bits \(x\) and one slack bit \(s_j\) per clause. Set
\(k=2m\). Assign the selection bit for \(x_i\) weight
\(\sum_{j:\,x_i\in C_j}4^j\) and the slack bit \(s_j\) weight
\(4^j\). Write the complete list of weights as \(u_0,\ldots,u_{N-1}\).
Each weight is a sum of at most three powers of four. There are no
carries in \(\sum_i u_i b_i\). Its \(j\)-th base-four digit is the
number of true literals in clause \(j\), plus \(s_j\).
In particular,
\[
\sum_i u_i=4^m-1=2^k-1.
\]
For the target \(y_*=\sum_{j=0}^{m-1}2\cdot 4^j\), there exists a
slack assignment with \(\sum_i u_i b_i=y_*\) exactly when every
clause has a true literal.

Define \(d_i=2^{k+i}+u_i\). Start from the one-letter word \(W_0=1\).
If \(L_i=|W_i|\), put
\[
W_{i+1}=W_i\,0^{d_i-L_i}\,W_i .
\]
Induction gives \(L_i=1+\sum_{j<i}d_j\), and
\[
d_i-L_i=\sum_{j\ge i}u_j+u_i\ge0.
\]
The one positions of \(W_i\), indexed from zero, are exactly the
subset sums of \(d_0,\ldots,d_{i-1}\). Indeed, the right copy starts
at \(d_i\) and contributes precisely the old positions plus \(d_i\).
At \(i=N\) the length is exactly \(2^{k+N}\). The first and last
letters are both one.

The grammar uses \(O(v+m)\) rules. Build all zero runs \(0^{4^j}\)
with two doublings per digit. Make each \(0^{u_i}\) by concatenating
at most three of these shared runs, then build zero runs of lengths
\(\sum_{j\ge i}u_j\) by a suffix concatenation for each \(i\).
Concatenating the last run with \(0^{u_i}\) gives the required gap
length \(d_i-L_i\). Each word update uses two concatenations.
Empty concatenations can be omitted. Rule references have
\(O(\log(v+m+2))\) bits, so the binary description length is
\(O((v+m)\log(v+m+2))\).

Write the layer address with \(N\) high bits \(b\) and \(k\) low bits
\(y\). Since the sum of the low weights is at most \(2^k-1\), its
value is the position of a one exactly when
\[
W_N[b,y]=1 \quad\Longleftrightarrow\quad y=\sum_i u_i b_i.
\]
Condition any DNNF for this address function on \(y=y_*\), then
existentially forget the slack bits. Both transformations preserve
DNNF and need no size increase. Conditioning substitutes constants.
Forgetting replaces both polarities of each forgotten bit by true,
since existential projection distributes over a decomposable AND
as well as OR. The resulting function is \(F(x)\).
Thus the address function has DNNF size \(2^{\Omega(k+N)}\).
It has a linear-size ordinary circuit that computes the two-bit
sum of the two clause bits and its slack bit for each digit, compares
with the corresponding low address bits and combines the tests.

## Forcing the address function in a safe graph

For a one/zero word \(W\), put the two states
\((W[t],W[t]+1)\) at layer \(t\). Between consecutive layers use the
following transition table, written as its values on \(0,1,2\).

| Consecutive bits | Table |
| --- | --- |
| \(00\) | \(011\) |
| \(01\) | \(122\) |
| \(10\) | \(001\) |
| \(11\) | \(112\) |

Each table has rank two, is nondecreasing and takes the designated
ordered pair of its source to the designated ordered pair of its
target, preserving both tracks. Every nonempty product, even one
starting strictly after layer zero, therefore has rank exactly
two. Start in the lower track at \(1\) and forbid the upper track's
terminal state \(2\). The actual trajectory is safe. At every layer
\(t\), any coherent cut contains the lower track since it is actually
reached and excludes the upper track since its suffix ends at \(2\).
Thus the label at state \(1\) is exactly \(W[t]\). Setting the state
input to \(1\) transfers the DNNF lower bound to every cut.

To construct the transition SLP, annotate each bit-string
nonterminal with its first and last bit. The transition word for a
concatenation is the left transition word, its single boundary
table, and the right transition word. A bit leaf has no
transitions. This adds only a constant number of productions per
rule. There are \(2^{k+N}\) layers and \(2^{k+N}-1\) transitions.
All \(k+N\)-bit layer addresses are valid. No translation of the
address is required for the restriction to \(y=y_*\).

The backward-safe cut itself accepts state \(0\) on all layers,
state \(1\) exactly when \(W[t]=1\), and rejects state \(2\).
For every nonterminal layer this follows by checking which side of
the ordered pair the third state maps to in the displayed tables.
At the terminal layer it is precisely the allowed set \(\{0,1\}\).
This supplies the claimed linear ordinary circuit for a whole cut.

## The full-address upper at width two

At width two, a nonidentity nondecreasing table is constant.
After instantiating the raw data bits, any suffix containing a
constant has a single terminal image. That image is safe since
the actual run from a start passes through the suffix. A suffix
containing only identities leaves the state unchanged. If the fixed
start set is empty, the zero cut suffices instead.

For each template \(T\) occurring in the SLP, let \(j_T\) be its
last occurrence, using transition indices starting at zero.
Compute these positions from the rule lengths and children.
For layer address \(t\), the backward-safe cut is
\[
\operatorname{Allowed}(q)\ \lor\
 \bigvee_T \bigl([t\le j_T]\land [T(x)\ne\mathrm{id}]\bigr).
\]
Each threshold \(t\le j_T\) has a linear read-once decision diagram
in the address bits. The test \(T(x)\ne\mathrm{id}\) is the OR of
the coordinate mismatches, each controlled by at most one raw bit.
These two factors have disjoint variables. If the grammar uses
\(B\) templates and \(a\) address bits, the displayed formula has
DNNF size \(O((B+1)(a+1))\). One can also use an OBDD. Order the
unary mismatch events by decreasing \(j_T\), query the corresponding
raw variables in that order with repetitions removed on the sole
continuing branch, and at the first mismatch evaluate its threshold
on the common address order. Condition the one-bit state first.
This gives the same size bound.

## Lean verification

[SparseWordAddresses.lean](SparseWordAddresses.lean) checks the
one-position support of the doubling construction, the compressed
compilation from binary bit rules to the same number of ternary
transition rules, and the ordered transitions and rank-two
products. It proves that the actual run is safe and the
probe membership of every coherent cut gives the subset-sum bit
at the original zero-based address. The carry-free clause
encoding, the size accounting for its zero-run grammar, and the
transfer of the DNNF lower bound are proved above.
