# Affine components and short-depth separation

All cut circuits below count full-binary gates. A cut is Boolean, includes
all starts, excludes all forbidden vertices, and is forward closed along
the directed edges. A graph is safe when no directed path connects a
start to a forbidden vertex.

## Exact moments on exponentially large affine components

Fix a subspace \(H\le\mathbb F_2^n\) of dimension \(h\). Use as internal
edges \(x\to x+a_j\) for a supplied spanning list of generators \(a_j\)
of \(H\). These edges make both directions of every available step
possible. Thus every cut is constant on each \(H\)-coset. Fix a
surjective quotient map \(\pi:\mathbb F_2^n\to\mathbb F_2^m\) with
kernel \(H\), where \(m=n-h\). It is computed in \(O(nm)\) gates.

For an integer feature \(u\) on vertices write
\(\bar u(i)=\sum_{\pi(x)=i}u(x)\). Suppose a joint circuit supplies
\(\bar u\) for all prescribed features and the two Boolean projected
pin predicates

\[
 P(i)=\mathbf1[\exists x:\pi(x)=i,\ S(x)],\qquad
 Q(i)=\mathbf1[\exists x:\pi(x)=i,\ T(x)].
\]

The exact aggregate counts of pins are unnecessary. Appending
\(P,Q\) as features of the quotient label preserves all pins because
their true-label sums respectively attain the total and zero.
Every achievable feature profile of a feasible cut therefore has a
small representative, by exact integer feature reconstruction on
the quotient. The gate cost is the cost of \(\pi\), the shared
aggregate-and-pin feature circuit, and a polynomial in \(m\), the
number and signed bit lengths of the aggregate features. The conclusion
uses no size bound on the cosets or on the original cut.
[Exact integer reconstruction](CubicExactMomentSynthesis.md)

There may also be a crossing edge relation of rational rank \(r\).
Choose anchor rows and columns as in exact reconstruction with blocks.
If the integer sums on each coset of the resulting \(2r\) anchor
features are included in the aggregate circuit, exact preservation
of these quotient features preserves the full crossing edge counts.
In particular, preserving the zero count of incorrectly oriented
crossing edges preserves closure. This requirement concerns the
aggregate anchor wires, which can be more expensive than evaluating
adjacency on a single pair of vertices.
[Anchor factorization for crossing edges](BlockCutMoments.md)

A conjunction of fixed input literals has a particularly simple
exact aggregate. In a basis write \(x=Ri+By\), where \(y\in\mathbb F_2^h\)
and the columns of \(B\) span \(H\). On coordinates \(J\) the
conjunction means \(B_Jy=b-R_Ji\) for a prescribed bit vector \(b\).
With \(r_J=\operatorname{rank}(B_J)\), its aggregate is the constant
\(2^{h-r_J}\) multiplied by the test that this affine system is
consistent. Its consistency is checked by fixed parity checks on
\(i\). Projections of pins given by polynomially many affine systems
also have polynomial-size circuits by elimination. This gives
polynomial overhead per supplied conjunction for this class of pins,
even if each component has \(2^{\Omega(n)}\) vertices. It therefore
preserves logarithmic-order AND profiles with quasipolynomial gates.

## The boundary with arbitrary circuit pins

For integers \(m,s\) consider graphs whose vertices are \((x,y)\),
with \(x\in\{0,1\}^{m}\) and \(y\in\{0,1\}^{s}\), and whose edges
flip a single bit of \(y\) in either direction. The two pins are
arbitrary input circuits \(S,T\). We can replace the fixed topology
with the following acyclic version. For each \(x\), join the root of
an upward directed complete binary tree of depth \(s\) to the
root of a downward directed complete binary tree of depth \(s\).
Use \(y\) as the leaf address in each tree. The pins \(S(x,y)\)
and \(T(x,y)\) live on the left and right leaves respectively.
The topology has indegree and outdegree at most two, total degree
at most three, and depth \(2s+1\). The edge circuit is polynomial
in \(m+s\). A vertex can use a tree side bit, a binary depth, and a
zero-padded prefix of \(y\). An edge checks equality of the \(x\)
fields and the parent-child prefix relation, or it checks the
single root-to-root link.

Define the two projected pin languages at this input length by

\[
 U=\{x:\exists y,\ S(x,y)=1\},\qquad
 W=\{x:\exists y,\ T(x,y)=1\}.
\]

In both topologies, safety is equivalent to \(U\cap W=\varnothing\).
In the tree topology, any start in a block reaches the left root,
which in turn reaches every right leaf in its block. Any cut's
restriction to left roots is therefore a separator of \(U\) from
\(W\). In the cube topology a cut is constant on the fibre, so
one uses the labels at \(y=0^s\). Conversely, a separator repeated
unchanged throughout each block is a feasible cut for either
topology. Root restriction and repetition are literal substitutions
up to a constant overhead, and the edge circuit contains neither
of the verifier circuits. [Finite projection and forcing lemma](ProjectedPinCuts.lean)

This yields two distinct equivalences, for either topology.

- Every polynomial-time constructible family of safe instances with
  parameters and circuit descriptions polynomial in the family input
  length has polynomial-size cuts if and only if every disjoint NP
  pair has a separator in \(\mathsf{P/poly}\).
- There is one polynomial bound on the size of a cut for all safe
  instances, in the vertices' address length plus the pin descriptions'
  bit length, if and only if every disjoint \(\mathsf{NP/poly}\) pair
  has a separator in \(\mathsf{P/poly}\).

For the first equivalence transfer from uniform polynomial-time
witness verifiers to graph pins, padding witness lengths if needed.
In reverse, a polynomial-time constructible safe family gives two
NP languages on its \(x\) words by existential projection. If the
quotient word size varies differently from the family index length,
use padded pairs of the unary family index and the quotient word.
The combined lengths remain polynomial and a separator specializes
to the needed quotient length.

For the second equivalence the same transfer works from nondeterministic
polynomial circuit families, or polynomial-time verifiers with advice.
A circuit for the cut obtains the separator by restricting to the probe.
For the converse suppose no universal polynomial bound exists.
Choose safe instances of distinct, increasing description-plus-address
lengths \(N_j\) whose minimum cut sizes exceed \((N_j+2)^j\), allowing
indices to be thinned so that the exponents strictly increase.
This is possible because for each bounded length there are only
finitely many descriptions, each with a feasible cut of finite size.
At length \(N_j\) give both witness verifiers the instance description
as advice and encode \(x\) by fixed zero padding to length \(N_j\).
At unused lengths take both languages empty. The two resulting
languages are disjoint and in \(\mathsf{NP/poly}\). A polynomial-size
separator on the padded words would give polynomial-size cuts for
these instances, a contradiction. The use of nonuniform verifiers in
this argument is essential. Taking the pair on all arbitrary encodings
without a promise would not ensure disjointness, and testing safety
would add an extra complexity condition.

The ordinary disjoint-NP-pair separation question is a proof-complexity
hypothesis, studied for instance through canonical pairs and feasible
interpolation. The equivalences give a boundary in the pin predicates
even with a fixed, short-depth, bounded-degree graph topology. They
make no circuit lower bound for a particular pair.
[Disjoint NP pairs and feasible interpolation](https://www.sciencedirect.com/science/article/pii/S0304397507000783)
