# Exact statistical queries and succinct directed cuts

Let $X=\{0,1\}^n$ and fix an arbitrary domain $A\subseteq X$. For an
integer feature $f$ and a Boolean table $z$ write
$L_f(z)=\sum_{x\in A}f(x)z(x)$. Size counts arbitrary two-input Boolean
gates with unrestricted depth and fan-out.

## Exact linear statistics

If $D$ Boolean features are computed jointly at size $G$, every table
$z$ admits a single table $w$ of size $G+\operatorname{poly}(n,D)$
with $L_f(w)=L_f(z)$ for all the features. Signed integer features of
bit length $b$ give size $G+\operatorname{poly}(n,D,b)$. The feature
wires are shared by the whole circuit. It requires no membership test
for $A$ and the construction is nonuniform.

The Boolean result adapts Uwe Schwarz's checked exact moment proof.
The accepted learner already works on arbitrary feature vectors. The
new compiler pays a shared feature circuit once and combines $R$
Boolean votes with an $O(R\log(R+1))$ majority circuit.
[Accepted theorem](https://opengoat.com/c/pnp/t/e08dc2995f69b46c1f85b7a0d8e14d9e2c4f7a002767ba37912e93fcd96491e3.json)
· [Generic Boolean-feature compiler in Lean](CubicMomentSynthesis.lean)

For bounded signed integers take $Q=2^{n+b+1}$ and choose the
lexicographically least Boolean table in the exact profile. At every
positive location, its feature vector plus any subset of later signed
feature vectors is nonzero. Otherwise flipping those entries would
preserve the profile and improve the lexicographic order. Reduction
modulo $Q$ preserves this nonzero condition because any coordinate
sum has magnitude at most $2^n2^b<Q$.

Apply the character-product argument with $T=\Theta(D\log_2 Q)$
and weak edge $\Omega(T^{-2})$. Each phase is a linear combination
modulo $Q$, evaluated by additions and multiplications by hardwired
constants of $n+b+1$ bits. A threshold of its sine is a union of at
most two residue intervals. Suffix tests and singleton tests cost
$O(n)$ gates. Boosting uses $O((n+1)T^4)$ votes. The arithmetic
variant and its bounds are in the text.

## Adaptive linear-query tests

Suppose a tester accesses $z$ only through exact $L_f(z)$ queries, with
at most $q$ queries per run, feature size at most $g$, value length at
most $b$, and at most $r$ random bits. For every $z$ one table $w$ of
size at most
$$
q2^r g+\operatorname{poly}(n,q2^r,b)
$$
reproduces the entire transcript for every seed. List the actual
features queried on $z$ for all seeds and match them simultaneously.
At a fixed seed, a matching transcript so far makes the next query
identical, and the preselected feature match gives the same answer.
No computational restriction is placed on work between queries.

For polynomially many polynomial-size queries and $O(\log n)$
random bits, any transcript-based acceptance probability of an
arbitrary table can be reproduced by a polynomial-size circuit.
A tester with perfect soundness against all polynomial-size circuits
has a further restriction without a bound on the number of random
bits. One accepting path, with its fixed seed, already supplies a
small-circuit table that follows that accepting path. The latter
conclusion requires a seed of positive probability.
[Lean transcript induction](StructuredBooleanMeasurements.lean)

## Low-rank quadratic statistics

Let $E:X\times X\to\{0,1\}$ have an edge circuit of size $g_E$ and
rational rank $h$ on $A\times A$. For $u,v\in\{0,1\}$ set
$$
B_{E,u,v}(z)=\sum_{x,y\in A} E(x,y)
     \mathbf 1[z(x)=u]\mathbf 1[z(y)=v].
$$
Choose rows $I$ and columns $J$ of a nonsingular $h$-square minor $C$.
Then $E(x,y)=E(x,J)C^{-1}E(I,y)$ on $A\times A$. The $2h$ Boolean
fixed-row and fixed-column features cost at most $2hg_E$ gates.
Their counts with either label are determined by their counts with
label one and their known totals. The displayed factorization writes
each $B_{E,u,v}$ as a linear combination of products of those counts.
The inverse is used in the proof. The synthesis circuit only uses
Boolean evaluations of the fixed rows and columns. Rank zero gives
four zero counts.

Thus $D$ additional Boolean features with joint cost $G$, together
with all four pair counts, admit a common exact representative of
size $G+2hg_E+\operatorname{poly}(n,D+2h)$. For several kernels add
their feature counts and costs. A separable tensor decomposition
works for higher-order label counts by the same product identity.
[Lean factorization](StructuredBooleanMeasurements.lean)

There is also a modular variant. Use ranks $h_p$ over the fields
$\mathbb F_p$ for a finite set of distinct primes whose product
exceeds $|A|^2$. Select the anchor features in each field. The
integer pair counts of the original and constructed tables then
agree modulo every prime. Since each count is in $[0,|A|^2]$, they
are equal. The total number of additional features is $2\sum_p h_p$.

For $A=X$, let $S,T$ be start and forbidden indicators. The
equalities $L_S(z)=\sum_xS(x)$, $L_T(z)=0$, and $B_{E,1,0}(z)=0$
express that the selected set includes the starts, excludes the
forbidden vertices and is forward closed on edges. Thus every
achievable unary profile of coherent cuts has a small representative
whenever the relevant rank and the feature and graph circuit sizes
are small.

## Rank limits the number of marked edges needed on a path

Mark any subset of the directed edges of a finite graph and let
$M$ be its marked adjacency matrix, with entries zero or one. For
any field and any reachable pair there is a path between them using
at most $\operatorname{rank}M$ marked edges. Choose a walk minimizing
the number $k$ of marked edges. Index their departures $u_1,\ldots,u_k$
and arrivals $v_1,\ldots,v_k$ in order. The square submatrix
$M[u_i,v_j]$ has ones on the diagonal. For $i<j$, any marked edge
$u_i\to v_j$ would replace a subwalk containing at least two marked
edges with one. Thus the minor is lower triangular with determinant
one. This argument works in every characteristic. Cycles can be
removed from the walk without increasing its cost.
[Lean rank inequality](MarkedPathRank.lean)

Partition the graph into blocks of at most $s$ vertices and mark the
edges crossing between blocks. If this matrix has rank at most $h$,
replace each unmarked segment of a least-crossing walk by a simple
path inside its block. Every reachable pair has a path of length
at most $(h+1)(s-1)+h$. The internal adjacency rank is arbitrary.
With $n$-bit vertices, polynomial-time edge tests and promised
polynomial bounds on $s$ and $h$, this is a polynomial-size
certificate of reachability in a succinct graph. The certificate
verifies a path and requires no separate verification of the promise.
This complements the existence of exact small cuts with specified
feature moments. [Block reconstruction](BlockCutMoments.md)

The length bound is tight on $h+1$ directed chains of $s$ vertices,
joined in order by one marked edge from the last vertex of each
chain to the first of the next. The marked matrix has rank $h$
and the unique path across all chains has the stated length.

## A single unrestricted edge count

The following statements are equivalent.

1. $\mathsf{PSPACE}\subseteq\mathsf{P/poly}$.
2. There is one polynomial $P$ such that every safe succinct DAG
   on $n$-bit vertices has a feasible cut of size at most $P(n+\ell)$,
   where $\ell$ is the combined bit length of the edge, start and
   forbidden circuit descriptions.

Safety means no directed path from a start to a forbidden vertex.
Assuming statement 1, reachability from the start set, with the
graph descriptions included in the input, is in PSPACE. Guess a
path with at most $2^n$ vertices while retaining only the current
vertex, a counter and polynomial circuit-evaluation space. Use
$\mathsf{NPSPACE}=\mathsf{PSPACE}$. Hardwire the descriptions into
a polynomial-size circuit for this one reachability language.
The reachable set gives the required cut.

For the converse fix a deterministic polynomial-space decider for any
language $L$. At input length $m$ use one graph for all $m$-bit words
$a$. Each word indexes a block with a reverse configuration copy
$R(j,c)$, a forward copy $F(j,c)$, and a probe $p_a$. Here $c$ is a
configuration and $0\le j\le T_0$ with $T_0=2^{\operatorname{poly}(m)}$
a common time bound. Make halting states absorbing and write $\sigma$
for the local transition. Insert the edges
$$
R(j+1,\sigma(c))\to R(j,c),\qquad
F(j,c)\to F(j+1,\sigma(c)),\qquad
R(0,c_a)\to p_a\to F(0,c_a),
$$
where $c_a$ is the initial configuration and the first two edge
families use $j<T_0$. The DAG uses accepting reverse vertices at
$T_0$ as starts and rejecting forward vertices at $T_0$ as forbidden.
Any path crossing both boundaries would require the same deterministic
run to accept and reject, so the graph is safe.

For an accepting input the reverse run reaches the probe from a
start, forcing label one. For a rejecting input the forward run
reaches a forbidden vertex, forcing label zero. The vertex encoding
and the local transition, edge and boundary circuits have size
$\operatorname{poly}(m)$. The probe address simply copies $a$ and
fixes the remaining bits. Restricting a circuit from statement 2
to those addresses computes $L$ with polynomial-size circuits.

Lean checks the finite factorization, zero-violation implication,
transcript induction, and both directions of probe forcing. The
circuit bounds and PSPACE reductions are proved in the text.
[Finite proofs](StructuredBooleanMeasurements.lean)
