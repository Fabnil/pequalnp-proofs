# Exact local cost of encoding source nonemptiness into one affine support

Let X be an arbitrary N-bit source support. For every output point y in F₂^p, a fixed deterministic point evaluator may query at most d source bits to decide whether y lies in A(X). Assume A(X) is always empty or affine, and assume A(X) is nonempty exactly when X is nonempty. Then d≥⌈N/2⌉, independently of output arity p. A one-bit output reaches equality. For the sparse domain |X|≤s the same argument gives d≥⌈s/2⌉. The reduction need not preserve witnesses or recover the source, and there is no computation bound apart from membership queries.

## An exact finite-field polynomial

Work over F₃. A depth-d deterministic decision tree has a polynomial of degree at most d, by adding the accepting leaf products of literals and multilinearizing. Sum these polynomials over output points, giving Q(X) of degree at most d. Its value on each Boolean source is the cardinality of A(X) reduced modulo three. The cardinality is zero or a power of two. Every power of two is ±1 in F₃. Consequently Q(X)^2 is precisely the source nonemptiness bit. Its degree is at most 2d. [Lean finite-field check](AffineModThree.lean)

Over F₃ as over the reals, the unique multilinear polynomial for OR on the N-bit cube is 1−∏_{i=1}^N(1−X_i). Uniqueness follows by evaluating at each subset and recursively recovering the coefficient on that subset. The full-degree coefficient is ±1 and hence nonzero. The same argument on s free bits, fixing all other bits to zero, covers the sparse promise. Total degree cannot increase under Boolean multilinearization, proving 2d≥N or 2d≥s respectively.

Partition the source addresses into two groups of sizes at most ⌈N/2⌉. In a one-bit output, mark coordinate 0 exactly when the first group is occupied and coordinate 1 exactly when the second is occupied. Each membership check just scans its group. Every subset of the two-point space is empty or affine. This attains the unrestricted lower bound, including N=1 and the possibility of an empty second group.

The same lower bound holds if the only promise on output shape is that each cardinality is zero or a power of two. Geometry is sufficient for that premise. The proof uses exact output correctness. Bounded-error averaging in characteristic three does not produce a real bounded acceptance polynomial. The separate real-degree method gives the randomized bound with its output-arity factor. [Randomized and adaptive budgets](affine-support-query-degree.md)

## Separate component evaluators and the opaque-union distinction

Suppose the reduction gives k separate affine-or-empty output component evaluators and their union is nonempty exactly when X is nonempty. Let d_i be the depth for the i-th evaluator, and let Q_i be its cardinality polynomial over F₃. Now

    1 − ∏_{i=1}^k (1 − Q_i(X)^2)

is exactly source OR, with degree at most 2∑_i d_i. Hence ∑_i d_i≥⌈N/2⌉, and a common depth bound is at least ⌈N/(2k)⌉. This common-depth bound is attained by splitting the source into at most 2k groups, using two group tests per tagged output line. The input arity, decision complexity of individual point tests, and the tag bits are all independent parts of this model. No separate treatment of component overlaps is needed because only nonemptiness is tested.

The same argument cannot start from the single cardinality of the total opaque union, even when promised at most two components. For every integer modulus m>1, write m=2^h m_odd. Choose a multiple t≥2 of the multiplicative order of 2 modulo m_odd, taking t=2 if m_odd=1. Choose two distinct linear spaces of dimension h+t−1 with common intersection of dimension h. Their union has cardinality 2^(h+t)−2^h=2^h(2^t−1), a positive multiple of m. Such spaces exist in an ambient space obtained by adjoining two disjoint (t−1)-dimensional direction blocks to their common h-dimensional space. Thus no fixed modulus, or finite collection of moduli via their least common multiple, distinguishes all nonempty two-affine unions from the empty support by total cardinality alone. This does not preclude using separate component counts, extra geometric observables, or a modulus that depends on output arity.
