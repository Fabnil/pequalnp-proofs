# Smart reductions to exact affine cardinality

Let \(X\subseteq [N]\) be an unknown set accessed by point-membership queries. A reduction can also request the exact cardinality of a set \(A_X\) given by a membership decoder. At each reachable transcript node the decoder is fixed by the previous answers. Let \(d_v\) bound its point-query depth on every queried point, and let \(R_v\) bound the number of distinct possible cardinalities of \(A_X\) among inputs reaching this node. The query can instead return any fixed function of that cardinality, such as affine dimension, or one rank bit. The condition on the cardinality is needed only when that node is reached. Computation independent of the hidden membership bits is free.

Charge one unit to each direct point query in the reduction, and \(d_v(R_v-1)\) to each cardinality query at node \(v\). Let \(B\) be the maximum total charge on a genuine run. If the reduction is deterministic and decides \([X\ne\varnothing]\) exactly for every \(X\), then \(B\ge N\). If it is randomized, has success at least \(2/3\) at every \(X\), its charge is at most \(B\) on every tape, and the promises hold on every tape, then \(B=\Omega(\sqrt N)\).

For a query set promised to be nonempty affine on \(r\) witness bits, one may take \(R_v=r+1\). If the possible ranks form a public window of size \(R\), charge only \(d_v(R-1)\), irrespective of absolute rank or output width. An exact fixed rank has zero charge because its answer is constant. For empty-or-affine output one may take \(R_v=r+2\). For a union of at most fixed \(k\) affine spaces, inclusion–exclusion writes the cardinality as a signed sum of at most \(2^k-1\) terms, each zero or a power of two up to \(2^r\). Hence \(R_v\le (r+2)^{2^k-1}\) still gives an exponential obstruction when \(N=2^q\) and all arities, local depths and numbers of calls are polynomial in \(q\).

## Polynomial on adaptive transcripts

Write \(x_i=[i\in X]\). For every node \(v\) and every possible witness \(z\), the decision tree computing \([z\in A_X]\) has a real polynomial of degree at most \(d_v\). Expand each accepting leaf as a product of queried literals, or use the recursion \((1-x_i)p_0+x_i p_1\). The sum over witnesses is a polynomial \(C_v(x)=|A_X|\) of the same degree. This sum is a mathematical representation. The reduction does not enumerate the witnesses.

Let \(c_1,\ldots,c_R\) be the distinct allowed counts at this node. For the outcome \(c_i\), use the univariate indicator polynomial

\[
I_i(C)=\prod_{j\ne i}\frac{C-c_j}{c_i-c_j}.
\]

It has degree \(R-1\) and takes the intended zero or one value on the allowed counts. If one answer corresponds to several counts, add their indicators. After substituting \(C_v(x)\), the result has degree at most \(d_v(R_v-1)\). A direct query has indicators \(x_i\) and \(1-x_i\).

Prune transcript-tree nodes and leaves that are unreachable on any input. For each retained accepting path, multiply its successive branch-indicator polynomials and then sum these products over accepting paths. On a particular input, its genuine path contributes one if accepting. For every other path the first divergent edge has a zero factor, because that edge is at a node the input really reached. Later factors may be arbitrary when their paths violate a query promise. The product is already zero. Thus the sum is exactly the acceptance bit on the whole Boolean cube. Each retained path's degree is at most the charge of a genuine run, so the degree of the sum is at most \(B\).

The unique multilinear representation of OR is \(1-\prod_{i=1}^N(1-x_i)\), of degree \(N\). Multilinear reduction cannot increase degree. This proves the deterministic bound, attained by \(N\) direct queries. For randomized reductions, fix a tape, apply the same polynomial construction and average over tapes. The result has degree at most \(B\) and uniformly approximates OR to error \(1/3\). Paturi's lower bound gives \(B=\Omega(\sqrt N)\). [Paturi, STOC 1992](https://doi.org/10.1145/129712.129758)

## Approximate answers and the role of the promise

If the reduction must succeed for every allowed approximate-dimension policy, the exact policy is one of them and the bound applies. A fixed rounding policy that depends only on the true rank also obeys the interpolation proof. A numerical approximation guarantee alone for a particular syntax-aware circuit can allow it to encode other information in the error tolerance. The degree statement concerns observables of cardinality, or reductions designed to tolerate every allowed approximate answer. It does not treat arbitrary extra bits encoded in approximation slack.

Nonuniform advice is permitted if it is shared across all possible hidden \(X\). The proof concerns reductions that can access an unknown predicate only through membership, including when the membership decoder queried by the reduction builds an arbitrary polynomial-time oracle computation. A reduction inspecting the supplied syntax of a Boolean circuit is a different model. It can also avoid the promise requirement on some queries. For example, hashing plus a sentinel point always gives a nonempty output, but on some seeds of a satisfiable input the output is nonaffine. This is precisely where the proof's promise only on reachable nodes matters.
