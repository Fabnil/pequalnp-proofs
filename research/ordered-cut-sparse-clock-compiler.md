# A cut compiler for few relevant clock bits and small absolute defect

Let a succinct layered word on \(0,\ldots,N\) have horizon \(T\) in binary, and let its decoder evaluate each map \(f_i(x)\) in polynomial time on the binary time and state fields. Assume that the maps are nondecreasing and nonexpansive. Suppose the decoder reads at most \(r\) fixed positions of the time field, that their positions are available, and that the full product has absolute rank defect at most \(H\). For an ordinary decoder circuit one may use the set of time inputs occurring in its output cones, so no circuit equivalence test is needed. Then a canonical backward cut can be evaluated in time \(2^r\operatorname{poly}(D,H)\), where \(D\) is the succinct description length including the widths of the time and state fields. In particular, if \(r=O(\log(D+2))\) and \(H\) is polynomially bounded in \(D\), a polynomial-time compiler produces polynomial-size coherent cuts on safe inputs. The terminal test may be any polynomial-time predicate.

This is a restriction on effective clock address information. A decoder with very long time fields can still meet it. No bound on the value of the binary horizon is needed. In particular, an explicit adaptive tree of depth \(d\) for selecting a whole letter uses at most \(2^d-1\) time-bit positions across all its nodes. If \(2^d=O(\log(D+2))\) and \(H\) is polynomial, this case also has a polynomial-time compiler. These reads are from the clock address.

## A sparse exact representation for subword products

For a nondecreasing nonexpansive map \(f\), write
\[
 D_f=\{x:0\le x<N,\ f(x+1)=f(x)\}.
\]
The image is an interval, and the increment of \(f\) is one at all other edges. Consequently
\[
 f(x)=f(0)+x-|D_f\cap[0,x-1]|,\qquad
 N+1-\operatorname{rank}(f)=|D_f|.
\]
Each contiguous subword has rank at least the rank of the full word, since the rank of a composite is at most the rank of each factor. Thus every subword can be represented by its bottom value and at most \(H\) sorted flat edges. Given an evaluator for one letter, obtain its bottom value and count by evaluating its two endpoints. Its displacement \(f(x)-x\) is nonincreasing and decreases at each flat edge by exactly one. Binary search locates the first state at each such decrement in \(O(H\log(N+2))\) letter evaluations.

To compose \(f\) after \(g\), retain every flat edge of \(g\). At a nonflat edge \(x\) of \(g\), the composite is flat exactly when \(g(x)\) is a flat edge of \(f\). For each \(y\in D_f\cap[g(0),g(N)-1]\), there is exactly one such edge, namely \(x=\max\{u:g(u)=y\}\). A binary search in the sparse representation of \(g\) obtains it. The new bottom value is \(f(g(0))\). Sorting the union gives the representation of the composite in polynomial time in \(H+\log(N+2)\). Lean checks the endpoint count, flat-edge composition rule, and uniqueness of the live preimage edge. [Lean](OrderedSparseComposition.lean) · [Audit](ordered-sparse-composition-audit.log)

## Expanding only the relevant part of the time trie

Decompose the query suffix \([t,T)\) into \(O(\log(T+2))\) aligned binary intervals. A complete aligned interval has a fixed high prefix and some free trailing bits. For each interval compute its product from a binary trie of these trailing bits, using the chronological order. If the next bit is relevant, recursively compute both half-interval products and compose them. If it is irrelevant, the two half-words are identical, so recursively compute one half and square its product. By construction the only recursion with two children occurs at one of the \(r\) relevant positions. The number of nodes is at most \(2^r(1+\log_2(T+1))\) per interval. Every intermediate composition represents a contiguous subword or an identical copy of it. Its sparse list therefore remains of length at most \(H\), including when squaring.

Compose the products of the aligned query intervals and evaluate the result at the query state. Declare that state true exactly when the terminal predicate rejects the result. On safe graphs all starts are true, every true state propagates to a true successor, and no forbidden terminal state is true. This is the backward-safe coherent cut. All the work is bounded by \(2^r\operatorname{poly}(D,H)\). With a fixed polynomial bound on \(H\) and a fixed \(O(\log D)\) bound on \(r\), the algorithm can cap its work at these bounds off the promise and then be unrolled into a circuit with the graph description pinned.

The [circuit diagonal construction](ordered-cut-diagonal-size.md) uses a long field of quantified bits in the decoder and an unrestricted absolute defect. Reducing its visible time-bit set and the absolute defect to the parameter range above would give a uniform upper bound for the resulting cut class.
