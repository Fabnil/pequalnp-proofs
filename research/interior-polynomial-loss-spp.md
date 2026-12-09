# Succinct interior readout at polynomial rank defect

Suppose the chain width and the horizon are binary integers, and a polynomial-time indexed evaluator returns \(f_j(x)\) given the description, a binary letter address \(j\), and a binary state \(x\). The transitions are nondecreasing and nonexpansive. Fix a polynomial \(h(n)\), where \(n\) is the total description and query length. On the promise that the full product has defect at most \(h(n)\) and rank at least two, the sparse trajectory expansion yields a GapP representation of the terminal safety bit for any probe satisfying its interior hypothesis with \(H=h(n)\). The finite proof also applies when a unary upper bound \(H\) is supplied, with the interior hypothesis stated in terms of that bound.

This conclusion needs the margin \(2H\le a\le N-2H\) at the probe, or \(3H\le F\le N-3H\) at the terminal forbidden threshold. Under the second condition the entire canonical backward cut is a single GapP predicate in the description, state and layer. Its labels are \(0\) or \(1\) on the promised instances. If the graph is safe and forces a bit at a given address, this predicate is its forced readout. Thus that promise problem is in PromiseSPP. [SPP and GapP definitions](https://www.cse.sc.edu/~fenner/papers/gaps.pdf)

## Exact bounded-gap tests

For a window, the sum \(P\) of the reference displacements \(f_i(z)-z\) belongs to GapP. Guess a binary address in the window, evaluate its displacement, and use a signed count of the absolute value. The [finite rank budget](interior-sparse-degree.md) gives \(P\in[-2H,2H]\). A test \(P=p\) for an integer \(p\) in this band has an exact \(0/1\) GapP representation.

For any \(G=A-B\) with \(A,B\) nonnegative \(\#\mathsf P\) functions, and for polynomially bounded \(k\), the generalized binomial \(\binom{G}{k}\) is in GapP. Indeed the coefficient of \(z^k\) in \((1+z)^A(1+z)^{-B}\) is
\[
\sum_{i=0}^k(-1)^{k-i}\binom Ai\,\{\text{multisets of size }k-i\text{ from }B\text{ objects}\}.
\]
Increasing sequences of accepting paths count the first factor. Weakly increasing sequences of accepting paths count the second. These machines run in polynomial time since the sequence lengths are polynomially bounded. With \(u=P+2H\) and \(v=p+2H\), use the identity
\[
\mathbf 1[u=v]=\sum_{k=v}^{4H}(-1)^{k-v}\binom{k}{v}\binom{u}{k}
\quad (0\le u,v\le4H).
\]
The identity follows by factoring \(\binom{u}{v}\) and summing the alternating binomial coefficients of \(u-v\). It avoids normalizing a gap by an input-dependent or factorial multiplier.

## The exact trajectory gap

A nondeterministic branch guesses the at most \(H\) ordered difference positions in the sparse expansion, the integer sums for its contiguous translation windows, and one sign choice for each difference \(A_j-S_j\). The guessed addresses and values have total polynomial bit length, even for an exponential word length. For fixed choices it evaluates the selected maps at the corresponding states and performs the intervening translations. States outside the finite core are treated by the extended translation rule in the sparse expansion. An inverse threshold for a single letter is evaluated by binary search. The branch contributes the product of its exact window tests times its signed terminal indicator. Algorithmic bounds apply to all encoded instances by capping the guessed count by the prescribed polynomial and using the given evaluator circuit.

Taking the signed sum over the guesses realizes the whole sparse expansion in GapP. On the promise its value is exactly the Boolean terminal safety indicator. This proves the claimed PromiseSPP inclusion. The rank-defect truncation and interior margins are used to count over polynomial descriptions and to keep the compared window sums in a polynomial range. The construction does not assume that reading an indexed letter costs only a few raw cells.
