# Affine restrictions and the cubic discrepancy example

The quadratic block-count example gives a genuine finite obstruction to strengthening the cubic lower bound using signed intersection discrepancy alone. Its probability law does not have affine rank densities. A direct affine construction that uses the same integer Hamming-weight layers faces an exponential obstruction.

## Middle weight under an affine restriction

Let \(N\) be even, let \(M=\{x\in\mathbb F_2^N:|x|=N/2\}\), and write \(\pi(x)=\sum_i x_i\bmod 2\). If an affine subspace \(A\) has codimension \(r\le\sqrt N/100\), then either \(A\subseteq\{\pi\ne N/2\bmod2\}\) or \(A\cap M\ne\varnothing\). More quantitatively, unless \(A\) fixes the wrong parity,

\[
\Pr_{x\in M}[x\in A]\ge \tfrac34\, 2^{-r}.
\]

To see this, write \(W\) for the \(r\)-dimensional normal space of \(A\) and write its indicator as

\[
1_A(x)=2^{-r}\sum_{u\in W}\sigma_u(-1)^{u\cdot x},\qquad \sigma_u\in\{-1,1\},\quad \sigma_0=1.
\]

Exchange the two arguments of the dot product and average over a uniform vector of weight \(|u|\) against a fixed vector of weight \(N/2\). The expected sign is the coefficient at degree \(|u|\) of \((1-z)^{N/2}(1+z)^{N/2}=(1-z^2)^{N/2}\), divided by \(\binom N{|u|}\). It vanishes at odd weights, and has magnitude \(a_j=\binom{N/2}{j}/\binom N{2j}\) at weight \(2j\). Complementary weights have equal magnitude. For \(0\le j<\lfloor N/4\rfloor\), \(a_{j+1}/a_j=(2j+1)/(N-2j-1)\le1\).

In \(W\) or in a coset of \(W\), projection to an information set of \(r\) coordinates is injective and cannot increase weight. The number of words of weight at most \(2j\) is thus at most \(\sum_{i=0}^{2j}\binom r i\). For \(1\le j\le r/2\) this is at most \((er/(2j))^{2j}\), by applying the binomial theorem with \(2j/r\le1\). Also \(a_j=\prod_{i=1}^{j}(2i-1)/(N-2i+1)\le(4j/N)^j\) in this range. To bound the contribution of weights \(2j\) near zero and \(N-2j\) near \(N\), apply the count also to the coset \(W+\mathbf1\). For those levels the sum is at most

\[
2\sum_{j=1}^{\lfloor r/2\rfloor} \left(\frac{e^2r^2}{jN}\right)^j.
\]

For every remaining weight other than zero and \(N\), monotonicity gives a per-word bound of \(a_{j_0}\), where \(j_0=\lfloor r/2\rfloor+1\). If there are any such weights, \(1\le j_0\le\lfloor N/4\rfloor\) and, for \(r\ge1\), \(j_0\le r\). Their total is at most \(2^r a_{j_0}\le(16r/N)^{j_0}\). Both bounds together are less than \(1/4\) for \(r\le\sqrt N/100\). The case \(r=0\) is immediate. The coefficient of the constant contributes one. If \(\mathbf1\in W\), its coefficient contributes one more when the parity matches the slice. If the parity is wrong, the affine constraint excludes the slice directly. This proves the claim.

## Consequence for constructing an affine example

Let the uniform input be \((x,y)\in\mathbb F_2^N\times\mathbb F_2^a\), where \(y\) is arbitrary auxiliary randomness, and orient the parity sign \(h(x,y)=(-1)^{\pi(x)+N/2}\) to be positive on \(M\). Suppose the family of positive masks and negatable affine failure cells has signed mass at most \(2^{-D}\) under \(h\), for each cell, with \(D>1\). Let one term accept all of \(M\times\mathbb F_2^a\) and accept only points of the positive parity. Then the term needs at least \(2^{\min(D,\lfloor\sqrt N/100\rfloor)-1}\) negative cells.

The affine span of \(M\) is the parity hyperplane: for any pair of distinct coordinates, swapping a one and a zero in a middle-weight word realizes their pair as a difference, and these pairs span the even-weight space. A positive mask containing \(M\times\mathbb F_2^a\) is therefore full or the correct parity hyperplane times the auxiliary space. The latter has signed mass \(1/2>2^{-D}\). The term's positive mask is full.

Each nonempty negated failure cell has an affine projection to the \(x\)-cube that avoids \(M\). If that projection fixes the opposite parity, the signed mass equals the original cell's mass in absolute value and is at most \(2^{-D}\). Otherwise the projection has codimension greater than \(\sqrt N/100\), by the preceding estimate, and the original cell has at least that codimension. In either case its mass is at most \(2^{-\min(D,\lfloor\sqrt N/100\rfloor)}\). The opposite parity has measure \(1/2\) and the failure cells cover it. This yields the lower bound. It also applies if an exact DNF for this parity has each term invariant under simultaneous coordinate permutations in \(x\) and all terms ignore \(y\). More generally it applies whenever one term accepts the full displayed middle layer.

The proof rules out directly reproducing the quadratic block-count construction in which one term accepts each entire chosen Hamming-weight layer. The abstract finite example has no such restriction on its underlying distributions. [Explicit closed-intersection example](intersection-cubic-barrier.md)

## A general obstruction under local linear independence

Let \(L:\mathbb F_2^N\to\mathbb F_2^M\) be affine. Suppose no nonempty set of at most \(k\) of its scalar linear rows sums to zero. Its \(k\)-coordinate marginals are then uniform even if \(M-N\) is large. Let a depth-\(d\), size-\(S\) circuit \(C\) use these \(M\) bits as input. For every \(\varepsilon>0\), if \(k\ge(\log(2S))^{O(d)}\log(2/\varepsilon)\), the bounded-independence theorem and finite linear programming duality give degree-\(k\) polynomials \(P^-\le C\le P^+\) pointwise with uniform mean gap at most \(2\varepsilon\). [Harsha–Srinivasan, Corollary 14](https://arxiv.org/abs/1604.08121)

The gap keeps the same expectation on \(L(x)\) since all degree-\(k\) moments agree with the independent cube. This bounds the \(L^1\) error of taking \(P^+\) for \(C\) on \(L(x)\) by \(2\varepsilon\). Also \(P^+\ge0\) and its uniform mean is at most \(1+2\varepsilon\), so each of its Walsh coefficients has magnitude at most \(1+2\varepsilon\). An affine pullback takes each Walsh monomial to a signed character, so whenever the uniform input sign \(h\) has largest Walsh coefficient \(\rho\),

\[
|\mathbb E[h(x) C(L(x))]|\le 2\varepsilon + (1+2\varepsilon)\rho\sum_{i=0}^{k}\binom M i .
\]

For a bent sign on \(N=2n\) bits, \(\rho=2^{-n}\). If \(S,M\) are polynomial in \(n\), polylogarithmic independence suffices at constant error, so exact computation cannot have all probe dependencies longer than that degree. If the dependence length itself grows as a positive power of \(n\), the same argument gives a stretched-exponential correlation bound by choosing \(k\le n/(4\log_2(M+1))\) and \(\varepsilon=\exp(-\Omega_d(k/(\log(2S))^{O(d)}))\). This certificate uses the lengths of relations, even when a rank-deficiency certificate is vacuous. It does not produce local independence for an arbitrary family of probes.
