# Exact degree for interior probes with internal flat steps

Let \(0,\ldots,N\) be an integer chain. A letter is a nondecreasing map \(f\) with adjacent increments in \(\{0,1\}\). At every fixed address a decision tree with at most \(d\) raw Boolean reads selects the whole map. Assume the product always has rank at least two and defect at most \(H\), where defect is \(N+1\) minus the number of image states. The word is safe from a public nonempty set of starts with a forbidden terminal interval \([F,N]\). The label at the same public probe \((t,a)\) is forced in all coherent cuts.

**Theorem.** When \(2H\le a\le N-2H\), or when \(3H\le F\le N-3H\), the forced bit has exact Boolean polynomial degree at most \(dH(4H+5)\). In particular, if it decides whether every row of an \(m\times B\) raw Boolean table is nonempty, either polarity requires \(mB\le dH(4H+5)\). There is no horizon bound in this statement.

## A local translation and the rank loss budget

Every contiguous subword has defect at most \(H\), since rank cannot increase across multiplication on either side. For any product \(g\), its image is an interval and \(g(x)-x\) is nonincreasing. Consequently its rank is \(g(N)-g(0)+1\), and if its defect is at most \(H\), it displaces each point by at most \(H\). Its image includes the fixed core \(C=[H,N-H]\).

Fix \(z\in C\), write \(c_i=f_i(z)-z\), and call a letter exceptional when its restriction to \(C\) is not a translation. For a fixed input, let \([\ell,u]\) be the current image of a prefix at the start of the letter. The loss of rank at the letter is
\[
 (u-\ell)-(f_i(u)-f_i(\ell))
   =(f_i(\ell)-\ell)-(f_i(u)-u).
\]
Since the image contains \(C\), each exceptional letter loses at least one rank. There are at most \(H\) exceptional letters over the whole input word. More generally, for any path through a subword started with the full chain, the difference between its actual displacement at a step and \(c_i\) has absolute value at most this rank loss. The losses within that subword sum to at most \(H\), and the subword itself displaces the path by at most \(H\). Therefore the sum of the \(c_i\) over any contiguous window is in \([-2H,2H]\), for every raw input.

## Forward sparse product

Consider the suffix from \(t\). Its trajectory from \(a\) stays in \(C\), since every intermediate subword moves \(a\) by at most \(H\). Use operators on the real space with basis \(\{\delta_x:x\in\mathbb Z\}\) and finite support. Let \(S_i\delta_x=\delta_{x+c_i}\). Define \(A_i\delta_x=\delta_{f_i(x)}\) when \(x\in C\), and \(A_i\delta_x=S_i\delta_x\) otherwise. Then \(D_i=A_i-S_i\) vanishes identically for every nonexceptional letter. The modified operators agree with the actual product along the trajectory of \(a\).

Expand the product of \(A_i=S_i+D_i\). Pointwise on every input, contributions with more than \(H\) differences vanish. For a subset \(J\) of at most \(H\) difference positions, the intervening consecutive translation products are determined by the \(|J|+1\) sums of \(c_i\) over the corresponding windows. For each possible tuple of sums, multiply by exact indicators of its entries and evaluate the selected differences with the specified translations. Each window sum is a degree-at-most-\(d\) polynomial because each \(c_i\) is a \(d\)-read function. An equality indicator on the interval \([-2H,2H]\) has degree at most \(4H\) in that sum by interpolation. At fixed window sums, the scalar evaluation depends only on the selected oracles \(f_i\) for \(i\in J\). Simulating those decision trees once each takes at most \(|J|d\) reads. All arithmetic after those reads is a function of their outputs, with degree at most \(|J|d\) in the raw variables. Thus each term after applying the linear terminal indicator \(x\mapsto \mathbf1[x<F]\) has degree at most
\[
4Hd(|J|+1)+d|J|\le dH(4H+5).
\]
The sums of terms have the same degree bound. The terminal safe indicator of the probe equals the forced bit by the extremal backward cut.

## Backward sparse product

If the terminal threshold is interior, use the inverse threshold \(\psi_g(y)=\min\{x:g(x)\ge y\}\) when it exists. For every suffix subword, \(\psi_g(F)\) exists and differs from \(F\) by at most \(H\) under the stated margin. Thus the backward threshold trajectory stays in \([2H,N-2H]\). For \(y\) in this band, any least preimage is in \(C\). A nonexceptional letter acts on this trajectory by \(\psi_{f_i}(y)=y-c_i\), since it translates on \(C\). Extend each inverse-threshold letter off the band by \(y\mapsto y-c_i\). Its difference from that translation vanishes unless the original letter is exceptional. Apply the same truncated product expansion in reverse order, with the final indicator \(\mathbf1[a<\psi(F)]\). The bound on contiguous window sums is unchanged by reversal and sign.

Finally the multilinear polynomial for the nonempty-row predicate is
\[
\prod_{i=1}^m\left(1-\prod_{j=1}^B(1-X_{ij})\right).
\]
Its full monomial has coefficient \(1\) or \(-1\), so both the predicate and its complement have exact degree \(mB\). The margin is relevant to the argument. A hypothetical term in the expanded product may leave the true image, so outside a fixed core a letter can act nontrivially on the hypothetical position even when it preserves rank on all actual trajectories.

These transitions are the order-preserving transformations of a finite chain with interval image. The truncation argument uses the rank of the product on every input and the raw query bound. [Fernandes, order-preserving transformations with interval images](https://link.springer.com/article/10.1007/s00233-024-10466-2)
