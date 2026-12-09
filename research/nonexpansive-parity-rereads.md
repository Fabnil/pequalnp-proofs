# Parity with arbitrary rereads in nonexpansive words

Consider a fixed-length word of maps of the integer chain `0,...,M`. For each raw input, each map is nondecreasing and 1-Lipschitz. At a specified layer and state, its value is a function of at most one raw input bit. The bit may depend on the layer and state. Flags can be reread without a frequency bound. Suppose the product always has rank at least `M+1-H`. The starting state `a` and terminal acceptance mask are fixed.

**Interior trajectory theorem.** If `2H ≤ a ≤ M-2H` and the trajectory computes parity or its complement on `n` independent bits, then

\[
n=O\!\left(\frac{H^2}{\log_2(H+2)}\right).
\]

The constant is absolute and the horizon is unrestricted. This also applies to a forced coherent-cut probe at state `a` satisfying the same interior condition. Use the suffix from the probe and take the complement of the terminal forbidden mask as the acceptance mask. The vertices whose suffixes end outside the forbidden mask form a coherent cut on every safe instance. Every contiguous subword inherits the full product's upper bound `H` on rank defect.

## Freeze the flats in the common image interval

A nondecreasing 1-Lipschitz self-map of the chain has an interval as its image and a nonincreasing displacement `g(v)-v`. If its rank defect is at most `H`, its image contains `C=[H,M-H]` and its displacement has magnitude at most `H`. Applying this to each prefix shows that the trajectory from `a` stays in `C`. Write `I_i` for the image of the prefix through layer `i`. The loss of rank at layer `i` equals the number of adjacent edges of `I_{i-1}` that the layer's map flattens. Every flat in `C` is such an edge. For each input the total number of layer and flat-edge pairs in `C` is therefore at most `H`.

Choose an input maximizing this total, say `K ≤ H`. For each of its `K` flat edges in `C`, fix the raw behavior of the map at the two endpoints by fixing their queried bits. This costs at most `2K` raw bits. Throughout the remaining subcube all `K` flats persist and their images are fixed. Maximality prohibits any additional flat in `C`. A nondecreasing integer 1-Lipschitz map on an interval is determined by its flat edges and one output. Each layer with a flat in `C` thus has one fixed map on `C`. Every other layer translates `C`, with a displacement that can still depend on the input.

Fix an anchor `z` in `C`, put `b_i=g_i(z)-z`, and let `P_j=∑_{i≤j} b_i`. Each `b_i` is integer affine on the raw cube because evaluating a particular state reads at most one bit. On any given input the variation of the displacement of `g_i` on `I_{i-1}` is the rank lost at layer `i`. The anchor `z` and the state of the trajectory from `z` both lie in `I_{i-1}` before layer `i`. Summing the displacement errors between these two points costs at most the total rank loss `H`. The trajectory from `z` itself has displacement of magnitude at most `H` by the prefix rank bound. It follows that `|P_j|≤2H` on the entire cube. An integer affine function on the Boolean cube has range length equal to the sum of the absolute values of its nonconstant coefficients. Thus every `P_j` has coefficient ℓ¹ norm at most `S=4H`, and in particular it depends on at most `S` flags. These bounds persist under restrictions.

## A tree of at most H threshold comparisons

For an edge `(q,q+1)` let `D_q(v)=v-1[v>q]` on the integers. A fixed map on `C` with flat-edge indices `q_1<...<q_r` is the composition, in time order, of `D_{q_r},...,D_{q_1}` followed by a fixed translation. To check this, a higher deletion cannot prevent a subsequent lower deletion from recognizing `v>q`. The number of higher edges initially below an integer `v>q` is at most `v-q-1`. The final point has lost exactly the number of original flat-edge indices strictly below `v`. The translation matches the map's value at the lower endpoint of `C`.

Replace each fixed exceptional map by this sequence for the trajectory. There are `K` unit deletions in the resulting order. All translations between them sum, at any deletion, to `P_j` plus an integer constant for the corresponding original time `j`. Indeed the only changes in the translation list are fixed translations replacing fixed exceptional anchor displacements. So the next deletion, after `e` previous successful deletions, branches on

\[
a+P_j(x)+c-e>q
\]

for fixed `c,q`. Fix at most another `4H` flags to make the final total translation constant. The terminal state is then determined by the `K` deletion outcomes. Each outcome trace is a conjunction of `K` signed integer affine inequalities with coefficient ℓ¹ norm at most `S`, and the traces partition the remaining cube. An inequality is written as `L_j(x)≥0`, using an integer shift and negation when the recorded outcome was false. The parity of the remaining raw flags, up to a fixed complement, is constant on each nonempty trace. Let `m≥n-6H` denote the number of remaining flags.

## Density of a single trace

Assume `m>0` and fix a nonempty trace `A`. Set `G=ceil(2KS/m)`. Each coordinate occurs in a trace inequality, so `1≤K`, `m≤KS`, and `G≥2`. At each `x∈A`, flipping any of the `m` flags must violate an inequality. The value `L_j(x)` is a nonnegative integer, and a flip can violate its inequality only if the corresponding absolute coefficient is at least `L_j(x)+1`. A row with `L_j(x)≥G` can account for at most `S/G` flag flips. The rows satisfying `0≤L_j(x)<G` therefore have supports whose union contains at least `m/2` flags.

There are at most `2^K` subsets `J` of rows with that union size. For a fixed such `J`, reveal its supports in their original order. Let the fresh flags at a row be those in its support that have not previously been revealed. At least `ell=ceil(m/(4S))` rows have at least `k=ceil(m/(4K))` fresh flags. The other rows contribute fewer than `m/4` fresh flags altogether, and each of the selected rows contributes at most `S`.

Condition on all earlier revelations. For any of these selected rows, the probability of `0≤L_j<G` is at most `min(1,C_0 G/sqrt(k))` for an absolute `C_0`. Indeed, fix all but `k` fresh flags in the row and complement the flags whose remaining coefficients are negative. At any one integer level, the assignments in these `k` flags form an antichain, since each remaining coefficient is a positive integer. The middle binomial coefficient bounds its size by Sperner's theorem. Summing over `G` levels gives the claim. Each row's event is now measurable in the bits revealed through that row, so the conditional probability bounds multiply. [Erdős, *On a lemma of Littlewood and Offord*, Theorem 1](https://www.renyi.hu/~p_erdos/1945-04.pdf)

Writing `theta=min(1,C_0 G/sqrt(k))`, the union over `J` gives `|A|/2^m≤2^K theta^ell`. Since the traces cover the whole cube, `1≤2^{2K} theta^ell`. For sufficiently large `H`, suppose `m≥D H²/log₂(H+2)` with `D≥1`. Then `G≤1+(8/D)log₂(H+2)`, `k≥D H/(4log₂(H+2))`, and `ell≥D H/(16log₂(H+2))`. These imply `log₂(1/theta)≥(log₂ H)/4` for all sufficiently large `H`, uniformly in `D≥1`. For a sufficiently large absolute `D`, the inequality `2K≥ell log₂(1/theta)` is impossible. This gives the interior trajectory theorem after absorbing the cost of fixing `6H` flags and the bounded cases. If `H=0`, every layer is an order-preserving bijection and hence the identity.

## An arbitrary-start bound for depth-B readers

If each state-layer value is computed by its own decision tree of depth at most `B`, and the chain has `M≥4H-1`, exact parity from any starting state requires

\[
n\le H(4H+6)B.
\]

For `H≥1` the chain size ensures that any integer start satisfies `a≥2H` or `a≤M-2H`. Reflection exchanges the two cases, so take `a≥2H` and anchor at `z=H`. The actual trajectory stays above or at `z`, and the correction `e_i=a+P_i-y_i` is an integer in `[0,H]` that never decreases. The proof of `|P_i|≤2H` still applies. Each `P_i` now has multilinear degree at most `B`, by adding the polynomials of the individual anchor decision trees.

The correction update extends to any proposed value `e∈[0,H]` by

\[
U_i(e)=\min\bigl(H,\max(e,a+P_i-\widetilde g_i(a+P_{i-1}-e))\bigr),
\]

where `g_i` is extended by clamping its argument to the chain. This map is nondecreasing in `e`, is extensive, and agrees with the actual correction update on its trajectory. A proposed strict jump from `e` to `e'` at layer `i` is accepted when `U_i(e)≥e'`. Testing this jump amounts to interpolating over `P_{i-1}∈[-2H,2H]` and, at each fixed score, testing the local map at the resulting fixed integer argument and at the anchor `z`. The two evaluations cost at most `2B` queries together. The indicator of any prescribed score has degree at most `4HB` by interpolation. Therefore the jump indicator has degree at most `(4H+2)B`.

Choose one input maximizing the final correction over the entire cube, and take its actual subsequence of strict jumps. There are at most `H` of them. Every input satisfying these proposed jumps has terminal correction at least the proposed maximum, by monotonicity and extensivity. It thus has exactly that maximum. Append a test that the terminal anchor sum agrees with the chosen input. Its degree is at most `4HB`, and it makes the terminal trajectory state itself constant on the accepted inputs. The acceptance indicator of this certificate is nonzero because it accepts the chosen input. Its support lies on a single parity side because the terminal state is fixed. The full parity Fourier coefficient is consequently the mean of the indicator up to a sign and is nonzero. The indicator has degree `n`, while multiplying the jump and anchor-sum tests gives degree at most `H(4H+2)B+4HB`. This proves the bound for arbitrary terminal masks, and hence also for the suffix of a forced probe. The maximum-correction certificate here uses the one-sided correction method of [Raw read bounds for high-rank nonexpansive maps](nonexpansive-read-horizon.md).

## A trajectory construction with full degree on quadratically many flags

Let `k,r≥1`. Partition `kr` flags into `k` independent `r`-bit blocks. The following trajectory from state zero computes the conjunction of the `k` block parities with single-bit reads, rank defect at most `2k+2r-1`, and arbitrary rereads. Use a chain with `M≥4(k+r)`. Define the fixed nondecreasing 1-Lipschitz lift `G_0(v)=v+1[v≤k-1]`.

In block `j=1,...,k`, enumerate all odd-parity patterns `c∈{0,1}^r`. For each candidate, shift upward by the nonnegative amount

\[
p=k-j+2\operatorname{Ham}(x^{(j)},c),
\]

apply `G_0`, and reverse the shifts. Both excursions consist of saturated unit shifts. The deterministic shifts depend on `k-j`. For each mismatch they apply two consecutive unit shifts, with a single flag controlling each shift. The reverse excursion rereads those flags. The upward excursion has height at most `P=k-1+2r`.

At the end of each candidate let `e` be the lower endpoint, also the state reached from zero. Its exact update is

\[
e\longmapsto e+\mathbf 1\bigl[e\le j-1-2\operatorname{Ham}(x^{(j)},c)\bigr].
\]

The lower endpoint stays at most `k`, so the upward shift at that endpoint stays below `M`. The highest possible threshold is `j-1` and occurs at the unique match, if any. Every nonmatching candidate has threshold at most `j-3`. Inductively the state after block `j` is at most `j`, with equality exactly when all first `j` blocks had odd parity. If the incoming state is `j-1`, only a match can raise it. If the incoming state is at most `j-2`, the nonmatches cannot take it past `j-2`, while the sole possible match can take it to at most `j-1`. Accept exactly state `k`.

The upper endpoint remains at least `M-P`, and on each excursion of height `p` its update is `u↦min(u,M-p)`. It stays above `k-1` during each application of `G_0`. The final image is an interval, so the final defect is at most `k+P=2k+2r-1`. The Boolean function has degree `kr` on the raw cube, since the conjunction multiplies the disjoint block parity polynomials and each block has nonzero full-degree coefficient. With `k=r`, this exhibits quadratic degree as a function of the defect bound. The result concerns a terminal trajectory test. The function is the conjunction of the block parities, and the construction provides no forced-cut realization of XOR across the blocks.

All arguments in this note are textual.
