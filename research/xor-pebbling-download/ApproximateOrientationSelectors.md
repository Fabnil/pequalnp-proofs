# Low-degree selectors on most phases

Consider a raw 2-CNF with disjoint queried XOR pairs and full phase image. Use the signed quotient and parity trees, then erase the one-port free trees by raw 2-CNF projection. Let $r$ count the retained free trees and let $R$ also include the anchored tree if present. The phase inputs are independent Boolean bits. Write $L$ for the description length.

For every $0<\epsilon<1/2$ there is a vector of Boolean polynomials over $\mathbb F_2$ that returns a complete satisfying raw lift on at least a $1-\epsilon$ fraction of uniform phases. Its degree is

$$
O\left((R+\log(1/\epsilon))\log((R+2)/\epsilon)\log(1/\epsilon)\right).
$$

If the projected orientation lists have constant cardinality, the middle factor can be replaced by $\log(1/\epsilon)$. In particular the degree for constant error is $O(R\log(R+2))$ in general and $O(R+1)$ for constant-cardinality lists, which may be nonaffine. The same output polynomial and random seed are used across the entire phase cube. A randomized constructor has time and arithmetic circuit size $2^{O(R)}\operatorname{poly}(L,\log(1/\epsilon))$ and produces a polynomial vector meeting the error bound with probability at least one half.

There is also a fixed list of $O((R+1)^3)$ polynomial vectors of degree $O(R+\log(1/\epsilon))$. On at least a $1-\epsilon$ fraction of phases at least one vector in the list is a valid lift. The list claim concerns existence of a valid member, with no disambiguation promise.

## Truncate the orientation subcubes

The [raw cover lemma](ConstantAffineSelectors.md) provides at most $3R$ ports hitting every binary clause. Fix their reference bits and work in one branch. For each retained orientation $g$, its validity region $W_g$ on the remaining references is a subcube or empty. With $g$ fixed, each clause has at most one unfixed reference. Each nonempty $W_g$ has an affine complete lift $A_g$. In fact the retained raw ports within the cube range independently over a coordinate subcube after identifying duplicate reference copies. Apply ordinary [2-CNF projection](BinaryProjectionSelector.lean) to extend to the erased used ports, then use the tree offsets for the remaining erased coordinates.

Discard cubes of codimension greater than $t = r+\lceil\log_2(4/\epsilon)\rceil$. The set of phases touching any discarded cube has conditional uniform measure at most $2^r 2^{-t-1}\le\epsilon/8$. There are at most $2^r$ orientation labels. On every other phase the retained list is the full true list and is nonempty. The indicator $I_g$ of any retained cube is a product of at most $t$ affine literals. For discarded and empty cubes take $I_g=0$.

Fixing the initial cover references and converting between phase and reference coordinates use affine maps. The conditional measure calculation uses the full reference cube. In the final polynomial, combining the branches multiplies each branch vector by its cover assignment indicator and adds the vectors. This adds at most $3R$ to the degree.

## Isolation and tests of cardinality

Give each $g$ a uniform independent random binary label of length $r+1$. At level $j$, use the set $T_j$ of labels with a zero prefix of length $j$, from $T_0$ through $T_{r+1}$, and put $T_{r+2}=\varnothing$. For a fixed nonempty active set with $K$ elements, let $j=\lceil\log_2 K\rceil+1$. Retention probability $p=2^{-j}$ satisfies $1/4\le Kp\le1/2$. The probability that this level isolates exactly one active element is at least $Kp(1-(K-1)p)\ge1/8$, by conditioning on a specified element and using the union bound over the others. If a level has exactly one active element, so does the largest nonempty level. This is the standard random restriction idea for isolating a witness. [Valiant and Vazirani](https://ics.uci.edu/~vazirani/ValVaz.pdf)

Use two tests for each level. To test nonemptiness, take $b$ random parity sketches of the active indicators and OR the results. To test for at most one active member, take $b$ random parity sketches of the unordered pairs of active indicators and accept exactly when all are zero. Every sketch whose underlying active set is nonempty is a uniform bit: toggling the mask coefficient at one active entry toggles the answer. Thus each test has error at most $2^{-b}$. In polynomial form, the first test $D_j$ has degree at most $bt$ and the second test $Z_j$ has degree at most $2bt$. Explicitly, pair sketches sum independent binary coefficients times $I_gI_h$ over distinct unordered pairs in $T_j$. [Lean parity toggle and pair tests](ApproximateOrientationIsolation.lean)

When the tests are correct, $E_j=D_j(1+D_{j+1})$ marks exactly the largest nonempty level. The trial flag $F=\sum_j E_j Z_j$ is one precisely when that level is a singleton. The trial output is

$$
V=\sum_j E_j Z_j \sum_{g\in T_j} I_g A_g .
$$

With correct tests and $F=1$, $V$ is a valid complete lift. The degree bounds for $F$ and $V$ are $4bt$ and $(4b+1)t+1$. The use of adjacent levels avoids multiplying tests from all $r+2$ levels.

## Assemble a single polynomial

Run $k=\lceil\log(4/\epsilon)/\log(8/7)\rceil$ independent trials and choose the first flagged output by

$$
\sum_{i=1}^{k} V_i\prod_{h<i}(1+F_h).
$$

For any phase outside the discarded cubes, the probability that none of the trials has a singleton at its largest nonempty level is at most $(7/8)^k$. Conditioned on the random level sets, the union bound for the tests is at most $2k(r+2)2^{-b}$. Set $b=\lceil\log_2(8k(r+2)/\epsilon)\rceil$. Including the discarded phases gives expected uniform error at most $\epsilon$. By averaging, some choice of the random bits has error at most $\epsilon$. A randomized constructor using $\epsilon/2$ in the parameters attains error at most $\epsilon$ with probability at least one half by Markov's inequality.

The degree before the final cover indicators is at most $(4bk+1)t+1$. The constructor enumerates at most $2^{3R}$ cover assignments and at most $2^r$ orientations per branch. It obtains each validity cube by substituting the fixed bits. The affine lift on that cube is obtainable by the ordinary projection procedure with polynomial overhead in $L$. Pair sketches use at most $2^{2r}$ terms. Computing products and sums as arithmetic circuits, without expanding their monomials, gives the stated size and construction time.

If the true orientation count is the same $K$ everywhere, it can be computed once from a fixed phase. Outside discarded cubes, use only the single level $j=\lceil\log_2 K\rceil+1$ in each trial. Then $F=D_jZ_j$ and $V=F\sum_{g\in T_j} I_gA_g$. The union bound for the tests needs $b=\lceil\log_2(8k/\epsilon)\rceil$, so the logarithmic factor no longer depends on $R$. This argument does not use the shape of the model set at that cardinality.

## A list with smaller degree

Keep the candidate $\sum_{g\in T_j}I_gA_g$ from every level of every trial, with no tests. If a level isolates exactly one active label it gives a valid lift. For any one cover branch the set of undiscarded labels is fixed, and every actual active list is the intersection of that fixed set with the model set of a 2-CNF on $r$ variables. There are at most $2^{O((r+1)^2)}$ such model sets, by counting possible binary clauses and units. Across all branches there are still only $2^{O((R+1)^2)}$ lists to isolate. With $O((R+1)^2)$ trials, the union bound shows that a single family of trials isolates every nonempty list at some level. Using the same family across the branches and reinserting the cover indicators gives the stated list size and degree $3R+t+1$.

The formal checks cover the finite parity sketches, the test based on pairs, and uniqueness of a descending boundary for nested levels. The uniform error, degree and construction bounds are proved in the text. These results allow incorrect outputs on a small fraction of phases. Exact simultaneous selection for arbitrary projected orientation lists remains open.

The low-degree transfer to [sparse covering flags](QuadraticOrientationSelector.md#sparse-covering-flags-of-bounded-algebraic-degree) preserves this success fraction. Apply the same flag formulas to the approximate raw assignment. On every phase where the assignment is a lift they give the corresponding valid cover. A degree bound of $D\ge 1$ for the raw coordinates becomes at most $3D$ for the flags.
