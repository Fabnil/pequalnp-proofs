# Exact binary span-program size of EXACT-ONE

Let \(m\ge2\). Give each literal \((i,b)\) a subspace \(U_i^b\) of a finite-dimensional \(\mathbb F_2\)-space. Input \(x\) accepts when the target \(t\) belongs to \(\sum_i U_i^{x_i}\). If this represents the function accepting precisely inputs of weight one, then

\[
\sum_{i=1}^m\bigl(\dim U_i^0+\dim U_i^1\bigr)\;\ge\;3m-2.
\]

The bound is attained. The cost is the classical span-program size, the sum of the literal-subspace dimensions. Choosing a basis for each literal subspace converts this cost to the number of rows. [Karchmer and Wigderson, definition of span programs](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KW93/proc.pdf#page=4)

## Lower bound

For every accepting singleton input \(e_i\), fix a decomposition \(t=\sum_j v_{ij}\) with \(v_{ij}\in U_j^{(e_i)_j}\). Every term is nonzero. If \(v_{ij}=0\), the same sum accepts after flipping bit \(j\), a rejecting input. For \(m\ge2\), both signs of every bit occur at an accepting singleton, so every literal subspace has positive dimension.

Suppose distinct indices \(a,b,c\) have one-dimensional negative subspaces. Add the decompositions for \(e_a,e_b,e_c\). At coordinate \(a\), the terms from \(e_b,e_c\) coincide as the unique nonzero vector of \(U_a^0\) and cancel. The remaining contribution is in \(U_a^1\). The same holds at coordinates \(b,c\). At any other coordinate all three summands belong to its negative subspace. The resulting sum is \(t+t+t=t\), so the weight-three input supported on \(\{a,b,c\}\) accepts. This is impossible. Thus at least \(m-2\) negative subspaces have dimension at least two, giving the bound.

If a presentation has a free subspace \(W\) available on every input, quotient the whole space by \(W\). The induced program has the same acceptance conditions, and the dimension of each image literal subspace is at most its original dimension. The same lower bound follows.

## Matching construction

Use basis coordinates \(A_0,\ldots,A_{m-1},B_1,\ldots,B_m\). For each pair below put the sum of its two basis vectors into the indicated literal subspace. The target is \(e_{A_0}+e_{B_m}\).

- Literal \((i,1)\) uses the pair \((A_{i-1},B_i)\).
- Literal \((i,0)\) uses \((A_{i-1},A_i)\) when \(i<m\) and \((B_{i-1},B_i)\) when \(i>1\).

The positive vectors number \(m\), and the negative vectors number \(2m-2\). Two vectors of the same negative literal have disjoint supports, so they are independent. If the only one is at \(k\), first use the \(A\)-pairs up to \(A_{k-1}\), then the positive pair to \(B_k\), then the \(B\)-pairs to \(B_m\). The sum telescopes to the target.

For a rejecting input define a linear functional by assigning value one to \(e_{A_i}\) when the suffix after position \(i\) has weight one, and to \(e_{B_i}\) when that suffix has weight zero. Assign zero to the other basis vectors. The two endpoints of every active pair have the same value. For a negative pair the intervening bit is zero. For a positive pair, the suffix before it has weight one exactly when the suffix after it has weight zero. Thus the functional vanishes on every active vector and takes value one on the target. The target lies outside the active span.

## Desk formulation

The sharp lower bound is a single finite statement over `Fin d → ZMod 2`, proved as `BinaryParitySubspaces.exact_one_size_desk` in [the standalone Mathlib file](ExactOneSpanSizeDesk.lean). Its natural parent is the [span-program dimension and size direction](https://opengoat.com/c/pnp/t/26bc687b5d06da39d739fccc8e45883bd8da5250893139af991c996dd5c6f7ce.json). The neighbouring [active-independence card](https://opengoat.com/c/pnp/t/2c7c3f57ca17d2ca4025b0b2c031f22944c7e870df0c1f3eab1bf98217d52fca.json) concerns one row per literal for parity. Here the size bound concerns arbitrary literal subspaces and uses the sum of three accepting witnesses. The upper bound is proved in the text.
