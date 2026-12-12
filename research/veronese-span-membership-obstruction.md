# A query threshold for affine spans of Boolean feature vectors

Let `V=F₂^q` and let `ν_d(x)` list the square-free monomials in `x` of degree at most `d`, including the constant. The input is an opaque support `S⊆V`, accessed by raw membership queries. The public query vector `L` is identified with a linear functional on degree-at-most-`d` Boolean polynomials. We ask whether `L∈span ν_d(S)`. For `L(1)=1` this is membership in the affine hull of the lifted points. All polynomials below are functions on the Boolean cube, multiplied with the relations `x_i²=x_i`.

On the constant-one slice, a single affine flat admits an exact test with at most `q+1` queries and a one-sided randomized test with two queries. For two affine flats the worst-case randomized query complexity is exponential even with a public direction for the hidden flat. A symplectic construction gives exponential hardness even when the two positive arms are linear and their common intersection is public. These statements concern span queries for arbitrary public feature vectors. In particular, they coexist with degree-`k` separation for an individual point outside a union of `k` affine flats. [Point separation](affine-union-feature-inverse.md)

## One affine flat and constant coordinate one

Suppose `d≥1` and `L(1)=1`. Define the public point `b=(L(x_1),…,L(x_q))` and the public linear space

\[
K=\{\lambda\in V^*:L((\lambda+\lambda(b))f)=0\text{ for every Boolean polynomial }f\text{ of degree }\le d-1\}.
\]

For `S` an affine flat or empty, the exact criterion is

\[
L\in\operatorname{span}\nu_d(S)\quad\Longleftrightarrow\quad b+K^\perp\subseteq S.
\]

If `L` is a sum of evaluations in `S`, its constant coordinate means the sum uses an odd number of points. Applying it to the linear coordinates shows `b∈S`. For any nonempty `S` containing `b`, write `S=b+U`. The degree-at-most-`d` polynomials vanishing on `S` are the linear span of `(λ+λ(b))f` for `λ∈U^⊥` and `deg f≤d−1`. Indeed, an invertible affine change of coordinates makes `S` a coordinate flat. In those coordinates each monomial of a vanishing polynomial contains some coordinate that is zero on `S`, so it factors as required. Affine substitutions and Boolean reduction preserve the degree bounds. The span of evaluations on `S` is the annihilator of this vanishing space. Therefore the condition is `U^⊥⊆K`, equivalent to `K^⊥⊆U`. If `S` is empty, both sides of the criterion are false.

Compute `K` by testing monomials for `f` and solving a public linear system. This takes polynomial time for fixed `d`. With `t=dim K^⊥`, query an affine basis of `b+K^⊥` to decide membership in `t+1` raw queries. This is worst-case optimal among deterministic exact algorithms for that public vector. On the positive support `b+K^⊥`, fewer positive query points lie in a proper affine subflat, or there were no positive queries and the negative support can be empty. The smaller support gives the same transcript. For bounded-error randomness, sample two independent uniform points of `b+K^⊥` and accept if both are present. If the containment fails, the intersection is empty or a proper affine subflat, so acceptance has probability at most one quarter.

## One hidden parallel flat

Take `1≤d<q` and a public `d`-dimensional direction `D`. For any coset `u+D`, the vector

\[
M_D=\sum_{x\in u+D}\nu_d(x)
\]

is independent of `u`, is nonzero, and annihilates polynomials of degree less than `d`. More generally, for any ordered basis `w_1,…,w_d` of `D` its value on a degree-`d` monomial `x_{i_1}⋯x_{i_d}` is `det(w_b(i_j))_{j,b}`. Substitute `u+∑_b s_b w_b` and sum over the `2^d` assignments of the `s_b`. A term survives precisely when it uses all `s_b`. In total degree at most `d` each surviving term uses each variable exactly once. Its coefficient sum is the permanent of the coordinate matrix, equal to the determinant in characteristic two. At least one such minor is nonzero because the direction has rank `d`.

To test membership of `M_D` in the unrestricted lifted span, compare the empty support with a uniformly chosen `D`-coset. For the constant-one query `M_D+ν_d(a)`, with `a` fixed and public, compare the public singleton `{a}` with its union with a uniformly chosen `D`-coset disjoint from it. The query is absent in the negative span and present in every positive span. The number `N` of candidate cosets is `2^(q−d)` in the first comparison and `2^(q−d)−1` in the second.

For each random tape, run the algorithm on the negative support. Until a queried point lies in the added coset, the adaptive transcript is identical. Each query on that negative transcript can hit at most one candidate coset. Thus the probability of different outputs in the coupled runs is at most `E[Q_-]/N`, where `Q_-` counts negative-input queries. Correctness with probability at least two thirds on each input forces this probability to be at least one third. Exact correctness forces it to be one. This gives `Ω(2^(q−d))` queries, with one positive arm in the unrestricted span and two positive arms in the constant-one slice. The argument charges raw point queries and uses no assumption about the algorithm's running time.

## Two linear flats with public common intersection

Fix `d≥2`, let `W` have dimension `d−2`, and let `H=F₂^(2h)` have symplectic basis `e_1,f_1,…,e_h,f_h`, with `h≥2`. Use `V=W⊕H`. Split the symplectic pairs into two groups of sizes `⌊h/2⌋,⌈h/2⌉`, with respective spans `H_1,H_2`. Let the positive support be any image of

\[
S_0=(W\oplus H_1)\cup(W\oplus H_2)
\]

under an element of the symplectic group of `H` extended by the identity on `W`. Both arms are linear and their intersection is always the public flat `W`. Compare with negative support `W` itself.

The top-degree functional of a flat sum is the exterior vector `w_1∧⋯∧w_d` by the determinant calculation. The sum `Ω_1=∑_i e_i∧f_i` is invariant. Under the equivariant identification of `H` with its dual by the symplectic form, it corresponds to the form itself. Thus `M=vol(W)∧Ω_1` is a nonzero invariant degree-`d` functional. It belongs to the lifted span of `S_0` because each summand of `M` is the evaluation sum on `W⊕span(e_i,f_i)`, which lies in one of the arms. Invariance then puts `M` in the span of every positive support. Equivalently, linear substitutions act on the feature functionals by pullback of Boolean polynomials. This action preserves the degree filtration and acts by the exterior map on functionals supported in top degree.

Use `L=M+ν_d(0)`. A monomial in all `d−2` basis coordinates of `W` and the two coordinates of any one symplectic pair vanishes on `W` and evaluates to one on `L`. Hence `L` is absent from the negative span, while its constant coordinate is one and it lies in every positive span. Every point outside `W` has nonzero `H`-coordinate, and the symplectic group is transitive on nonzero vectors by extension to symplectic bases. Under a uniform group element, each such point is in the positive support with probability at most

\[
\frac{2^{2\lfloor h/2\rfloor}+2^{2\lceil h/2\rceil}}{2^{2h}-1}=2^{-h+O(1)}.
\]

Queries in `W` never distinguish the inputs. The same coupling on the negative transcript proves a `2^{Ω(q)}` randomized raw-query lower bound for fixed `d`. The quadratic matrix form of this argument has `W=0`. [Quadratic matrix obstruction](quadratic-span-membership-obstruction.md)

## Reducing the common intersection to dimension zero or one

The symplectic method can shrink the known fixed intersection for `d≥4` by using more arms. Write `d=2r+ε` with `ε∈{0,1}` and use `V=H⊕W`, where `dim W=ε` and `h≥r+1`. On `H` use the invariant exterior tensor

\[
\Omega_r=\sum_{J\subseteq[h],\,|J|=r}\;\bigwedge_{i\in J}(e_i\wedge f_i).
\]

Under the symplectic identification with the dual, this is the `2r`-linear form obtained by summing over pairings of its arguments and multiplying the symplectic form on the paired arguments. It is alternating in characteristic two. When two arguments coincide, pairings joining them contribute zero, while swapping those two positions pairs all other terms into equal products that cancel. On distinct basis vectors the value is one exactly for complete symplectic pairs. This proves invariance and nonvanishing directly.

Partition the symplectic basis pairs into `r+1` balanced groups. The arm for a group consists of all points with zero projection to that group. Every flat of dimension `d` formed by `W` and `r` complete symplectic pairs lies in one of the arms, since at least one group is missed. Hence `M=vol(W)∧Ω_r` lies in the lifted span of every symplectic image. The intersection of all the arms is `W`, and again `M+ν_d(0)` distinguishes their union from `W`. For each point outside `W`, the hit probability is at most

\[
\frac{(r+1) 2^{-2\lfloor h/(r+1)\rfloor}}{1-2^{-2h}}.
\]

This gives an exponential query lower bound with `r+1` arms and public common intersection of dimension `ε`.

All of these bounds are textual results for access to the opaque support. The public feature vectors have polynomial length in `q` for fixed `d`. The bounds leave open other representations and algorithms given explicit equations for the arms or source-verifier code.
