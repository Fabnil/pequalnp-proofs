# Modular detection for unions of four binary affine flats

Let `V = F₂^q`, and let `X_v` be the raw Boolean membership variable for each `v ∈ V`. An input is promised to be empty or the union of at most four affine flats. The polynomial to be constructed is allowed to depend on `q`, the fixed odd prime `p`, and any fixed restriction on the cover. Its degree must be independent of `q`. The cover, its directions and its offsets are unavailable to the polynomial.

The method that compresses a support while preserving every affine pattern count breaks for four flats. A nilpotent Jordan block gives a counterexample in every odd characteristic. A bound on the one-sided direction gap between some pair of arms restores the method, even for four flats with arbitrary offsets and intersections. The same nilpotent family has a separate degree-four counting test over primes at least seven. This shows directly that the obstruction to compression leaves bounded-degree detection open.

## An unlabelled obstruction to preserving all pattern counts

For every odd prime `p` and integer `r ≥ 6`, let `T` be a nilpotent Jordan block of length `r` on `E = F₂^r`. In `E ⊕ E` take the four linear spaces

```
A = {(x, 0) : x ∈ E},  B = {(0, x) : x ∈ E},
C = {(x, x) : x ∈ E},  D = {(x, Tx) : x ∈ E}.
```

Write `S_r = A ∪ B ∪ C ∪ D`. All four have dimension `r`. The pair `A,D` intersects along the line `ker(T) ⊕ 0`. The other pairs intersect only at `0`. In particular, `C ∩ D` is zero because `I+T` is invertible, with inverse `I+T+···+T^(r−1)` over `F₂`.

**Recognition of the unlabelled arms.** If a `d`-dimensional affine flat `F ⊆ S_r`, where `d ≥ 6`, is contained in none of the arms, every `F ∩ A_i` is either empty or of dimension at most `d−1`. The directions of two nonempty intersections meet in dimension at most one. If one intersection has dimension `d−1`, every other intersection has dimension at most two by the dimension formula inside `dir F`. Their total cardinality is at most `2^(d−1) + 3·4 < 2^d`. Otherwise each intersection has size at most `2^(d−2)`. Covering `F` requires all four to have dimension `d−2`, but two such directions must intersect in dimension at least `2(d−2)−d = d−4 ≥ 2`. Thus every flat of dimension at least six lies in an arm. In particular the four arms are precisely the flats in `S_r` of maximum dimension.

**Automorphisms.** The affine span of `S_r` is all of `E ⊕ E`. Any affine automorphism of the support therefore permutes the four arms, and it fixes their common point `0`. The image of this action on the arms preserves the unique edge `{A,D}` with a positive-dimensional intersection. This stabilizer has order four. An element of the kernel preserves the two axes, hence has block form `(P,Q)`. Preserving `C` gives `P=Q`, and preserving `D` then gives `PT=TP`. Choose a cyclic vector `e` of `T`. The value of a commuting map at `e` determines the map on the basis `e,Te,…,T^(r−1)e`, so the centralizer algebra is `F₂[t]/(t^r)`. Its invertible elements are exactly the polynomials with constant term one. Thus the kernel has size `2^(r−1)`, and the entire affine automorphism group has order a power of two.

The same centralizer computation for endomorphisms shows the linear four-space configuration is indecomposable. An idempotent with zero constant term is nilpotent, hence zero. For constant term one apply this argument to its complement. A nontrivial direct-sum decomposition would give a nontrivial idempotent. This is the nilpotent regular block in the elementary four-subspace classification. See the explicit normal forms in [Medina and Zavadskij, *The four subspace problem: An elementary solution*](https://doi.org/10.1016/j.laa.2004.05.010).

**Failure of bounded compression.** For a finite affine pattern `P`, let `Hom(P,S)` count affine maps from `aff(P)` into `aff(S)` that take `P` into `S`. Let `Inj(P,S)` count the injective such maps. For `W ≤ dir aff(P)`, maps from the quotient pattern `P/W` are exactly the maps from `P` whose linear kernel contains `W`. Subtracting exact-kernel counts in descending order on this finite subspace poset expresses `Inj(P,S)` as an integer linear combination of `Hom(P/W,S)`. At `P=S_r`, every injective self-map is an affine automorphism, so `Inj(S_r,S_r)` is nonzero modulo every odd `p`. For any smaller support `S'` the same count is zero. Consequently any `S'` preserving all the hom counts modulo `p` must have at least `|S_r|` points. With `r` unbounded there is no uniform bound on the affine dimension of such a representative. This conclusion also applies if `S'` may be an arbitrary support.

## Small patterns still distinguish the nilpotent family from empty

Let `a=2^r` and let `v` be the unique nonzero point of `A ∩ D`. The cardinality is `|S_r|=4(a−1)`, which vanishes modulo `p` exactly when `a≡1 mod p`. Define the additive energy polynomial

```
E(X) = ∑_{x+y+z+w=0} X_x X_y X_z X_w.
```

It has degree at most four, and its definition is affine invariant in characteristic two for the coordinates. When `a≡1 mod p`, one has `E(1_{S_r})=150 mod p`. To see this, work in the group algebra `F_p[E ⊕ E]`, with `e_x` the basis element at `x` and `u_L = ∑_{x∈L} e_x` for a linear space `L`. The support sum is

```
∑_{x∈S_r} e_x = U + K,
U = u_A + u_B + u_C + u_D,  K = −3e_0 − e_v.
```

For two subspaces `L,M` we have `u_L u_M = |L ∩ M| u_{L+M}`. In an ordered product of `j ≥ 1` arm sums, the four constant words contribute `4` at `0` and `2` at `v`, since `u_L^j = a^(j−1)u_L` and `a=1` in the coefficient field. Every word mixing just `A,D` contributes `2` at both positions. Every other mixed word contributes `1` at both positions. Indeed its support sum has full ambient range, and the scalar is a power of `a` from the product of the arm cardinalities divided by the full range cardinality. Thus

```
[0]U^j = 4^j+2^j−2,  [v]U^j = 4^j+2^j−4.
```

For `K^k=α_k e_0 + β_k e_v`, evaluating at the two characters of the group `{0,v}` gives `α_k+β_k=(-4)^k` and `α_k−β_k=(-2)^k`. The constant coefficient of `(U+K)^4` is therefore

```
136 − 800 + 1656 − 1112 + 270 = 150.
```

This coefficient counts `E(1_{S_r})`. For any prime `p ≥ 7`, at least one of the cardinality and the energy is nonzero modulo `p` on every `S_r`. Applying Fermat's indicator to both statistics yields the polynomial `1 − (1−(∑X_v)^(p−1))(1−E(X)^(p−1))` of degree at most `5(p−1)`. It is exact on the empty input and all affine copies of these supports. The same example thus disproves bounded preservation of **all** hom counts while it admits a bounded-degree detector using **two** counts.

## A bounded pair gap restores compression

**Theorem.** Fix a nonnegative integer `b` and an odd prime `p > 2^320`. There is a constant `D(b,p)` such that in each dimension `q` there is a polynomial over `F_p` of degree at most `D(b,p)` that detects nonemptiness of the following promise. A nonempty support admits a cover by four affine flats `A_i = a_i + U_i` for which

```
dim U_4 − dim(U_4 ∩ U_3) ≤ b
```

after a permutation. Duplicate arms are permitted, so this includes every nonempty union of at most three flats. The input membership bits have no labels for the arms.

**Finite types for a nested four-space configuration.** Put `W=U_4∩U_3`. The tuple `U_1,U_2,U_3,W` with `W≤U_3` is represented by four inclusions in the five-vertex tree `D₅`. Its sink is the ambient space. There are two short branches `U_1,U_2` and the longer branch `W→U_3→V`. A direct sum decomposition of this quiver representation gives a simultaneous block decomposition of all four inclusions. Here is a short finite-type proof over `F₂` using sink reflection. The general reflection method is due to [Bernstein, Gel'fand and Ponomarev, *Coxeter functors and Gabriel's theorem*](https://www.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=4860&wshow=paper).

At a sink the combined incoming map of a nonsimple indecomposable representation is surjective. Otherwise a complement of the image yields a simple sink summand. Reverse incident arrows and replace the sink space by the kernel of the incoming map, using projections from that kernel for the new arrows. In the reflected representation the combined outgoing map at this source is injective. The reverse operation takes the cokernel and gives back the original representation by the kernel–cokernel exact sequence. A direct decomposition on the reflected side would split this injective map and give a direct decomposition on the original side. Thus indecomposability survives. On dimension vectors the change replaces the sink coordinate by the sum of its neighbours minus that coordinate.

Model the five dimension coordinates by the coefficients of the simple roots

```
α₁=e₁−e₂,  α₂=e₂−e₃,  α₃=e₃−e₄,
α₄=e₄−e₅,  α₅=e₄+e₅
```

in a real five-dimensional auxiliary vector space. Vertex `3` is the central sink initially, and branch `1→2→3` corresponds to `W→U_3→V`. The new dimension vector is obtained by the reflection in the root of the sink. A full admissible sink sequence is `3,2,1,4,5`, and the original orientation returns after the sequence. Its product `C=s₅s₄s₁s₂s₃` sends `e₁↦e₂`, `e₂↦e₃`, `e₃↦−e₄`, `e₄↦e₁`, `e₅↦−e₅`. In particular `I+C+···+C⁷=0`. If an indecomposable could pass through eight full rounds without becoming simple at a sink, the eight vectors at the start of those rounds would all be nonzero with nonnegative coefficients in the same root basis. Their sum could not be zero. Hence every indecomposable is obtained by reversing a prefix of fewer than 40 reflections from the simple representation at the corresponding sink. There are at most 40 types. Each initial dimension vector, in the `e` coordinates, is an image of a simple root under signed permutations, hence has just two nonzero entries, each `±1`. The central coefficient equals the sum of the first three `e` coordinates, so the ambient dimension of any block is at most two.

**Modular reduction with arbitrary offsets.** Decompose the nested representation into its types with multiplicity spaces `M_j`, and let `Q_j` be the ambient space of the `j`th type, of dimension `d_j`. A change of basis on `M_j` acting as the identity on `Q_j` preserves the four nested subspaces. Choose at most `b` vectors whose classes generate `U_4/W`. In the `j`th block `Q_j⊗M_j`, expand each of these vectors and the four anchors `a_i` in a fixed basis of `Q_j`. All their coefficient vectors in `M_j` span a reserved subspace of dimension at most `(4+b)d_j`.

Set `t=ord_p(2)`. Choose a complement to the reserved subspace and split it into spaces of dimension `t` with a remainder of dimension less than `t`. On each dimension-`t` piece identify the space with `F_(2^t)` and multiply by an element of order `p`. This operation has no nonzero fixed vector on that piece. Take the identity on the reserved spaces and remainders. The resulting ambient linear map `g` has `g^p=1` and preserves all four original affine arms. It preserves `U_4` because it preserves `W` and fixes each chosen additional generator. All offsets are fixed pointwise, including offsets with coordinates in several types. The fixed ambient space has dimension at most

```
B = ∑_j d_j((4+b)d_j+t−1) ≤ 80(2b+t+7).
```

It intersects each arm at its anchor. Write `S_0=S∩Fix(g)`, a nonempty union of at most four affine flats. For every affine pattern, postcomposition by `g` partitions maps into `S` into orbits of size one or `p`. The fixed maps are exactly the maps into `S_0`. The same statement holds for injective affine maps, since postcomposition preserves injectivity. Thus all those counts are preserved modulo `p`. No algorithm for finding the original cover or the reducing map is assumed by the detector.

**Reducing to a support with no automorphism of order `p`.** Every nonempty union `Y` of at most four affine flats has fewer than `2^320` affine flats of maximum dimension. To prove this, fix a maximum-dimensional flat `F⊆Y` and an irredundant subcover of `F` by the nonempty intersections `A_i∩F` indexed by `I`. For each `i∈I`, a private point in `A_i∩F` lies outside the other intersections. One affine equation in `F` separates it from each other intersection. The flat defined by the joint private-point values is contained in `A_i∩F` and has codimension at most `|I|−1`. Let `J=∩_{i∈I} U_i`. The inclusion `F+J⊆Y` and maximality give `J≤dir F`, and the codimension bound gives `dim(dir F/J)≤|I|(|I|−1)≤12`. Every participating `A_i` meets `F`, has dimension at most `dim F`, and adds at most `|I|−1` direction dimensions outside `dir F`. The affine hull of those arms, modulo `J`, has dimension at most `2|I|(|I|−1)≤24`. For each fixed nonempty `I` the hull and `J` are fixed. Choosing at most 13 points of the quotient to span `F/J` yields a bound of `15·13·2^(24·13)<2^320` over all `I`.

An affine automorphism of order `p` of the affine span of `Y` acts trivially on this set of maximum-dimensional flats, since its size is less than `p`. Each invariant flat contains a fixed point, the affine sum over `F₂` of the `p` orbit points of any of its points. This is an affine combination because `p` is odd. Thus intersecting `Y` with the fixed flat keeps it nonempty. The affine span strictly decreases in dimension, since a nonidentity affine map of that span cannot fix the entire span. Intersections with the fixed flat keep the cover size at most four, and orbit counting again preserves pattern counts. Iterating from `S_0` gives a nonempty `S_*` of dimension at most `B` with no affine automorphism of order `p`. Its automorphism group has order prime to `p` by Cauchy's theorem.

**An explicit polynomial in the raw bits.** Choose every nonempty pattern `P⊆F₂^h` with `aff(P)=F₂^h` for each `0≤h≤B`. A rigid target `S_*` is affinely isomorphic to one of them. For that pattern, `Inj(P,S_*)=|Aut(S_*)|` is nonzero modulo `p`, so the matching input statistic is nonzero by the preceding reductions. For any pattern in this finite list use the polynomial

```
I_P(X) = ∑_{injective affine φ : F₂^h → V} ∏_{z∈P} X_{φ(z)}.
```

If its monomial is nonzero on the input then the range of `φ` is contained in the affine span of the input support, because `P` spans the source. Therefore `I_P` computes the required injective pattern count in the correct span. Every `I_P` vanishes on the empty input. The exact nonemptiness polynomial is

```
1 − ∏_P (1 − I_P(X)^(p−1)).
```

For example its degree is at most `(p−1)(B+1)2^(B+2^B)`. The same pattern list works in every `q`. When the affine ambient dimension is below `h`, the corresponding sum over injections is empty. All reductions above establish correctness of the polynomial and do not take the cover as part of the input.

## Four pairwise complementary directions

Suppose all four `r`-dimensional affine arms lie in a common `2r`-dimensional affine space, and every pair of their directions is complementary there. Every pair then meets at a unique point. If one triple of arms shares a point, the three pair intersections within that triple coincide. If another triple shares a point, the two triples have a common pair, so all four concur. Thus the total correction to the sum of the four cardinalities is six when all six pair intersections are distinct, five when precisely three arms concur, and three when all four concur. In particular `|S|=4·2^r−c` for `c∈{3,5,6}`. Over a Mersenne prime `p=2^t−1>6`, the residue of `4·2^r` is in `{2^j : 0≤j<t}`. It cannot equal `c`. Hence the degree-`(p−1)` polynomial `(∑_v X_v)^(p−1)` detects nonemptiness on this family together with the empty input. The choice `p=2^521−1` is also above `2^320`, so the complementary-direction and bounded-gap subclasses can be handled by the Boolean OR of their two polynomials over a single fixed field. [PrimeNet verification of the Mersenne prime](https://www.mersenne.org/primes/).

The general four-affine-union question is whether a bounded set of finite pattern tests, or an arbitrary polynomial of bounded degree, works across the remaining configurations. In particular the nilpotent obstruction has pair gap `r−1` at its unique intersecting pair, whereas the small-gap proof uses a fixed bound as `r` grows. The statements and calculations in this note are textual proofs. The cited classification and reflection method specify where the linear algebra comes from, while the unlabelled automorphism count, offset-preserving finite reduction, and modular tests are the steps used here.
