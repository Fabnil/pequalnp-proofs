# Degree-three arithmetization on a ternary clock

Let a finite ordered word act on the numerical chain \(0,\ldots,M-1\), with the usual binary state codes. Its time addresses are a prefix of the lexicographic order on \(q\) ternary digits, and an ordinary decoder evaluates a letter at a given address and state. Assume the full product has rank at least \(M-H\). Put
\[
b=\min\bigl(\lceil\log_2 M\rceil,\lceil\log_2(4H+1)\rceil\bigr).
\]
Suppose each of the lowest \(b\) decoder output bits is represented exactly on valid address–state pairs by a polynomial over \(\mathbb F_3\) of total degree at most three in the ternary digits and binary state bits together. A uniform compiler computes the canonical reachable cut in \(\operatorname{poly}(N,H+1)3^{3b}\) time, and yields an ordinary Boolean circuit of that size up to polynomial factors. Here \(N\) counts the ordinary decoder, address lengths and start predicate. For a full binary state cube the exponent \(3b\) improves to \(2b\). For total degree two it improves to \(b\), including on truncated state chains. The result permits arbitrary ordered letters and uses a unary magnitude bound \(H\) in its running time.

The promise is on the low output bits. On a full binary state cube, a degree promise on every output bit already prevents any nonidentity letter when \(H<2^{s-d}\), where \(s\) is the state address length and \(d\) the degree bound. [Full-state degree and defect](binary-state-degree-defect.md)

## Quadratic Boolean functions on the full ternary cube

Use reduced polynomials in the ternary variables, with exponents at most two, and multilinear polynomials in binary state variables. Reducing via \(t_i^3=t_i\) and \(x_i^2=x_i\) preserves the total degree bound. A polynomial in this form is unique on a complete mixed cube.

Fix a state for now. Write a quadratic clock polynomial as
\[
Q(t)=t^\mathsf{T}A t+\ell(t)+c,
\]
with symmetric \(A\) and linear \(\ell\) over \(\mathbb F_3\). If \(\ell\) does not vanish on \(\ker A\), varying along the relevant kernel direction gives all three field elements. Otherwise complete the square. If \(\operatorname{rank} A\ge2\), diagonalize the quadratic form and vary two nonzero diagonal coordinates. Two equal nonzero coefficients give the values \(0,d,2d\), and opposite coefficients give \(0,d,-d\). In each case all three field elements appear. Therefore a Boolean quadratic has rank at most one, and its clock linear term is in the row space of \(A\). If \(A=0\), it is constant in the clock.

In joint degree two the matrix \(A\) is the same for every state, since all its entries have clock degree two already. Thus each Boolean output bit depends on at most one fixed clock linear form, uniformly over all valid states.

For joint degree three with no cubic clock terms, \(A(x)\) is affine in the binary state bits. Its row spaces together span a space of dimension at most two on a full binary state cube. Indeed, write \(A_0=A(0)\) and \(B_i=A(e_i)\), where \(e_i\) is a unit state. Each matrix has rank at most one, and \(B_i+B_j-A_0=A(e_i+e_j)\) has rank at most one for distinct \(i,j\). If \(A_0=0\), two independent nonzero image lines for the \(B_i\) would give a sum of rank two. If \(A_0\ne0\), select any \(B_i\) with an image line independent of that of \(A_0\), if one exists. Every other image line is in the span of these two, since a sum of three symmetric rank-one matrices on three independent lines has rank three. This last fact follows by writing the sum as \(UDU^\mathsf{T}\), with independent columns of \(U\) and invertible diagonal \(D\). Each \(A(x)\) is an affine combination of the base and neighbors, so its image lies in the common span. The Boolean condition puts every fiber's linear term in the same span.

On a truncated numerical chain with \(s=\lceil\log_2M\rceil\) bits, the states with highest bit zero contain the full \((s-1)\)-bit cube. The preceding argument applies on that cube. The highest-bit unit state is valid and contributes at most one extra image line via \(A(e_{s-1})\); the coefficient of the highest bit is its difference from \(A_0\). This gives a three-dimensional span on the whole valid state set.

## Cubic clock terms still give two forms

Suppose the reduced polynomial has a clock monomial of degree three. Its pure clock cubic part is independent of the state. Make an invertible linear change of clock coordinates to get a distinguished coordinate \(y\) whose square coefficient has a nonzero clock-linear part. If a monomial \(y^2 z_j\) is already present this is immediate. Otherwise choose a squarefree cubic monomial involving \(t_i,t_j,t_k\), and substitute \(t_i=y,t_j=y+z_j\). The terms containing both \(t_i,t_j\) contribute the nonzero coefficient of \(y^2 t_k\), while terms containing only one cannot cancel it. This change is for deriving the clock forms. The addresses are still processed in their original ternary digit order.

For each fixed valid state write the result as
\[
P(y,z)=a(z)y^2+d(z)y+c(z),
\]
where \(a,d,c\) have degrees at most one, two and three. The clock-linear part \(a_1\) of \(a\) is nonzero and independent of the state, because it already came from total clock degree three. If \(a=0\), Boolean values for every \(y\) require \(d=0\). Change coordinates on \(z\) to make \(a\) the first coordinate. Since \(d\) vanishes on the whole hyperplane \(a=0\), uniqueness of reduced interpolation shows that \(d=aL\) for an affine linear \(L\). The clock-linear part \(L_1\) is independent of state: the homogeneous quadratic part of \(d\) is fixed by the joint degree bound and is exactly \(a_1L_1\), so it determines \(L_1\) by ordinary polynomial division.

For \(a\ne0\), completing the square gives
\[
P=a(y+L/2)^2+c-aL^2.
\]
In \(\mathbb F_3\) the two possible square values are zero and one, so Boolean output forces \(c-aL^2=(1-a)/2\). The residual \(R=c-aL^2-(1-a)/2\), expressed in a coordinate system containing \(a\), vanishes on \(a=1,-1\). Its reduced form is \((1-a^2)D\) for an affine function \(D\) of the other coordinates: compare the three coefficients in \(a\), and use that the coefficient of \(a^2\) has degree at most one. On the hyperplane \(a=0\), the affine function \(1/2+D\) is Boolean. A nonconstant affine map on a full ternary cube takes all three values, so \(D\) is constant on that hyperplane. For this fixed state, \(P\) therefore depends only on \(a\) and \(y+L/2\). Their homogeneous clock parts give the two fixed trit forms \(a_1\) and \(y+L_1/2\) that work for every state.

## Multiply the word with a ternary sketch

Let \(I\) be the radius-\(H\) interval around a proposed start \(u\), clipped to the chain, and let \(J\) be its radius-\(2H\) counterpart. Every subproduct has defect at most \(H\), hence moves a state by at most \(H\). Thus the actual trajectory from \(u\) stays in \(I\), and each letter maps \(I\) into \(J\). The lowest \(b\) bits identify each possible output uniquely inside \(J\), as \(|J|\le4H+1\) and either \(2^b\ge|J|\) or all state bits are used. Clamp outputs to \(I\). This preserves every actual move on the trajectory and yields an ordered table of width at most \(2H+1\). [Displacement and clamping](ordered-width-and-defect.md#a-bounded-defect-probe-fits-in-a-narrow-band)

Split any prefix of the word to be evaluated into \(O(q+1)\) complete ternary-prefix blocks. Fix the high digits of one block. Its free digits run through a full ternary cube, so the Boolean classification applies separately on this block. This allows the promise to be imposed only at valid times, even if the whole valid horizon is a partial block. Collect the forms for the lowest \(b\) output bits in one sketch of rank \(r\le3b\), or \(2b\) on the full binary state cube and \(b\) at joint degree two. The ordered table on \(I\) depends on the remaining time digits only through this sketch.

Compute the block product by dynamic programming through the original free digits in most significant order. Its state consists of a digit position and the accumulated sketch offset in \(\mathbb F_3^r\). Each of the three child digits changes the offset by its digit value times the corresponding sketch column. Compose the three child products in digit order. Two calls with the same position and offset have identical sequences of subsequent table values, so one stored product suffices. At a leaf use a representative valid address with that offset and evaluate the ordinary decoder at every state of \(I\). A witness prefix can be stored at the first visit to a key. There are at most \((q+1)3^r\) keys and each composition costs polynomial time in \(N,H+1\).

The required polynomial coefficients can be recovered from decoder values by finite interpolation on supports of total degree at most three. For the clock fibers use zero and unit state vectors, with the free ternary coordinates sampled at values zero, one or two. These evaluations are at valid addresses and states. They extract the cubic clock part at state zero, or the quadratic matrices at zero and valid unit states. Reading the relevant linear forms and reducing their span are polynomial in \(N\).

For a cut query at time \(t\) and state \(v\), only allowed initial states within distance \(H\) of \(v\) can reach it. Test the supplied start predicate on these \(O(H+1)\) candidates and evaluate their prefix products, then test whether one ends at \(v\). The reachable cut is coherent on a safe word, and a forced label must agree with it. The uniform time bound therefore also bounds the circuit size and the complexity of uniform forced-label families. In particular, fixed joint ternary degree at most three and polynomial defect give polynomial-size cuts and a deterministic polynomial-time compiler independently of the horizon. This tractability can be contrasted with the small-characteristic Boolean-clock results that require nonexpansiveness or state-affine structure. [Binary-clock arithmetization](arithmetized-ordered-cuts.md)

## Any prime radix through total degree \(p-1\)

A Boolean-valued polynomial \(f\) on the full \(\mathbb F_p^q\) of total degree at most \(p-1\) is constant or a function of a single linear form. Fix a nonzero direction \(v\). Reduce the count of ones on each parallel line modulo \(p\) by summing \(f(t+\lambda v)\) over \(\lambda\in\mathbb F_p\). Only the coefficient of \(\lambda^{p-1}\) can contribute modulo \(p\). The constant term is counted \(p\) times, and the nonconstant lower powers sum to zero. The top coefficient is independent of the basepoint \(t\), because the total degree is at most \(p-1\). Thus all parallel line counts have the same residue. Either it is zero, in which case each line is entirely zero or entirely one and the function is invariant along \(v\), or it is in \(\{1,\ldots,p-1\}\), in which case the line counts all agree as integers.

If \(f\) is nonconstant, take a nonzero additive Fourier frequency \(\xi\) with nonzero coefficient. For every \(v\in\ker\xi\), its coefficient is unchanged when averaging \(f\) along lines parallel to \(v\). Equal integer line counts would make the averaged function constant. Therefore every such \(v\) is an invariant direction, and \(f\) depends only on the coset in \(\mathbb F_p^q/\ker\xi\), hence only on \(\xi(t)\). When the degree is strictly less than \(p-1\), the line counts are zero modulo \(p\) in every direction, so \(f\) is constant.

Under joint degree at most \(p-1\), the top homogeneous clock part of a decoder bit is the same at every valid state. For a nonconstant fiber \(g(\xi(t))\), this part is a nonzero scalar times \(\xi(t)^{p-1}\): its leading coefficient is the negative of the number of ones of the nonconstant Boolean function \(g\) on \(\mathbb F_p\), and lies in \(\mathbb F_p^\times\). Its vanishing set determines \(\ker\xi\), so the same clock form works on every state. The prefix-block table compiler then has at most \((q+1)p^b\) keys per block in radix \(p\). For every fixed prime \(p\) its running time is polynomial in the description length and the defect bound.

## Limits of the sketch classification

Over \(\mathbb F_3\) there is already no dimension bound for a linear clock sketch at degree four. Let \(Q\) be a nondegenerate homogeneous quadratic form on \(q\) raw trits, and set \(\beta(t)=1-Q(t)^2\). This Boolean quartic is the indicator of \(Q(t)=0\). A nonzero translation \(v\) cannot preserve it. If \(Q(v)\ne0\), it changes the answer at zero. If \(Q(v)=0\), choose \(w\) with polar pairing \(B_Q(w,v)\ne0\), and shift \(w\) along \(v\) until it becomes an isotropic vector \(z\). This is possible because \(Q(w+\lambda v)=Q(w)+\lambda B_Q(w,v)\). Then \(Q(z+v)=B_Q(z,v)\ne0\), again changing the answer. Any determining linear sketch must therefore have zero kernel and rank \(q\). The example appears even as an ordered letter that sends both states of a two-state chain to \(\beta(t)\). It obstructs sketch-based compilation without ruling out faster evaluation of such a word by other means.

The domain is also necessary. On binary clock values viewed inside \(\mathbb F_3\), a quadratic can test whether the sum of arbitrarily many clock bits is zero modulo three. Complete ternary blocks supply the line sums and quadratic classification used above.

Lean checks line-count residues, two quadratic trit facts and the absence of a nonzero period for the quadratic zero test. The classifications and compilers are written proofs. [Lean](FiniteFieldClock.lean) · [Axiom audit](finite-field-clock-audit.log)
