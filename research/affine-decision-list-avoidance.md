# Affine decision-list avoidance on symbolic binary intervals

Let \(a\) be Boolean parameters, \(x\) a binary address, and \(U_a=\{x:A x=b(a)\}\) with fixed \(A\) and affine \(b\). Fix a constant number of affine clock readouts. An event requires a positive flag at one endpoint of a consecutive pair, and depends on its two readout labels and on the two values of the same affine flag. The readouts may be affine in \(a,x\). For affine bounds \(L(a),R(a)\), absence of these events in the interval has a polynomial list of affine-system branches. The scalar clock may be affine, or a fixed bounded-polar-rank quadratic on the local address encoded into a constant number of affine readouts. Both fixed and affine-variable numerical bounds are allowed.

Here the event is indexed by its flagged endpoint. Counting its neighbor inside a prescribed interval uses one fixed numerical shift of one bound. An affine bound shifted by one is made affine on a polynomial carry partition. Coincident flags can be assigned either role. A fixed number of roles, profile types, and subintervals can be intersected.

## Normalize the raw carry as an affine decision list

Fix the role, the profile at its flagged endpoint, and its predecessor or successor convention. The profile equations and the flag give one affine coset. For a specified raw carry, both endpoint labels follow from the fixed profile and known XOR address difference, and the other endpoint's flag follows by multiplying that difference by \(A\). Thus permitted carries are a fixed subset. An all-ones source or all-zeros receiver at the clock boundary is a separate terminal case. Readout formulas taken on different fixed parities can use the same argument by adding finitely many affine differences to the source profile.

Parametrize the coset increasingly by its free bits using lowest pivots. The raw interval becomes an intrinsic interval with piecewise-affine endpoints, by the [affine floor and ceiling lemma](affine-interval-avoidance.md). Split at the highest differing intrinsic bit of the two projected endpoints. This gives a prefix and a suffix in their respective fixed high prefixes. Substitute those high bits into every readout. The calculation below is on one full lower cube with a prefix or suffix bound. An empty or single-slot interval is direct.

In order of increasing raw bit significance, test whether the raw bit equals the carry's passing bit (one for a source and zero for a receiver). The output is determined by the first failed test. These tests are affine in the lower free address and \(a\). Process their coefficient rows in order. Every dependent row has a fixed linear expression in preceding independent rows. Conditional on passage of these independent tests, the dependent row is a known affine bit of \(a\). Guess the first dependent test that fails, or none, enforcing preceding passes by affine equations. It stops the list. Before this stop, the independent tests can take arbitrary values. Choose a fixed linear right inverse and shift the address by one affine vector so that passing corresponds to zero in every surviving independent row.

Extend the independent rows to a full linear coordinate flag. The event language is now an affine translate of a set defined by which coordinate first differs from zero in that flag. The allowed leading coordinates are fixed by the carry types. If the all-pass stratum is included, include all extension coordinates and the zero vector. Otherwise include none of these.

A binary prefix relative to a threshold is the threshold, if inclusive, plus the nonzero bitwise differences whose leading coordinate has threshold bit one. A suffix uses zero instead. Hence intersection with the interval reduces to the two-flag calculation below, with an affine translate \(r(a)\) and affine availability bits for the second flag.

## A common basis for two flags

Any two complete linear flags can be made coordinate flags simultaneously, with possibly different coordinate orders. Let \(K_i,F_j\) be their descending flags and consider the grid of intersections \(K_i\cap F_j\). At each cell choose representatives for the quotient of \(K_{i-1}\cap F_{j-1}\) by
\[
 (K_i\cap F_{j-1})+(K_{i-1}\cap F_j).
\]
Its dimension is zero or one. The sum of these dimensions is the ambient dimension by telescoping. Reverse induction on the grid shows the selected vectors span every intersection. They are therefore a basis. All computations are Gaussian elimination.

Write \(\alpha,\beta\) for the priority orders of the common coordinates, with lower rank denoting earlier priority. Let \(S_C\) consist of vectors with nonzero leading \(\alpha\)-coordinate in a fixed allowed set \(C\), and \(S_D\) consist of vectors with nonzero leading \(\beta\)-coordinate in an allowed set \(D\). The bits \(D_j\) are affine in \(a\). We must enforce \(r(a)\notin S_C+S_D\). If either language also contains zero, deal separately with that summand equal to zero. This only tests the leading coordinate of \(r\) in one order, by an affine case split. A zero value of \(r\) has a separate all-zero branch.

## The two-order avoidance lemma

Use \(i\) for a coordinate in \(C\). If \(x\) has leading \(\alpha\)-coordinate \(i\), then \(y=r+x\) has its coordinates forced to \(r_j\) on \(\alpha(j)<\alpha(i)\), and to \(1+r_i\) at \(i\). Its other coordinates are arbitrary. Define
\[
 p_i=\min\{\beta(j):\alpha(j)<\alpha(i),\ r_j=1\},\qquad
 d_i=\min\{\beta(j):\alpha(j)>\alpha(i),\ D_j=1\}.
\]
Use dummy values \(n+1\) for absent \(p_i\) and \(n+2\) for absent \(d_i\), where \(n\) is the dimension. Put \(k_i=\min(p_i,\beta(i))\) if \(r_i=0\) and \(k_i=p_i\) otherwise. Interpret \(D_k\) for a rank \(k\) as \(D_{\beta^{-1}(k)}\) when real, and zero when dummy. The rank \(k_i\) is the first forced one in \(y\), or means there is no forced one. The possible leading \(\beta\)-coordinates of \(y\) are this first forced one, if real, and all free coordinates earlier than it. Thus \(i\) admits no event exactly when
\[
 k_i<d_i,\qquad D_{k_i}=0.
\]

As \(i\) moves in the \(\alpha\)-order, \(p_i\) is nonincreasing and \(d_i\) nondecreasing. Guess the first \(i_0\in C\) for which \(p_i<d_i\), or no such \(i_0\). Before that crossover, avoidance implies that \(k_i=\beta(i)\) for all \(i\in C\). Enforce this by requiring \(r_i=0\), all earlier-\(\alpha\) support bits at smaller \(\beta\) rank to be zero, \(D_i=0\) at coordinate \(i\), and all later-\(\alpha\) \(D\) bits at smaller \(\beta\) rank to be zero. These are affine constraints. They are complete before the true first crossover, and sufficient even if the guessed crossover is later than the earliest. In the no-crossover branch impose them on all of \(C\).

At \(i_0\), guess its prefix minimum \(p\), real or dummy. Enforce it by setting its support bit to one if real and clearing all smaller-\(\beta\) support bits in the preceding \(\alpha\) prefix (all preceding bits if dummy). Clear all \(D\) coordinates to the right of \(i_0\) in \(\alpha\) with \(\beta\) rank at most \(p\). This enforces \(p<d_{i_0}\). Guess \(r_{i_0}\) and check that the first forced one at \(i_0\) is outside \(D\). Let \(p'\) be the prefix minimum after including \(i_0\). Every future support improvement has \(\beta\) rank smaller than \(p'\), so it is outside \(D\) by the cleared suffix tests. Every future special leading coordinate \(\beta(i)<p'\) is outside \(D\) for the same reason. The free-coordinate test stays satisfied because \(d_i\) cannot decrease.

If \(D_{p'}=0\), all later coordinates in \(C\) are safe. If \(D_{p'}=1\), guess the first future support improvement \(q\) with \(\beta(q)<p'\), or none. Enforce it by the selected support bit and zero tests for preceding potential improvements. For every \(i\in C\) after \(i_0\) and up to \(q\), including \(q\), require \(r_i=0\) and \(\beta(i)<p'\). These are exactly the special-coordinate conditions needed while the prefix minimum remains forbidden. If \(q\) itself lies in \(C\), this branch is impossible since \(r_q=1\). After \(q\) enters the prefix, its minimum and all further improvements are outside \(D\), so no other conditions are needed. If there is no \(q\), apply the special-coordinate conditions to the whole remaining list.

There are polynomially many choices of \(i_0,p,q\) and the inspected bits. Every branch uses only affine equations. Every avoiding assignment appears in the branch using its real first crossover and first improvement when needed. Conversely each branch enforces the exact pointwise avoidance condition at all positions in \(C\).

## Local windows and exact gaps after scalar pinning

A fixed number of inspected offsets, including lookaround on both sides, reduces to the same calculation. Group addresses into constant-size power-of-two bins wider than the window, and fix the center residue. At most one adjacent bin is also read. Its long carry or borrow is the affine decision list above. Readouts and flag status at the other offsets depend on the fixed low residues and XOR mask of this one carry. A positive anchor can be chosen among the finitely many offsets and the event moved to that anchor for the avoidance calculation. The numerical interval is shifted by its fixed offset on polynomially many endpoint carry branches. Distinct clocks across a dyadic seam add a bounded number of explicit boundary events.

After scalar pinning, bounds may remain extra Boolean parameters with affine numerical address representations. Enforce endpoint labels and the pinning conditions in the same branch. The present lemma supplies the positive-flag part of the absence test. The [strict-medium compiler](strict-medium-polynomial.md) constructs the scalar-pinning reference bin in the physical word.

The two-order criterion and its branch search were checked against direct bit-vector enumeration for all common-basis permutations, allowed sets, and right-hand sides through dimension four, giving 101,512 comparisons. Lean checks the two-order compatibility theorem and the avoidance test for one first-order stratum. The affine coset reduction, simultaneous basis, and branch bound are textual. [Lean](TwoOrderLeading.lean) · [Replay](check-two-order.py) · [Output](two-order-replay.log)
