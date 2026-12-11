# Recognizing ordered bounded-fibre cubic block decoders

Fix an odd prime \(p\) and constants \(K,k\). For a binary-indexed joint cubic decoder on a full numerical binary state chain, one can decide in deterministic polynomial time whether the following promises all hold on the legal clock interval:

- Every output is Boolean.
- The decoder has a common consecutive state-block partition of width at most \(k\) with closed output prefixes at the block boundaries.
- Every letter is nondecreasing and has fibres of size at most \(K\).

The partition may be supplied or recovered within the same bound. State count and horizon may be exponential. The result also holds for fixed degree \(d<p\) when \(p\ge5\). It gives an effective entrance test for the [deterministic trajectory and cut theorem](compact-radix-trajectories.md).

## Structural tests and clock types

Split the legal interval into dyadic cubes. Check Booleanity by squarefree coefficient comparison in \(F_j(1-F_j)=0\), and use the squarefree monomials to find every common closed-prefix boundary. Taking all the closed boundaries gives blocks of the smallest widths, so this also checks whether a suitable partition exists. When a partition is supplied, check it directly.

Run the [radix-band diagnostic](odd-field-radix-bands.md#extracting-arithmetic-bands) on each clock cube. If it marks more rows than the bound in that theorem, at least one of order and the fibre cap fails. Reject in this case. A smaller set of marks gives the arithmetic band description even before either promise has been verified. Its local reconstruction uses only the tested row and adjacent-label identities. Every band therefore computes a map \(X\mapsto\lfloor(X+r2^b)/c\rfloor\) with \(1\le c\le K\) and \(0\le r<c\). Only its head row and a constant number of nearby raw bits are needed to recover the band parameters. The other components are constantly many exceptional rows.

Apply the [affine observation theorem](odd-prime-ordered-word-products.md#the-affine-dependence-input) to the constant number of band heads and exceptional rows. The resulting constant number of clock-only observations determine the whole letter simultaneously for all raw states. Their attainable vectors on a clock cube and representative addresses can be enumerated by dynamic programming through the clock bits, at each step retaining one representative per vector.

## Testing one letter on several input tracks

Fix a representative clock. For each band, specialize the head row on every choice of the constant-size table window from the diagnostic, setting bits below the window to zero. Include the constant number of exceptional rows and the raw prefix bits used to recover each entering remainder. There are constantly many specialized polynomial rows. Apply the same affine observation theorem in the state variables. Their joint state observation vector, of constant dimension, determines the full table-label choice, each band's divisor and entering remainder, and every exceptional output. Its attainable values can again be enumerated with a representative using prefix dynamic programming. Evaluate the rows at that representative to obtain the parameter values for each state observation vector.

For order, guess such a vector for each of two raw input tracks. Scan them in parallel from most to least significant. Verify their guessed state observations by updating their affine sums. Compare the two raw input addresses and the two outputs by retaining the less, equal or greater status at every step. To emit a band's output digits, initialize a remainder \(R\) to the entering remainder from the guessed vector. For each raw bit \(x\) in the band emit \(\lfloor(2R+x)/c\rfloor\) and replace \(R\) by \((2R+x)\bmod c\). This is exact long division and the remainder lies in a constant-size set. Exceptional output bits are already determined by the guessed vector. The dynamic program searches for two verified tracks with \(x<x'\) and \(F(x)>F(x')\).

For the fibre cap, instead use \(K+1\) simultaneously ordered raw tracks with identical outputs. If a fibre is too large, ordering distinct inputs within it supplies these tracks. In both tests the number of tracks, the observation dimensions and the radix remainder state sizes are constant. Reachability through the raw bits takes polynomial time and can return the violating inputs. Testing all representative clocks proves the claim. The proof uses the existing affine dependence and radix reconstruction results, and the finite verification is given here as a deterministic algorithm.
