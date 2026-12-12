# Rank-three packets for the three-bit independent-overwrite register

Take the ordered independent-overwrite core with one control bit and a three-bit register. The binary activity sign \(B(t)\) is affine. The least supported address bit of \(B\) has weight \(M\). At \(M=2\) or \(M=4\), exact suffix trajectories are computable in \(\mathsf{FP}^{\mathsf{NP}}\) uniformly in the binary horizon and quadratic clock description. The four-bit physical state begins at an arbitrary supplied value.

Split a query into aligned dyadic cubes. The [low-polar-rank compiler](low-polar-full-decoder.md) handles clocks of bounded polar rank. Otherwise the [high-rank fibre lemma](high-rank-feedback-fibres.md) applies to the one pure quadratic feedback channel after fixing the bounded number of affine profiles. For sign \(e\), complement \(f=1-e\), control \(c\) and register \((b,a,z)\), the resulting canonical-fibre form is as follows. When \(b=e\), shift to \((c,a,z,h)\), with \(h=J(t)+C c+\lambda_1a+\lambda_2z\). Otherwise reset to \((f,c,c,h)\), with \(h=J(t)+Cf+(\lambda_1+\lambda_2)c\). Here \(\lambda_1,\lambda_2,C\) are fixed bits and \(J\) is quadratic. This follows from the [canonical coefficient calculation](independent-exact-polynomial.md). Changing the scalar quadratic bit complements every feedback output at a fixed affine clock profile.

## Two slots per sign block

When \(M=2\), an aligned run of four letters has signs \(e,e,1-e,1-e\). The next aligned four-slot run has signs of the same form, with its own initial sign. The eight-slot packet formed by these two runs has a rank-at-most-three alternative under a simultaneous complement of all its feedback bits. This claim permits the two starting signs and both four-bit feedback patterns to vary independently. [Lean](MediumSixteenPackets.lean) proves it.

The finite check separates the first four-slot combinations for which one of the two colors already has rank at most three. Both colors can have larger rank only when \(C=\lambda_2=0\). In that case the only four-bit feedback words for the first four-slot packet, encoded with the first slot least significant, are \(2,5,10,13\) for \(\lambda_1=0\), and \(3,4,11,12\) for \(\lambda_1=1\). The second four-slot packet forces at least one of these pairs below rank four, whichever next starting sign and feedback word is supplied.

## Four slots per sign block

When \(M=4\), a single aligned four-letter packet has constant sign. For each feedback coefficient triple, sign and four-bit feedback word, one complementary color has rank at most three. This is the second finite check in [Lean](MediumSixteenPackets.lean).

## Compact clock description and evaluation

Use the packet start index as the high clock field and the within-packet address as the two or three low bits. Each packet is determined by one quadratic high bit and a constant-size affine profile. The mixed high-low terms supply at most one affine form per low bit; all pure-low coefficients are fixed. The same quadratic bit therefore complements all four or eight values of the packet feedback. Maps and images have a table on sixteen states. Handle clipped endpoint packets directly. These conditions meet the [fixed-rank hierarchy compiler](quadratic-forced-rank-hierarchy.md) at threshold three, which gives the \(\mathsf{FP}^{\mathsf{NP}}\) bound for the endpoint. An affine sign can become constant when its active address bits are fixed on a cube; a constant-sign piece can be handled by the long-packet polynomial compiler or constant many direct steps if short. This analysis does not establish NP-hardness or preclude a polynomial-time algorithm. The rank-three obstruction to a uniformly forced rank-two packet is real, since two complementary choices can each preserve three points [for arbitrarily long packets](medium-overwrite-complement-obstruction.md).

Lean checks the finite packet rank claims. The canonical-fibre reduction, packet description and complexity implication are text proofs. [Axiom audit](medium-sixteen-packets-audit.log)
