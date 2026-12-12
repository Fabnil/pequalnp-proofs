# Uniform cuts with a fresh high bit and time-varying joint-quadratic updates

Let \(y\) be an \(s\)-bit persistent register and \(a\) one high bit. A letter at binary time \(t\) has the form \(F_t(a,y)=(\tau(t),\Phi_t(a,y))\). Each \(\Phi_t\) is nondecreasing in the numerical order on \(s+1\) input bits. Its coordinates have degree at most two jointly in state and clock bits. The fresh bit \(\tau(t)\) is independent of the state and has bounded clock degree. The description gives these polynomials, or a polynomial-time decoder with the same degree promise on the valid initial clock interval.

There is a deterministic polynomial-time suffix-safe cut compiler on safe graphs of this form, with binary horizon and no rank promise. The physical width and horizon may both be exponential. With at least two fresh high bits the rectangular projection bound gives bounded forgetting even for time-varying updates. This note proves the remaining one-bit case.

## Invert a threshold

To recover the suffix output of \(y\), decide whether it reaches a numeric threshold \(z\). Work backwards. Threshold zero and the threshold above the chain give constant answers. Otherwise put \(d=\nu_2(z)\). The top \(s-d\) output coordinates ignore the bottom \(d\) raw input bits, by the rectangular degree bound. Thus every first raw preimage endpoint for \(z\) is divisible by \(2^d\).

Drop those bits and write the remaining input as \((p,x)\), least significant bit \(x\) last. The top output is \(G_t(p)\) and the final output bit is \(A_t(p)x+B_t(p)\), where
\[
 A_t(p)=\lambda(p)+\alpha(t).
\]
Here \(\lambda\) is linear with coefficients independent of \(t\), while \(\alpha\) is affine in the clock bits. A monomial containing both \(p_i\) and \(x\) already uses degree two. Independence of \(G_t\) from \(x\) follows by projecting away one additional output bit.

For each fixed \(t\), active prefixes \(A_t(p)=1\) meet every fibre of \(G_t\) at most once. Each active prefix gives the increasing pair of final output bits \(0,1\), so two active prefixes in the same fibre would force a decrease between them. There are at most half as many possible higher output prefixes as input prefixes. If \(\lambda=0\), this implies \(A_t=0\) at every valid time. The projected map ignores \(x\), so a nonconstant pullback raises \(d\) by at least one. Find its first raw endpoint by binary search, then restrict to the half with the actual high bit. There are at most \(s\) such steps.

If \(\lambda\ne0\), the active hyperplane \(\lambda(p)=1+\alpha(t)\) has size exactly the higher output capacity. Every higher output prefix therefore has exactly one active prefix. The first raw endpoint for the odd scaled threshold \(2m+1=z/2^d\) is \((p_t(m),1)\), where \(p_t(m)\) is the \(m\)-th active prefix in numerical order. Solve for the least significant nonzero coordinate of \(\lambda\). Inserting this bit parametrizes the hyperplane in increasing order, since it is determined by more significant coordinates alone. This makes \(p_t(m)\) affine jointly in the bits of \(m,t\).

The high bit of \(p_t(m)\) is the expected high bit. If the supplied high bit is greater or less, the pullback is the whole persistent chain or the empty set, respectively. On a match, remove that high bit and retain the low odd bit of the raw endpoint. The valuation \(d\) persists and the payload updates affinely. The same \(\lambda\) remains nonzero at all earlier valid times for this valuation. [Fixed-update version](one-fresh-high-compiler.md) · [Rectangular influence](ordered-rectangular-influence.md)

## Compute the first mismatch without enumerating the inverse orbit

Write the times in the active part as \(t_j=C-j\), where \(C\) is the first backward time. If all high bits matched, the payload recurrence would be
\[
 m_{j+1}=L m_j + U\,\mathrm{bits}(C-j)+c.
\]
The expected high bit at offset \(j\) is affine in \(m_j\) and the bits of \(C-j\). To find the first mismatch, it is legitimate to follow this hypothetical recurrence without checking the matches so far: the actual inverse follows it up to the first discrepancy.

Expand the recurrence over \(\mathbb F_2\):
\[
 m_j=L^j m_0+\sum_{0\le h<j}L^{j-1-h}\bigl(U\,\mathrm{bits}(C-h)+c\bigr).
\]
This is a polynomial-dimensional linear readout of a product of two allowed matrices per input bit of \(j\). Here is a construction of that representation.

- The first term uses \(I\) or \(L^{2^i}\) at bit \(i\).
- For the sum, scan \(j\) from least to most significant, summing over the two choices of each bit of \(h\). Keep the two borrow bits for the ordinary binary subtractions \(j-1-h\) and \(C-h\). The former uses an initial borrow one. The produced bits give the power of \(L\) and the bits contributing to the forcing vector, respectively. Keep the tensor product of the accumulated matrix and the homogeneous forcing vector. Matrix multiplication by \(L^{2^i}\), and the update adding a fixed column of \(U\) to the vector, act linearly on this tensor once the bits and borrow states are fixed. Use a direct sum over the four borrow states. Adding the two linear maps for the two choices of the next bit of \(h\) sums exactly over all its values. At the end keep only zero final borrows, which enforces \(h<j\) and \(h\le C\). The latter is automatic in the required range. The bilinear product of the accumulated matrix and vector is a linear readout of their tensor.
- The affine part of the expected bit uses a subtraction from fixed \(C\). The actual high bit ordinarily equals \(\tau(C-j-1)\), since it was written by the preceding forward letter. Its bounded-degree polynomial is evaluated by a monomial feature vector, multiplied by the produced clock bit whenever that bit is part of the monomial. Track the subtraction borrow by a direct sum as before. Handle the first forward letter's supplied high bit separately.

The direct sum of these representations gives the discrepancy between expected and actual bits. Address words may use an extra bit to accommodate a full clock cube and the number of completed steps. Only offsets in the valid suffix are queried.

For an interval of offsets, decompose it into polynomially many aligned binary blocks. In each block, propagate a basis of the span of reachable vectors under the bit matrices, using one branch for a fixed bit and both branches for a free bit. A linear discrepancy vanishes throughout the interval exactly when it vanishes on each final span. Binary search thus finds the first mismatch in polynomial time. Its sign determines the constant pullback. When there is no mismatch, the same weighted representation evaluates the final payload at the known total number of steps. Compare its threshold to the supplied low register. Binary search on \(z\) recovers the exact terminal low register, and the terminal high bit is given by the last fresh update for a nonempty suffix. Apply the graph's terminal forbidden predicate to obtain the suffix-safe cut.

The coefficient extraction needed by this proof uses degree at most two and bounded clock degree. On a valid initial clock interval, every subset of the support of a valid index is valid as well. A coefficient whose minimal support address is outside the interval never contributes at a valid time. Thus the coefficients on the actual interval can be recovered by polynomially many small-support evaluations. Coefficients of state-only mixed terms can in particular be recovered at one valid time.

The estimate uses no bound on product rank, trajectory period, or physical width. It concerns an overwritten high offset and does not cover arbitrary joint-quadratic maps whose high output depends on the old state. The time-dependent inverse and weighted convolution arguments are written proofs. [Lean check for the local affine-feedback example](FreshHighFeedback.lean) · [Fixed-feedback clock representation](quadratic-inverse-lfsr.md)
