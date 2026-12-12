# Inactive core inputs synchronize a deep triangular tail

Let a joint-quadratic ordered word have a nonempty active interval. Use the contiguous-block description at the last active row \(r\) and its closed prefix through row \(r+1\). Number bits from most significant to least significant. Write the raw core as \((u,b,v,a)\), where \(b=B_t(u)\) is the activity test and \(j=|v|\). Let \(m\) be the number of triangular rows below the closed core. Assume \(j\ge2\). If pointwise suffix trajectories of the closed core can be evaluated uniformly in polynomial time, then so can suffix trajectories and suffix-safe cuts of the whole word. No rank or physical-width bound is imposed. [Contiguous active block](contiguous-active-block.md) · [Active-low normal form](active-fresh-low-structure.md)

## Every tail row resets off the active slice

For a triangular row \(i>r+1\), let \(C_i\) be its own-bit derivative. It is affine in the preceding raw bits and the clock. Within the retaining slice \(C_i=1\), the first \(i-1\) output bits give an injection of its input prefixes. Indeed if two different retained prefixes have the same higher output, use bit \(i=1\) at the earlier prefix and \(i=0\) at the later prefix. The retained bit outputs then decrease in numerical order. On a retained prefix the row must keep the bit, since flipping it would already contradict order within that prefix.

Fix \(u,t\) and take \(b=1-B_t(u)\), so all these core inputs are inactive. Vary \(v,a\), and the \(\ell=i-r-2\) intervening tail bits. The highest \(r\) output bits are constant on this subcube. In the nonidentity quotient only its bottom control bit can change, and the influence bound for that row makes its inactive update \(R_t(\bar u)\) independent of \(v,a\). Thus whether the quotient crosses a boundary is fixed, and so is the endpoint to which the lower register resets. The identity quotient likewise resets to one fixed endpoint. Only the extra feedback bit can vary, so the first \(i-1\) output bits take at most \(2\cdot2^\ell\) values here.

If the affine \(C_i\) were nonzero on this subcube, at least \(2^{j+\ell}\) prefixes would retain. This exceeds the available distinct outputs for \(j\ge2\). The injection therefore forces \(C_i=0\) on every inactive input.

At a fixed time, an affine function vanishing on the inactive hyperplane is either zero or the affine core activity bit. The state slopes of both the activity bit and \(C_i\) are fixed across time, so that choice cannot vary between addresses. Thus each tail row is either always an overwrite, or keeps its own bit on exactly the active core inputs and overwrites it elsewhere. Every overwrite depends only on higher old bits.

## Search inactive times without evaluating a variable core trace

Given an interval of clock steps, evaluate the actual closed core at its first layer using its pointwise evaluator from the original query input. A completely active path keeps its high quotient \(u\) fixed and shifts the \(w=j+2\) bits \((b,v,a)\), appending the decoder's feedback.

Check the first \(\min(w,\text{interval length})\) activity signs against the initial queue bits. For every later tested bit to be correct, the feedback at each earlier step \(t\) for which \(t+w\) is still in the interval must equal \(B_{t+w}(u)\). At such a test the prescribed queue is
\[
(B_t(u),\,B_{t+1}(u),\,\ldots,\,B_{t+w-1}(u)).
\]
These conditions are sufficient by induction and necessary because all these queue bits must subsequently be tested before the interval ends. Thus they give an exact interval predicate for absence of inactivity. No representation of the actual core trace as a function of a variable clock address is needed.

Test the feedback identities in polynomial time by subdividing the address domain. Choose a dyadic size greater than \(w\), enumerate the low residue of \(t\), and split the one possible high increment into carry cases. This handles all shifts \(t,\ldots,t+w\) simultaneously, since they use only the same high prefix or its increment. In each case the shifted \(B\) values are affine in the free address bits. Substituting them into the joint-quadratic feedback gives a quadratic discrepancy, so nonzero existence is checked by degree-two support samples after affine substitution. Restrict to the queried interval by binary-prefix decompositions. This proves polynomial interval feasibility and consequently polynomial first/last inactive-address searches.

## Use only the last resets and short active suffixes

Every inactive step makes all tail rows read strictly higher old bits. During every active step a row reads only itself or higher old bits. Therefore after \(m\) inactive steps, interspersed with any number of active steps, the whole tail forgets its value before the first of those resets. Locate the last \(m\) inactive steps, or all of them if fewer exist. Initialize the tail arbitrarily if there are \(m\), and from the actual query state if there are fewer.

Process these inactive steps in chronological order, along with the active gaps and any final active suffix. In an active gap, the retaining rows are fixed. The always-overwriting rows read only strictly higher old bits, so they forget their earlier values after \(m\) active steps, conditional on the fixed retaining bits and the true core trace. For a gap of length at least \(m\), simulate only its last \(m\) steps, supplying the true core value at each address by the pointwise evaluator. For a shorter gap simulate it entirely. Each retained inactive step is evaluated directly on the resulting tail and the true core state at that address. This uses polynomially many polynomial-time operations.

The endpoint evaluator gives the canonical suffix-safe cut under safety. The size condition on the active block is essential to the counting argument: for smaller \(j\) the inactive core image can be large enough to accommodate the whole affine retaining slice. This result does not treat a core whose pointwise evaluation is itself unresolved. The proof is in text.
