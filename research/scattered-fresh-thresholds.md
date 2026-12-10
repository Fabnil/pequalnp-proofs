# Quadratic ordered cuts with scattered overwritten bits

Take the full numerical chain on \(n\) bits. Fix a nonempty set \(S\) of refreshed output positions, numbered from zero at the least significant end. At time \(t\), insert prescribed clock bits \(\tau_e(t)\) at \(e\in S\) into the ordered output \(\Phi_t(x)\) on the remaining \(m=n-|S|\) bits. The state parts of the \(\Phi_t\) have joint state and clock degree at most two over \(\mathbb F_2\). The refreshed bits have bounded clock degree. Full joint degree two suffices.

If \(\Phi_t=\Phi\) is fixed, there is a deterministic polynomial-time evaluator for every suffix trajectory, with binary horizon and arbitrary physical width and rank. This includes arbitrary scattered refresh positions. More generally, in the time-varying case the same result follows if one can evaluate the suffix of the persistent prefix above the highest refreshed position in polynomial time. The work on all remaining positions is polynomial without any additional promise on their dynamics.

## Prefix cutoffs under a refreshed-bit mismatch

Let \(a=\max S\). Work backwards with an ordinary numerical threshold \(z\) on the full state. Threshold zero and the threshold above the full chain give constant answers. Otherwise set \(j=\nu_2(z)\), the position of its least significant one.

If \(j\ge a\), the decision depends only on the persistent prefix above \(a\), and possibly the single bit at \(a\). Indeed every bit below \(a\) of the threshold is zero. At the queried layer the bit at \(a\) comes from the preceding refresh, unless it is the supplied initial layer.

For \(j<a\), compare the refreshed bits at the current letter with their bits in \(z\), from most to least significant down to position \(j\). If the first mismatch is at \(e>j\), all persistent output bits above \(e\) form a prefix \(u\). Let \(u_z\) be the corresponding prefix of \(z\). The threshold condition is \(u\ge u_z\) when the refreshed bit is greater, and \(u>u_z\) when it is smaller. The latter is the cutoff \(u_z+1\) on the prefix, with all lower persistent bits unconstrained. At an overflow it gives the constant false predicate. Thus for the retained-coordinate map \(\Phi_t\) the new threshold \(\zeta\) has at least as many trailing zeros as there are persistent positions below \(e\).

If no refreshed bit above \(j\) mismatches and \(j\) is itself refreshed, compare the bit at \(j\) in the same way. A match gives the inclusive prefix cutoff, since all lower threshold bits are zero. If \(j\) is persistent, retain the one at \(j\) and delete the refreshed positions, giving an odd threshold after the trailing zeros are removed. Refreshed positions below \(j\) do not affect any of these comparisons.

More generally, a threshold \(\zeta\) for \(\Phi_t\) with \(b\) trailing zeros depends only on its highest \(m-b\) output bits. The rectangular degree-two influence bound shows that these bits ignore all raw input positions below \(n-(m-b)-1=|S|+b-1\). Consequently the least raw preimage \(K\) of \(\zeta\) is a multiple of \(2^{|S|+b-1}\). This applies also to cutoffs with still more trailing zeros. Thresholds outside the persistent range give constant pullbacks directly. [Rectangular influence bound](ordered-rectangular-influence.md)

For a mismatch at \(e>j\) the exponent is at least \(e+|S\cap[e,n)|-1\ge e>j\). At a refreshed position \(j<a\), it is at least \(j+|S\cap[j,n)|-1>j\). When \(j<a\) is persistent with all higher fresh bits matched, it is at least \(j+|S\cap(j,n)|-1\). This strictly raises valuation if at least two refreshed positions are above \(j\).

## The only persistent-valuation regime

The remaining case is a persistent \(j<a\) with exactly one refreshed position above it, namely \(a\). Put \(b=j-|S\cap[0,j)|\) and \(r=m-b=n-j-1\). After deleting the refreshed position \(a\), the retained-coordinate threshold has the form \(2^b(2u+1)\).

The highest \(r\) output bits of \(\Phi_t\) depend only on the highest \(r+1\) raw input bits, by the same influence bound. Dropping the lowest of these output rows removes dependence on the lowest of the \(r+1\) input bits. Call that input bit \(x\), and write the resulting map as
\[
 (p,x)\longmapsto (G_t(p),A_t(p)x+B_t(p)).
\]
Here \(p\) has \(r\) bits, \(G_t\) has \(r-1\) bits, and \(A_t=\lambda(p)+\alpha(t)\) for a state-linear \(\lambda\) independent of \(t\) and an affine clock term \(\alpha\). This follows because any term involving both \(x\) and a bit of \(p\) has used up degree two and cannot have a clock coefficient.

An input prefix with \(A_t(p)=1\) outputs zero then one on the last row. In each fibre of \(G_t\) there is at most one such prefix, since two would give a decrease. Thus if \(\lambda=0\), then \(A_t=0\): a constant one would use twice the capacity of \(G_t\). The least preimage ignores one more low raw bit, and its nonconstant threshold has strictly larger valuation.

Otherwise the active prefixes form an affine hyperplane of size \(2^{r-1}\), with exactly one prefix per output of \(G_t\). Let \(E_t\) be the increasing enumeration of that hyperplane. It inserts the affine value of the least-significant bit with a nonzero coefficient in \(\lambda\), which is computable from the more significant bits alone. The pivot is independent of \(t\). For the scaled threshold \(2u+1\) the least preimage is \((E_t(u),1)\): its active prefix is unique, and every preceding prefix in that fibre outputs zero in the last row by order.

For the exact raw formula let \(w=\lfloor z/2^{j+1}\rfloor\) be the bits above the lowest one. At time \(t\) the match required in this regime is
\[
 \tau_a(t)=w_{a-j-1}.
\]
When it holds, delete bit \(a-j-1\) of \(w\) to obtain \(u\). The new raw threshold is
\[
 K=2^{j+1}E_t(u)+2^j.
\]
The lowest one remains at \(j\). The payload \(w\) is updated by a fixed affine linear transformation with an affine-in-time forcing vector: delete its given interior coordinate and insert the hyperplane bit. A mismatch at \(a\) instead gives a threshold of valuation at least \(a\), or a constant.

## Evaluate the suffix

While the threshold is below \(a\) and valuation rises, take the pullback explicitly by binary search in the ordered map \(F_t\). There are at most \(n\) such stages. In a fixed-valuation regime use the affine-forcing mismatch algorithm for a fresh leading bit. It applies without change to an affine readout of the payload at an interior coordinate. Here it compares with the current clock write \(\tau_a(t)\) because the full output threshold is being pulled back. This avoids a one-letter lag in the active test. The algorithm finds the first backward mismatch or verifies the whole remaining interval without expanding the recurrence. On mismatch take the actual pullback by binary search. On complete agreement compute the final payload and test its threshold against the given input state. [Affine-forcing mismatch algorithm](time-varying-fresh-high.md#compute-the-first-mismatch-without-enumerating-the-inverse-orbit)

For fixed \(\Phi\), the persistent prefix above \(a\) evolves independently of the lower raw bits. Its projection has \(n-a-1\) output bits, so the influence bound leaves only the top \(n-a\) input bits: that prefix and its one fresh lower bit at \(a\). This is precisely the fixed quadratic rectangular low-fresh model. Its evaluator computes the prefix at the exact intermediate layer where the backward process reaches \(j\ge a\), using the original query state and the interval from that state to this layer. Its lagged bit at a forward letter is the preceding clock value unless the letter is the supplied first layer. Together with the refreshed bit at the intermediate layer this decides the threshold. [Fixed rectangular low-fresh evaluator](rectangular-two-changes.md)

Binary search on the terminal threshold recovers the exact suffix endpoint. Testing the terminal forbidden predicate there gives the suffix-safe cut. No rank or physical-width bound is used. The comparison of fresh bits, the valuation bound with cleared lower persistent bits, and the interior deletion are specific to this scattered-refresh reduction. Earlier fresh-bit compiler results supply the recurrence primitive and the fixed upper-prefix evaluator.

With at most two persistent bits above the highest refreshed position, the [four-state fresh-low compiler](coarse-four-fresh-low.md) completes the time-varying joint-quadratic case as well.
