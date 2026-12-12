# Shared singleton majority with a matching state-address bound

Let \(R\ge2\) independent rows have \(B=2^q\) raw bits each, with \(q\ge1\). A single safe word over two full saturating shifts can force all their strict-majority bits using one start, one fixed probe state, and a final product of rank two. At most two raw bits are read to evaluate any letter. The state and layer address lengths are \(O(Rq)\). The construction matches the order of the [raw-table lower bound](ordered-singleton-majority-barrier.md) when the number of allowable local reads is much smaller than a power of \(B\), including the constant-read case.

## Record heights and readout

Write \(c=B/2\). For row \(i\in\{0,\ldots,R-1\}\), use weight \(w_i=B^{R-1-i}\). Let \(w=w_0\), \(K=4wB^2\), \(H=2K\), and \(N=2K+H\). The physical states are \([0,N]\cap\mathbb Z\). The single start is zero and the terminal forbidden state is \(N\). We will make \(P_T=H\) the maximum signed prefix sum of the entire word, so the first state in the suffix preimage of \(N\) at layer \(t\) is \(2K+P_t\).

At the start and end of each row block the signed sum is zero. For row \(i\) with raw weight \(s\), enumerate the \(c\) candidates \(g\in\{c+1,\ldots,B\}\). The candidate excursion returns to zero and reaches minimum \(-2h_i(s,g)\), where
\[
h_i(s,g)= K-w_i\bigl((s-c)+(s-g)^2\bigr).
\]
For every \(s\) and candidate \(g\) the term in parentheses is at least one. This follows directly from \(s-c\ge1\) on a positive row. For \(s\le c\), put \(t=c-s\ge0\). Then \((s-g)^2\ge(t+1)^2\), and \((t+1)^2-t\ge1\). The choice of \(K\) also gives \(h_i(s,g)>0\), since the term is at most \(c+B^2\). Thus these excursions never put the translated trajectory above \(2K-2w_i\).

On a positive row, \(g=s\) achieves the deepest excursion and sets the translated trajectory to \(2K-2w_i(s-c)\). Earlier rows cannot have set a larger value. Their record heights are at most \(2K-2w_{i-1}\) for \(i>0\), and \(w_{i-1}=Bw_i>cw_i\). The probe follows the candidate excursions. Its signed sum is \(P_{t_i}=2w_i(s-c)\), reached by the extra excursion below. This excursion has no negative prefix on a positive row, so it cannot change the lower record before the probe. The actual trajectory therefore reaches state \(2K\) on every positive row. On a tie or negative row, the probe state \(2K\) is at or above the first forbidden state \(2K+P_{t_i}\). Both conditions force the designated label.

## Dense words with fixed slot lengths

Use the chronological pairs \(UU\), \(DD\), and \(UD\) for signed contributions \(2,-2,0\). A zero pair can rise one step above its preceding signed sum and cannot fall below it. A sequence of positive or zero pairs never drops below its initial level. A sequence of negative or zero pairs never drops below its final level. An excursion is a first half followed by its chronological reversal with all signs flipped. The second half exactly retraces the first half's signed sums.

A candidate's first half emits all its positive contributions, then all its negative contributions. The table gives the fixed pair capacity and the number of pairs that are active in a stage. The stated active counts describe the effect. The bit tests in the last column implement all pairs individually.

| Stage | Pair capacity | Active pairs | Local test for an active pair |
| --- | ---: | ---: | --- |
| Positive singles | \(wB\) | \(w_i s\) | Read a column and test its bit and replica index \(<w_i\) |
| Positive ordered pairs | \(wB^2\) | \(w_i s^2\) | Read both columns and test both bits and replica index \(<w_i\) |
| Positive constant | \(wB^2\) | \(w_i g^2\) | Test slot \(<w_i g^2\) |
| Negative constant | \(2K\) | \(K+w_i c\) | Test slot \(<K+w_i c\) |
| Negative singles | \(2wB^2\) | \(2w_i s g\) | Read a column and test its bit and replica index \(<2w_i g\) |

Allocate \(w\) replicas per indexed single or pair in the first two stages, and \(2wB\) replicas per single in the last stage. Emit \(UU\) on an active positive pair, \(DD\) on an active negative pair and \(UD\) otherwise. The signed sum at the end is
\[
2\bigl(w_i s+w_i s^2+w_i g^2-K-w_i c-2w_i s g\bigr)=-2h_i(s,g).
\]
It is the minimum because all positive terms precede the negative terms. The maximum is at most \(2w(B+2B^2)+1\le H\). Pad the first half to \(4K\) pairs with \(UD\), then reverse and flip this padded first half. Each candidate thus uses \(16K\) letters.

For the probe excursion, start at signed sum zero. Use \(wB\) pairs to emit \(w_i s\) active up pairs by the positive single test, then another \(wB\) pairs to emit \(w_i c\) active down pairs by a fixed slot comparison. The rest are \(UD\). The minimum is \(\min(0,2w_i(s-c))\), the maximum is at most \(2wB+1\le H\), and the midpoint is the required signed sum. On a negative row, this excursion can increase the lower record by at most bringing it to \(2w_i c\), still at most \(2K-2w_i\). Reverse and flip the half after the probe.

Use \(16KB\) letters for the whole row, padding its end with \(UD\) pairs. The \(c\) candidates occupy \(8KB\) letters, and the probe excursion uses another \(8wB\). All capacities are independent of the raw table. The probe layer is
\[
t_i=(16KB)i+8KB+4wB.
\]
The chosen widths, phases and offsets are binary-addressed. Range comparisons and low clock fields give the stage, candidate, columns and replica, including mirrored slots. Computing \(g^2\) and the weights uses polynomial-time arithmetic in the clock and state bit lengths. These lengths are \(O(Rq)\), and can be exponential in the bit length of \(R\).

## Final rank and safety

After all rows append \(D^{2K-1}U^{2K-1}U^H\). The row excursions and padding have signed sums in \([-2K+2,H]\). The last segment sets the global minimum to \(-2K+1\) and then ends at \(H\). The total span is \(2K+H-1=N-1\). Every suffix has span at most \(N-1\) and ends at its maximum signed sum. Thus the full product has rank two, and each suffix's preimage of \(N\) is the upper interval starting at \(2K+P_t\).

In translated coordinates all upper clipping boundaries are at least \(N-H=2K\). The trajectory from zero stays at or below \(2K-1\), since the translated lower boundary is always at most \(2K-1\). No upper clipping affects it and it exactly follows the running lower record. The last segment reaches this record at \(2K-1\), so the actual trajectory finishes at \(N-1\). This proves safety and the forced readout for every raw table. [Clipping formula](ordered-shift-shared-cut.md) · [Lean lower-record law](OrderedSingletonRecords.lean)

The word design and slot accounting are mathematical proofs. The Lean source linked above checks the general translated lower-record law used in the construction.
