# Persistent product rank at the critical short-run boundary

Use the \(B\)-guard sticky ladder, with \(w=K+1\), \(K\) a power of two at least two, and the highest affine mode \(m(t)\) equal to the address bit of weight \(K\). The raw register is written from highest to lowest, with first bits \(B,G\). The active case \(B=1-m\) shifts left, dropping \(B\) and appending the last-row feedback. The inactive case \(B=m\) writes \(m\) into the first \(w-1\) bits. Thus the top output switches between AND and OR and all subsequent rows through the penultimate one use the same contiguous guard. [Sticky normal form](mixed-sticky-active-ladder.md)

Set the feedback bit \(h=G+B+m\) over \(\mathbb F_2\). This is an ordered joint-quadratic letter at every clock. At mode zero, inactive prefixes precede active ones and write upper output zero with last bit \(G\), a nondecreasing function. Among active prefixes the shifted upper outputs are strictly increasing. At the first active input the upper output is zero and \(h=1\), so the two groups are ordered across the boundary as well. The mode-one letter is the bitwise reflection of mode zero.

At mode zero, any input with a zero among its first \(K-1\) raw bits resets for at least the last two letters of a full run, so ends at \(0^w\). If its first zero is the \(K\)-th bit, its output is \(0^K a\) for its initial last bit \(a\), since it resets only on the last step. If the first \(K\) bits are all one, the run stays active and the last bit is shifted to the head. The feedback values are zero until the final letter, at which it is \(1-a\). Consequently the image of \(K\) mode-zero letters is exactly
\[
\{0^w,\ 0^K1,\ 10^K\}.
\]
The mode-one image is the reflected set \(\{01^K,1^K0,1^w\}\). Apply the mode-one block to the three mode-zero outputs in order. The two inputs \(0^w,0^K1\) stay active and yield \(01^K,1^K0\); the last input \(10^K\) is immediately inactive and yields \(1^w\). Thus the two images are transported bijectively, including in the opposite direction by reflection. The full product of any positive number of aligned runs has rank exactly three, however long the binary horizon. This extends the two-trajectory example at \(K=w-1\) and rules out giving every critical full run a two-point image. [Adjacent trajectories](sticky-ladder-variable-short-runs.md)

For the narrow example \(K=2,w=3\), rank four can persist. Write \(Z\) for the last bit and use \(h=G+(B+m)(1+Z+G)\) with the same upper rows. In numerical order the two one-step tables are
\[
(0,0,1,1,1,2,5,6),\qquad
(1,2,5,6,6,6,7,7).
\]
They are nondecreasing. Their squares have images \((0,1,2,5)\) and \((2,5,6,7)\) in sorted order. The square of the first table maps the second list to the first bijectively, and the square of the second maps the first list back. Thus even a rank-three reduction of all critical short-run products fails without control of the narrow cases. These are explicit ordered examples with affine mode and no quadratic pure-clock part.
