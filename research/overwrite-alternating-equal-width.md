# Polynomial midpoint inversion on alternating blocks of length w

In the active overwrite model of the five-threshold compiler, consider the case in which the complete constant-\(B\) runs in the queried interval are alternating aligned blocks of length exactly \(w\), with \(w\) a power of two. This is the case of one supported clock bit at the matching position. Partial boundary runs are allowed. With a quadratic fresh-bit producer, the compiler in this case is deterministic polynomial time, even if the threshold visits the middle exponentially often. [Inverse and canonical threshold coordinates](active-overwrite-five-thresholds.md)

At each checkpoint after a complete block, use indices \(0,1,2,3,4\) for thresholds \(0,\nu_B,N,N+\nu_B,2N\), where \(N=2^w\), \(\nu_0=1\), and \(\nu_1=N-1\). Let \(E\) say every fresh bit of the next complete run is favorable to its new sign, meaning it equals one minus that sign. A near-endpoint payload from the opposite run starts at distance \(N-1\) to the new endpoint. It reaches that endpoint in \(w\) steps exactly when the binary word of \(w\) favorable indicators equals \(N-1\). A middle start consumes the first letter resetting to distance \(N/2\), then yields the near threshold in the new half after its remaining \(w-1\) letters. Thus the maps \(X_0,X_1\) for a switch from sign zero to one, and \(Y_0,Y_1\) for a switch from one to zero, are
\[
\begin{array}{c|cc}
& E=0 & E=1\\ \hline
X & (0,1,3,3,4)&(0,2,3,4,4)\\
Y & (0,1,1,3,4)&(0,0,1,2,4).
\end{array}
\]
Here \(Y\) is obtained by reflecting indices of \(X\), as complementing the sign exchanges the endpoints and two near states.

Start at a sign-zero checkpoint, processing at most one initial macro if necessary to reach this orientation. Let \((a_i,b_i)\) be the favorable flags for the two next runs of pair \(i\), namely the flag for \(X\) and then the flag for \(Y\). The four pair tables in order \(00,01,10,11\) are
\[
(0,1,3,3,4),\quad (0,0,2,2,4),\quad
(0,1,3,4,4),\quad (0,1,2,4,4).
\]
Both extremes are fixed. Starting at index one, the only possible change is absorption at zero on a pair of type \(01\). Starting at index two or three, any surviving pair ends at index three when \(b_i=0\) and index two when \(b_i=1\). The only absorption is at four when the entering index is three and \(a_i=1\). For the first pair use the given entering index; for subsequent pairs test the local pattern \(b_{i-1}=0,\ a_i=1\). Thus evaluating exponentially many pairs reduces to existence tests for fixed favorable-flag patterns on neighboring macro blocks, plus the last flag.

To evaluate those tests, let \(n\) be an aligned forward block index and consider addresses \(nw+r\) with \(0\le r<w\). The consumed fresh values come from \(\tau(nw-1)\) and from \(\tau(nw+r)\) with \(0\le r<w-1\). Requiring all the latter evaluations to equal the favorable bit uses a system of affine equations in \(n\) and at most one quadratic equation: the polynomials obtained from different fixed low offsets share their quadratic part in the high address bits. Subtract one reference equation from the others. The shifted endpoint \(\tau(nw-1)\) gives one more quadratic equation after a carry partition of \(n\). The flag's negation is handled as a Boolean combination of those same predicates. A fixed number of neighboring flags can be tested simultaneously by polynomially many carry partitions for their bounded shifts and by a constant number of quadratic equations and affine systems in each partition. Choosing a parity, bounding the block index, and determining the orientation of the flags are affine conditions after a binary-prefix split. The quadratic block elimination algorithm decides each such Boolean combination in polynomial time. [Quadratic block elimination](quadratic-block-elimination.md)

There is one constant-run calculation for each clipped boundary, and at most one unpaired full block at each end. A supplied fresh bit in the first forward letter is handled directly as in the five-threshold compiler. The rest is the pair calculation above. This proof needs exact-length alternation of the complete blocks. A run of a different length can leave a transient payload outside these pair tables.
