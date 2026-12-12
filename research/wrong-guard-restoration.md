# Wrong-guard restoration on width 128 with a flip at every boundary

Take a six-bit raw queue and one control bit, a strict run length of four, and aligned plateaus of length \(32\). Write the plateau index as \(H\) and its local slot as \(u=8v+r\). All equations on clock bits are over \(\mathbb F_2\). Let
\[
 B(32H+8v+r)=H_0+r_2,qquad
 J(32H+8v+r)=r_1(1+r_0)+(1+H_0)v_0+(1+H_0+H_1)v_1.
\]
Thus every plateau boundary is a genuine phase flip. Use the canonical upper overwrite and let the appended bit be \(J+c'+y'_5\), where \(c'\) is the output control and \(y'_5\) is the lowest of the five upper output queue bits. The raw tap mask is \(33\).

For an all-active queue the required feedback for control zero is the XOR of the prescribed heads five and six slots ahead. Its residue formula is \(r_1(1+r_0)\). The discrepancy of that ideal is therefore just the coarse slope term in \(J\). At \(H=0,1,2\) the slopes are \((1,1),(0,0),(1,0)\) and the phases are \((0,1,0)\). Only the middle plateau supports an ideal.

Encode a raw state as its unsigned seven-bit control-and-queue word, with the control first. The full plateau image after \(H=0\) is the ordinary canonical triple \((0,60,105)\). At the \(0\to1\) flip the matched fixed-control state \(105=(1101001)_2\) has second queue head zero. This is a wrong guard since the receiving phase is one. The ordered triple then follows
\[
 (0,60,105)\xrightarrow{H=1}(3,60,73)\xrightarrow{H=2}(1,54,124).
\]
The middle path \(60=(0111100)_2\) after \(H=1\) has control zero and the ideal queue \(111100\). The next flip retires it into the toggling track. All three paths survive, and the final image is again the full ordinary canonical triple.

For comparison, replace the zero slope on \(H=1\) alone by the nonzero even-parity slope \((1,1)\), retaining its residue clock and its final samples. The three inputs then follow
\[
 (0,60,105)\longmapsto(3,73,73)\longmapsto(1,124,124).
\]
The ideal is responsible for preserving rank. Hence ordinary-to-ordinary injectivity cannot force the old matched fixed-control guard in this width, even when all phase boundaries flip. The example also shows how the flag can suppress a virtual merger.

The [raw replay](check-alternating-carriers.cpp) applies all 32 letters of each plateau directly to the 128 states. The taps and three clock labels printed for this example are \(33\) and \(2,0,1\). The label modulo three selects coarse slope \((0,0),(1,0),(1,1)\), and the quotient is zero for these three labels. The replay uses the equivalent ideal-residue expression \(B(r+6)+B(r+5)\).
