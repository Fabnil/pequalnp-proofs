# A two-value fine-slope guard at a rank-three real double

Let the ordered canonical independent-overwrite core have raw queue length \(w=M-1\), where \(M\ge8\) is a power of two. Its control and upper queue output are \(c',y'\), and its appended raw bit is \(J(t)+Cc'+\lambda\cdot y'\). Put \(\Lambda=\sum_i\lambda_i\). Suppose a true doubled run of sign \(f\), of length \(2M\), starts at \(t_0\), just after a complete aligned \(M\)-run of sign \(e=1-f\). Suppose its first half and that preceding run are respectively the last two runs of an older \(R\)-plateau of index \(H\). In particular \(t_0=R(H+1)-M\). For fixed run offset \(b\) in that plateau write
\[
 J(RH+Mb+r)=q(H)+L(H)\cdot b+S(H)\cdot r+Q_0(b,r).
\]
The first \(\log_2 M-1\) coordinates of \(S(H)\) are the fine slopes used below.

If the product of the double on the preceding run's actual image has rank at least three, then
\[
 J(t_0+w)=(1+\Lambda)f+Ce,
 \qquad S_{\rm fine}(H)\in\{s_{\rm early},s_{\rm late}\}.
\]
The two constant vectors are given by explicit sample equations below. Either vector may coincide with the other, or the late template may be inconsistent and removed. Both vectors are independent of the phase. The scalar sample is the final raw address of the old plateau.

## The double has at most three routes

A raw failure at sign \(f\) with old control \(f\) is exactly the same transition as one step from the virtual uniform raw input \((e,f^w)\) at that slot \(\tau\). Call this a trial starting at \(\tau\). An old-control-\(e\) input that starts uniformly in \(f\) is a trial at slot zero. Any failure with control \(e\) locks into that control and ends at the unique locked point \(L\). It has uniform upper queue \(e^{w-1}\) and the canonical final low bit.

Apart from the single exceptional input \((f,f^w)\), all trials start by slot \(w-1\). Indeed an old-control-\(f\) nonuniform input has its first wrong original head in the first \(w\) tests. Consider any such early trial that survives the double without locking. Its emissions before slot \(w\) are all tested later in the run, because the raw delay is \(w\). They are therefore all \(f\). At layer \(w\) every surviving early trial is in the same full raw state \((e,f^w)\). Their common endpoint is one route \(E\). The exceptional uniform matching-control input contributes at most one other endpoint \(D\), even if it fails late. Thus the rank is at most three.

Rank three requires an actual surviving early trial and the actual exceptional uniform input. The append from \((e,f^w)\) at slot \(w\) is tested at slot \(2w<2M\); it must be \(f\). Its feedback formula gives \(J(t_0+w)=(1+\Lambda)f+Ce\).

## The early and late fine-slope alternatives

Take any actual early trial that survives, and write \(\tau\le w-1\) for its starting slot.

If \(\tau\le M/2\), every append at central slots \(M/2,\ldots,M-1\) is tested before the double ends. All are \(f\), and the input at each such slot is uniform with control \(e\), since all its earlier emissions from \(\tau\) onward were also tested and equal to \(f\). Thus \(J\) is constant on that half of the old last run. If \(b_f=R/M-1\), comparison of residue \(M/2\) with \(M/2+2^i\) gives
\[
 (s_{\rm early})_i=Q_0(b_f,M/2)+Q_0(b_f,M/2+2^i),
 \qquad 0\le i<\log_2M-1 .
\]

Suppose instead \(\tau>M/2\). The source is an old-control-\(f\) queue with at least \(M/2\) leading \(f\)'s, followed by a later failed original head. Use the [preceding singleton routes](delta-one-strict-route-alphabet.md) for the run of sign \(e\). Its opposite-control lock \(L\) has queue \(f^{w-1}b_L\); its early route \(E\) is the output from \((f,e^w)\) at layer one of that run. Its late route \(K\) has head \(e\), so would retry at zero in the double. Its old matching-control \(D\) remains control \(e\) and can only supply a trial at zero or lock. Thus the late surviving trial came from the preceding \(E\) or \(L\). In the first case the preceding \(E\) itself has at least \(M/2\) leading \(f\)'s. In the second case \(L\) is nonuniform, and the required exceptional input \((f,f^w)\) of the double must be supplied by the preceding \(E\), the only other eligible route. In either case the first \(M/2\) emissions of the preceding \(E\) are \(f\).

That route starts at layer one of the preceding \(e\)-run and stays active through the end, consuming its original uniform \(e^w\) heads. For residues \(r=1,\ldots,M/2-1\) of that previous run, the prescribed upper queue is \(e^{w-r}f^{r-1}\), with control \(f\). The required scalar is
\[
 (1+C)f+\Lambda e+T_{r-1},
\]
where \(T_j\) is the sum of the last \(j\) queue taps. Thus, with \(b_e=R/M-2\), the differences between samples at \(r,s\in[1,M/2-1]\) prescribe
\[
 S_{\rm fine}(H)\cdot(r\mathbin{\oplus}s)
   =T_{r-1}+T_{s-1}+Q_0(b_e,r)+Q_0(b_e,s).
\]
These residues are all the nonzero vectors in the fine-coordinate cube. They span that cube affinely because its dimension is at least two: each unit difference is the XOR of a different unit and the sum of the two units. The system either is inconsistent or fixes one vector \(s_{\rm late}\). Its differences do not involve \(e\) or \(f\).

## Consequence on an aligned no-collapse span

For an affine sign with a next supported weight \(R\), every even plateau boundary is a phase flip. Suppose an aligned plateau-index bin is contained in a span where the actual incoming images retain rank at least three through all such doubles. On its even face the last-sample test prescribes an affine value for \(q(H)\), and the fine affine slope vector takes values in the fixed two-point set above. Write the low bin address as \(v\). The pure low quadratic part of \(q\) is then supported on pairs involving \(v_0\), and the mixed slopes on every other low axis are fixed. The affine \(S_{\rm fine}\) has image dimension at most one on \(v_0=0\), with its direction in the span of \(s_{\rm early}+s_{\rm late}\). Its origin is one of the two vectors. Thus its entire low-bin variation is described by at most one affine bit and parity. The single remaining top residue slope is itself one affine bit. This is a constant number of varying residue-profile channels even at variable \(w\).

This is a necessary guard. It does not by itself evaluate the four-route words inside the possibly exponential strict plateau between doubles. In particular the argument applies to a true-double subproduct that actually retains rank three, not merely to the ranks of two adjacent aligned packets separately. The guard and its consequences are proved in text.
