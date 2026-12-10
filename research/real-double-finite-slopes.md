# A finite residue-slope guard at a long-medium real double

Use the canonical ordered independent-overwrite core with one control bit and \(w<M<2w\), where \(M\) is a power of two. Write \(\Delta=M-w\), so \(0<\Delta<M/2\). The appended bit at each raw step is \(J(t)+Cc'+\lambda\cdot y'\) and \(\Lambda=\sum_i\lambda_i\). Consider a real doubled run of sign \(f\), of length \(2M\), just after a full aligned \(M\)-run of sign \(e=1-f\). Suppose its first half and the preceding run are the last two runs of the older \(R\)-plateau of index \(H\), so its first raw step is \(t_0=R(H+1)-M\). In that plateau use the decomposition
\[
 J(RH+Mb+r)=q(H)+L(H)\cdot b+S(H)\cdot r+Q_0(b,r).
\]
The run offset \(b\) and residue \(r\) are binary fields, and \(Q_0\) is fixed.

If this double retains rank at least three on the preceding run's image, then
\[
 J(t_0+w)=(1+\Lambda)f+Ce,\qquad
 S(H)\in \mathcal S_{\rm early}\cup\mathcal S_{\rm late},
\]
where each of the two fixed sets contains at most two entire residue-slope vectors. Thus rank three pins an affine target for \(q(H)\) and confines \(S(H)\) to at most four explicitly computable vectors. In the requested narrow range \(\Delta\le M/4\), a simpler formulation gives at most two vectors on the bottom \(\log_2 M-2\) fine slopes alone.

## Actual source and destination routes

A failure at sign \(f\) with old control \(f\) is the same raw transition as one step from the virtual uniform state \((e,f^w)\) at that slot. Call this a trial beginning at slot \(\tau\). An opposite-control input already uniform in \(f\) also begins such a trial at slot zero. An opposite-control failure locks into control \(e\) and the same final raw state \(L\), whose upper queue is \(e^{w-1}\).

Unless the initial state is \((f,f^w)\), any matching-control input fails at an original head with \(\tau\le w-1\). Any such early trial, if it survives the whole double, has only emitted \(f\) before slot \(w\): those emitted heads are tested by slot \(2w-1<2M\). It is therefore at \((e,f^w)\) at layer \(w\), and all such surviving trials have the same endpoint \(E\). The unique exceptional initial state \((f,f^w)\) contributes at most one more endpoint \(D\), whether it stays active or fails later. This exhausts the double's image and gives rank at most three. Rank three requires the actual presence of both a surviving early trial and the exceptional initial state.

The emission from the trial at layer \(w\) reaches the head at slot \(2w<2M\). It is \(f\) and its upper state is \((e,f^{w-1})\). Thus \(J(t_0+w)=(1+\Lambda)f+Ce\). The physical sample is at local old-plateau offset \(R-\Delta\). In particular the affine target for \(q(H)\) need not use the final raw slot when \(\Delta>1\).

For the preceding \(M\)-run, use the raw four-route cover for \(w<M<2w\). In the sign-\(e\) run its lock \(L_{\rm pre}\) ends with control \(f\) and queue \(f^{w-1}a\), for a single decoration bit \(a\). Every late retry \(K_{\rm pre}\) ends with control \(f\) and head \(e\), since it starts after slot \(\Delta\) and has fewer than \(w\) shifts left. The matching-control exception \(D_{\rm pre}\), if present as a separate route, ends with control \(e\). The early route \(E_{\rm pre}\) follows the virtual state \((f,e^w)\) at layer \(\Delta\). Its output queue is exactly the \(w\) bits emitted in physical slots \(\Delta,\ldots,M-1\) of the preceding run. This cover is valid on any subset of inputs to that run and does not require that each of its route names be attained.

## Two explicit slope alternatives

Choose an actual surviving early trial in the double, starting at \(\tau\le w-1\).

If \(\tau\le M/2\), all its emissions at slots \(M/2,\ldots,M-1\) are tested before the double ends. They are \(f\) and the trial is still uniform there, because all its earlier emissions from \(\tau\) onward are tested and equal \(f\). Hence the old final run's scalar clock is constant on its upper half. Write \(b_f=R/M-1\). Comparing residue \(M/2\) with \(M/2+2^j\) prescribes
\[
 S_j=Q_0(b_f,M/2)+Q_0(b_f,M/2+2^j),\qquad 0\le j<\log_2M-1 .
\]
The last residue coordinate is free in this necessary test. Include its two possibilities in \(\mathcal S_{\rm early}\).

If \(\tau>M/2\), the trial must start from a nonuniform matching-control input into the double. \(K_{\rm pre}\) has the wrong head immediately and can only start at zero. \(D_{\rm pre}\) has the opposite control and either locks or starts at zero. Thus the source is \(E_{\rm pre}\) or \(L_{\rm pre}\). The latter is impossible: a nonuniform \(L_{\rm pre}\) would force the exceptional uniform input \((f,f^w)\) to come from \(E_{\rm pre}\). But \(L_{\rm pre}\) and this uniform output would have the same upper state and the same canonical decoration at the same address. Hence \(E_{\rm pre}\) supplies the late trial and has at least \(M/2\) leading \(f\)'s.

Consequently the slots \(\Delta\le r<\Delta+M/2\) of the preceding run emit \(f\) from \(E_{\rm pre}\). This path starts uniform in \(e\) at layer \(\Delta\) and stays active, since there are exactly \(w\) original heads left. At residue \(r\) its required upper queue is \(e^{w-1-(r-\Delta)}f^{r-\Delta}\), with control \(f\). The required scalar sample is
\[
 (1+C)f+\Lambda e+T_{r-\Delta},
\]
where \(T_j\) sums the last \(j\) queue taps. Sample differences eliminate the phase-dependent part. In the narrow range \(\Delta\le M/4\), all residues of the aligned quarter \([M/4,M/2)\) are among these samples. Compare its first residue with its unit deviations to pin the bottom \(\log_2 M-2\) slopes to one vector independent of the phase. For any \(\Delta<M/2\) an aligned quarter also exists in the sample interval.

For the stronger full-vector conclusion, the whole interval \([\Delta,\Delta+M/2)\) projects bijectively to the bottom \(\log_2 M-1\) residues modulo \(M/2\). Fix a value for the top residue slope. Subtract the sample with projected residue zero from those with projected unit residues to determine every remaining slope. Check all the other differences in the sample interval, discarding an inconsistent assignment. This gives at most two full vectors \(\mathcal S_{\rm late}\). Both slope sets are fixed by the local quadratic and taps, independent of the phase and high index.

The late case is possible for actual canonical raw updates. For an example with arbitrary clock offsets, let \(M\ge16\), \(\Delta\le M/4\), \(e=0,f=1\), \(C=1\), and \(\lambda=0\). In the preceding run take scalar zero except at slot \(M-2\), where it is one. Then \(L_{\rm pre}\) is uniform \(f\), and \(E_{\rm pre}\) has first wrong original head at \(\tau=w-2>M/2\). During the double take scalar zero before \(\tau\), then one except at slot \(2M-w\), the first emission whose head will be untested at the end. Old \(K_{\rm pre}\) locks, and \(E_{\rm pre}\) starts the surviving trial at \(\tau\) and ends with head zero. The exceptional uniform matching input first fails at \(\tau+w=2w-2>2M-w\), then resets and ends uniformly in \(f\) with the opposite control. These three endpoints differ. The early half-run condition fails. This example concerns the raw route dichotomy with arbitrary offsets, without asserting that its offset word is quadratic.

## Consequence for a rank-preserving macro gap

For an affine sign with least supported weight \(M\) and second weight \(R\), every even plateau boundary is a real double. Consider an aligned reference bin of these even boundaries on which three actual trajectories survive all their doubles, including the preceding run. The scalar sample at old local offset \(R-\Delta\) gives \(q(H)\) as a prescribed affine function on the bin. The image of the affine map \(S(H)\) is contained in the fixed four-element set. Its affine dimension is therefore at most two. A high origin of \(S\) has at most four possible vectors, and the dimension bound applies to its low variation. Odd neighboring plateaus differ by one fixed raw high index bit. Bounded neighboring bin shifts have fixed relative slopes once their carries are split. The guard thus gives constant-dimensional reconstructed residue labels throughout a bounded collection of touched bins.

The guard uses the rank of the actual doubled-run product on preceding outputs. Ranks of two separate aligned packets do not imply it. It leaves the coarse-run mixed coefficient vector \(L(H)\) unconstrained; a strict-interior rank-three reconstruction is needed to control that vector before building a finite affine macro alphabet.
