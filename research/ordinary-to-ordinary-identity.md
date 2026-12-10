# Mandatory flip guards through affine-local carrier excursions

Use the canonical width-32 independent-overwrite decoder with raw register length four, sign \(B(RH+u)=E(H)+u_1\), and feedback \(J(t)+C c'+\sum_i\lambda_i y'_i\). Here \(R\ge32\) is a power of two and \(E(H)\) has its least significant bit supported, so a phase run lasts one or two \(R\)-plateaus. Assume the pure low part of \(J\) is affine. Start an interval at a boundary with the three canonical states and end after a full ordinary plateau, one whose image contains no all-active ideal. Except for \(C=1,\lambda=(0,1,1)\), every genuine phase flip in an injective transport of the three states satisfies the local guard \(a=f\) of the [canonical bridge calculation](canonical-tracks-with-mixed-slopes.md). The guard remains necessary when entire carrier excursions are skipped.

Write \(F_i\) for the canonical fixed-control \(i\) track and \(T\) for the boundary-toggling track. These are ordered \(F_0<T<F_1\) at any full plateau end. The only other possible plateau outputs are ideal queues \(I_k\) with control \(k\). A strict plateau of phase \(e\) has ideal queue \((e,e,f,f)\) at its terminal boundary, where \(f=1-e\). An initially ideal queue with any affine-local discrepancy fails early enough to join a canonical track before the end: if its four initial discrepancy samples vanish but its coarse slope is nonzero, its first wrong emission has residue zero at a unit coarse index and occurs by slot \(R/2\). Otherwise its first mismatch occurs in the first four slots. The raw delay is four, and a following singleton boundary suffices for coalescence. This is the [symbolic plateau calculation](symbolic-plateau-carrier.md). In particular each existing ideal has feedback exactly the prescribed four-periodic template on that plateau.

At a phase flip \(e\to f\), an old ideal \(I_e\) immediately has the wrong head and retires to fixed \(F_e\), whereas an old \(I_f\) retires to \(T\) by the first slot of the following singleton. During a constant phase, already-normal tracks retain their roles. If an ideal loses its template while the phase stays fixed, it joins one of the two possible normal tracks for that control. When \(C=0\) ideals of both controls see the same first discrepancy.

## A bad guard at an ordinary source

Write \(\Lambda=\lambda_1+\lambda_2+\lambda_3\), over \(\mathbb F_2\). At the flip \(e\to f\) the canonical fixed-\(f\) track enters with shortened queue \((f,a,b)\), and the normal toggle with \((f,f,d)\) and control \(e\). Fixed \(F_e\) stays fixed. If \(a\ne f\), fixed \(F_f\) fails in the second slot and joins \(T\) after the next singleton sign changes. The old normal toggle stays \(T\) or goes to \(F_e\), unless its four raw bits are \((f,f,e,e)\) and it retains the new ideal \(I_e\). Thus the only three-way survival is \(\{F_e,T,I_e\}\) in phase \(f\). Any ordinary plateau in the same phase makes that ideal fail and merge with an occupied track.

Suppose the ideal survives to the next actual phase flip. The preceding plateau's four residue feedback values are prescribed by the phase-\(f\) ideal with control \(e\). Substituting its values in the local formulas gives, at the next flip \(f\to e\),
\[
 a'=f+\lambda_3,\qquad d'=e+C+\lambda_2+\lambda_3,\qquad h'=e+C+\Lambda.
\]
The first bit is the guard of fixed \(F_e\). The last two are the third and fourth raw heads of the normal toggle, with the formula for \(h'\) needed only when \(d'=f\). The old ideal retires into \(T\). To avoid merging with it, fixed \(F_e\) needs \(a'=e\), and the normal toggle needs \(d'=h'=f\), since otherwise the second, third or fourth slot sends one of them to \(T\). Thus \(\lambda_3=1,\lambda_1=0,C+\lambda_2+\lambda_3=1\). The only possibilities are the excluded \(C=1,\lambda=(0,1,1)\) and \(C=0,\lambda=(0,0,1)\).

In the latter case the other two heads of fixed \(F_e\), after its initial \(e,e\), are \(b'=e+\lambda_2+\lambda_3=f\) and \(h''=e+\Lambda=f\). Thus the three surviving roles at the next plateau are \(I_e,T,I_f\). Both ideals share their first discrepancy, so an ordinary exit merges one of them into \(T\) regardless of the failure sign. If both survive another phase flip, they retire to \(F_e,T\), and the old normal toggle either joins one or promotes to \(I_e\). Any surviving triple therefore returns to \(\{F_e,T,I_e\}\) in phase \(f\). This two-step pattern either merges earlier or merges at the first ordinary exit. Even an arbitrarily long skipped excursion cannot repair the bad original guard.

## A bad guard at a source containing an ideal

When the source plateau supports ideal control \(k\), its strict feedback template gives
\[
 a=e+\lambda_3+C(k+f),\qquad
 d=f+C(k+e)+\lambda_2+\lambda_3 .
\]
When \(d=e\), the fourth head of the old normal toggle is \(h=f+C(k+e)+\Lambda\). These follow by substituting the ideal feedback at the preceding plateau's residues one, two and three into the inactive overwrite and the following shift. Fixed \(F_e\), fixed \(F_f\), and any old ideal all go to \(F_e\) or \(T\) under a bad guard: fixed \(F_f\) fails in the second slot, and the ideals retire as already described. The normal toggle supplies a third point only if it promotes the new ideal \(I_e\), requiring \(d=h=e\). Substituting \(a=e\) gives \(\lambda_1=0,C+\lambda_2=1\).

For \(C=0\) the bad guard also forces \(\lambda_3=0\), leaving only \(\lambda=(0,1,0)\). For \(C=1\) the possibilities are \(\lambda=(0,0,0),(0,0,1)\). Any surviving three-point image is again \(\{F_e,T,I_e\}\). For the first two cases, \(\lambda_3=0\) makes \(a'=f\) wrong at the next \(f\to e\) flip, so fixed \(F_e\) merges with the retiring ideal. In the remaining case \(C+\lambda_2+\lambda_3=0\), so \(d'=e\) makes the normal toggle merge with that ideal. An earlier ordinary exit also gives a merger.

These cases bound the image of the full role set at an ideal-supporting source, so they apply to any set of three trajectories arriving there. If a plateau does not support an ideal, its full image is the three canonical states and the ordinary-source argument applies. Once any two trajectories merge they cannot split later. This proves the necessary guard at every flip of the stated interval. Since \(E\)'s lowest bit is present, the requirement applies to every even source address in the interval, even when the address belongs to a skipped carrier.

The proof is textual. An independent [finite-state replay](check-mandatory-flip.py) inspects rank-three transports through arbitrary plateau sequences at slot length 32, subject to the required even-boundary flips. It finds a restoration at the exceptional taps only. [Replay output](mandatory-flip-replay.log) · [Checked restoration example](isolated-carrier-identity.md)
