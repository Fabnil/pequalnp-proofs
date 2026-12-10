# Medium clock runs can sustain exponentially many renewals

For the active fresh-low overwrite case with \(\beta=0\), there is a joint-degree-two example in which two adjacent inverse thresholds stay distinct throughout an exponential number of aligned halves. One renews once per half, while the other never renews or absorbs. This concerns the medium clock-run scale and excludes bounding the number of renewals or waiting for the two closest distinct payloads to synchronize.

Take \(K=2^k\ge4\), register length \(s=K-1\), and \(W=2^s\). Write \(B(t)\) for clock bit \(k\), so every aligned \(K\)-half has one value of \(B\) and adjacent halves have opposite \(B\). With \(x_0,x_1\) the two lowest clock bits, set
\[
 \eta(t)=x_0(1+x_1),\qquad \tau(t)=1+B(t)+\eta(t).
\]
The forward state is \((c,w,a)\), ordered from the control bit \(c\) through the \(s\)-bit register \(w\) to the old fresh bit \(a\). With \(b\) the first bit of \(w\), an active update \(b=B(t)\) keeps \(c\) and shifts \(w\) left, appending \(a\). An inactive update writes \(c'=1-B(t)\) and \(w'=c(2^s-1)\). Finally \(a'=\tau(t)\). These are the active overwrite maps. The selector \(1+b+B(t)\) is affine, and toggling between the two updates mixes only affine expressions by this selector, so every output is joint-quadratic. [Active overwrite structure](active-fresh-low-structure.md)

For a nonendpoint lower threshold and fixed \(B\) write \(D\) for its distance to the \(B\)-endpoint. The inverse update is rounded halving
\[
 D'=\left\lfloor\frac{D+\mathbf 1[a=B]}2\right\rfloor .
\]
Reaching zero with \(c\ne B\) gives the shared threshold; the next step renews to \(c=B\) and distance \(W/2\). With \(c=B\) the same hit absorbs globally. [Exact inverse](beta-zero-long-short.md)

Within an aligned half in backward order, let \(r=0,\ldots,K-1\) be the step offset from its high end. In the first \(s\) slots the lagged fresh bit uses the low ordinary address \(K-2-r\), so the match indicator is one exactly when \(r\equiv1\pmod4\). Define
\[
 E=\sum_{\substack{0\le r<s\\r\equiv1\pmod4}}2^r,\qquad T=W-E .
\]
The bit \(s-2\) belongs to \(E\) and bit \(s-1\) does not, so \(W/4\le E<W/2\). The last slot matches: the preceding forward half has opposite \(B\), and its largest low address has \(\eta=0\). The same can be arranged at the supplied first forward letter.

Start the inverse query with \(c\) opposite the first backward \(B\), and the two adjacent lower distances \(T-1,T\). Neither can hit before step \(s\), since the starting distances are at least \(W/2\). After exactly \(s\) steps the two distances are respectively zero and one, by the rounded formula \(D_s=\lfloor(D_0+E)/W\rfloor\).

The lower branch at zero enters the shared threshold. The last slot renews it with \(c=B\) and distance \(W/2\). The next half flips \(B\), so this branch again has opposite control and midpoint distance, less than \(T\). It therefore renews in every half.

The other branch keeps distance one through the matching last slot. On the next half its distance from the opposite endpoint is \(W-1\), hence \(\lfloor(W-1+E)/W\rfloor=1\) after warming up. It keeps distance one in the last slot again. It never touches either endpoint and keeps its initial control. This proves persistent separation. With an unrestricted number of high clock bits there are exponentially many halves, even though the half transitions themselves have a simple periodic description.
