# A rank-three ambiguity family at the smallest strict deficit

Let \(M\ge2\) be a power of two, \(n=2M-1\) and \(w=n+1=2M\). Use zero feedback taps, including the control tap, on a packet of signs \(0^M1^{2M}0^M\). Write a low packet address in bits \(r,u_k,u_{k+1}\) with \(k=\log_2 M\) and \(r\) the lowest \(k\) bits. For any linear form \(g\) on these bits, write \(s=g(\mathbf1)\) and use the raw feedback
\[
 J(u)=q+g(r)+s u_k+u_{k+1}.
\]
For **each** \(g\) and **both** values of the uniform scalar \(q\), the complete packet has rank three. Consequently its rank alone cannot give a guarded-opposite-low condition with bounded residue profile on an affine exceptional set.

## Three attained endpoints for each colour

Use the shortened queue after the first raw letter. Its appends at physical slot \(t\) use the preceding raw feedback \(J(t-1)\). The central sign-one run starts at raw slot \(M\). Let
\[
 d=J(M-1)=J(M)=q+s
\]
be both the first tested append of its old uniform control-one path and the entering tail head of the early surviving retry below.

Three inputs suffice for the lower bound.

- A control-zero input with all raw queue bits zero stays active for the initial \(M\) zero heads and fails at the first central one head. It stays locked with control zero and shortened queue zero until the final zero run. That run stays active and ends with control zero. Call this route \(A\).
- A control-one input with all raw queue bits zero also consumes its initial \(M\) zero heads. At the first central letter it has head zero, changes control to zero and writes the uniform shortened queue \(1^n\). Exactly \(n\) central steps then remain. It reaches the final zero run with queue \((J(M),\ldots,J(3M-2))\) and control zero. Call this \(E\).
- A control-one input whose initial head is one fails throughout the first zero run, entering the central run with control one and queue \(1^n\). Exactly its first append, \(J(M-1)=d\), is tested after its \(n\) original heads. Call this route \(D\).

If \(d=1\), route \(D\) stays active through the central run, ending it with the same shortened queue as \(E\), but control one. In the final zero run \(D\) immediately locks with control one and head one. Route \(E\) changes to control one at the first zero letter and ends with head zero, since only \(M-1<n\) shifts follow its uniform reset. Route \(A\) ends with control zero. The three endpoints are distinct.

If \(d=0\), route \(D\) fails on the last central letter, writes control zero and queue \(1^n\), and changes to control one on the first zero tail letter. Its remaining \(M-1\) shifts leave \(M\) old zeros followed by the tail emissions; the first such emission is \(J(3M)=1\).

The first \(M\) tail heads of \(E\) equal \(g(r)\). If \(g=0\), route \(E\) stays active in the tail with control zero, and its final head is one from the central second half's emissions, while route \(A\) ends with head zero. If \(g\ne0\), the first one in these \(M\) heads occurs at index \(j\ge1\). Route \(E\) changes to control one at that slot, ending with at least \(M+j\) old zero heads from its reset. In particular its shortened bit at index \(M\) is zero, while route \(D\)'s bit at index \(M\) is one. Route \(A\) has control zero, and again the endpoints are distinct.

Both colours have rank at least three, so the [opposite-low central bound](width-thirty-two-central-double.md#a-central-double-run-at-any-shortened-length-below-2m) precludes either from having rank four. Hence both ranks are exactly three.

## Why a one-row pinning guard cannot leave a bounded profile

Allow the \(k\) coefficients of \(g\) to be independent high clock bits and choose \(q=z_0z_1\) from two further independent high bits. The resulting raw polynomial is jointly quadratic. The full affine profile contains the \(k\) independent coefficients. For every fixed coefficient vector of \(g\), and every affine \(P\) in the high bits, \(q+P\) remains a nonzero quadratic on the two-bit fibre. Thus a guard of the form \(\operatorname{rank}\ge3\Rightarrow(q=P\lor X)\) must include in \(X\) at least one point from every coefficient-vector fibre. In particular a single affine \(X\) must retain \(k\) fine-slope dimensions. A bounded union of affine sets of bounded projected rank cannot cover those \(2^k\) coefficient vectors either.

This limits reductions from the rank of an individual aligned central packet. It leaves open using injectivity over adjacent packets, or exploiting the structure of the three-point images on this ambiguous family.

The [raw replay](replay-ambiguity.cpp) checks the three specified witnesses for all slope and scalar values at \(M=2,4,8,16\). [Replay output](ambiguity-replay.log)
