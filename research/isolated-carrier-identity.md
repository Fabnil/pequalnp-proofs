# One isolated affine exception can restore all three ordinals

Use the same canonical width-32 core and choose \(R=32\), \(C=1\), \(\lambda=(0,1,1)\), and \(B(t)=H_0+u_1\) at \(t=32H+u\). Write \(u=4v+x\) using two residue bits in \(x\), and choose the feedback clock
\[
J(H,u)=H_0+(1+H_1)x_0+H_0x_1+(1+H_0)v_0+(1+H_0+H_1)v_1.
\]
This is jointly quadratic and has affine pure local clock. For \(H=0,1,2\), the coarse slopes in \(v\) are respectively masks \(3,0,1\). Thus the middle plateau alone is a flagged exception.

[Lean](IsolatedCarrierIdentity.lean) checks that the three plateau images in order are \(\{1,12,24\}\), \(\{1,12,19,30\}\), and \(\{1,15,27\}\). Both boundaries are genuine doubles. The first image is the ordinary three-track image. Its fixed-control-one point is \(24=(1,1,0,0,0)\), so the early boundary check has \(a=0\ne f=1\). In the compiler with a purely quadratic local term, that check guarantees a nonidentity canonical bridge.

Here the exceptional middle plateau is allowed a fourth state. The joint action of the middle and right plateaus maps \(1,12,24\) to \(1,15,27\), respectively. The canonical-to-canonical ordinal bridge is therefore identity despite the early double's guard. This prevents applying the mandatory-even pinning argument directly after deleting the flagged plateaus. The finite table identities are checked in Lean; the affine realization of their three clock labels is the displayed formula. [Axiom audit](isolated-carrier-identity-audit.log)
