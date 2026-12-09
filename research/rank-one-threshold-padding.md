# Exact-threshold padding for binary rank-one rigidity

For a binary matrix \(A\), let \(R_1(A)\) be its Hamming distance from the matrices of rank at most one over \(\mathbb F_2\). There is a deterministic polynomial-time map from a square instance \((A,d)\), with \(A\) of order \(m\) and \(0\le d\le m^2\), to a binary matrix \(C\) of order \(8\le N<40m+8192\), where \(N\) is a power of two, such that
\[
R_1(C)=\left\lfloor\frac{N(N-1)}4\right\rfloor+R_1(A)-d.
\]
The same construction realizes any integer target \(D\) between \(M^2\) and \((N-M)^2/2\), with the intermediate order \(M\) specified below. The gap is additive with coefficient one.

Consequently, for binary matrices of power-of-two order \(N\ge8\), the decision problem \(R_1(C)>\lfloor N(N-1)/4\rfloor\) is coNP-complete under deterministic many-one reductions. The source NP-hardness is [Dan, Hansen, Jiang, Wang and Zhou, MFCS 2018, Theorem 7](https://doi.org/10.4230/LIPIcs.MFCS.2018.41). That theorem establishes ordinary polynomial-time hardness of binary rank-one approximation with a given error threshold. Rectangular instances can be made square by adding all-zero rows or columns.

## Signed scores

Every binary matrix of rank at most one is the indicator of a rectangle \(S\times T\), with an empty rectangle representing the zero matrix. Indeed a nonzero column spans all columns, whose scalar coefficients in \(\mathbb F_2\) are bits. Conversely all columns of a rectangle indicator are multiples of its row-selection vector.

Write \(W(A)\) for the number of ones and \(\sigma(A)\) for the maximum rectangle sum of the signed matrix \(2A-\mathbf1\), including empty rectangles. For a specific rectangle the Hamming distance is \(W(A)+|S||T|-2|A^{-1}(1)\cap(S\times T)|\). Thus \(R_1(A)=W(A)-\sigma(A)\). Adding zero rows or columns preserves both \(W\) and \(\sigma\).

For a binary block diagonal matrix with blocks \(A_1,A_2\), off-diagonal entries are all negative in the signed matrix. Let a chosen rectangle have \(r_1,r_2\) rows and \(c_1,c_2\) columns in the respective blocks, and diagonal contributions \(z_1,z_2\). Its score is \(z_1+z_2-r_1c_2-r_2c_1\). If \(r_1\le r_2\), then \(z_1\le r_1c_1\le r_2c_1\), so its score is at most \(z_2\). If \(r_2\le r_1\), the symmetric argument bounds it by \(z_1\). A rectangle contained in either block attains that block's score, yielding
\[
\sigma(\operatorname{diag}(A_1,A_2))=\max(\sigma(A_1),\sigma(A_2)).
\]

## The anchor

Set \(L=4m+1024\) and \(M=m+L\). Use the signed matrix
\[
\begin{pmatrix}
2A-\mathbf1 & \mathbf1_m s^{\mathsf T}\\
s\mathbf1_m^{\mathsf T} & J_L
\end{pmatrix},
\]
where \(J_L\) is all positive and \(s\in\{-1,1\}^L\) has equally many positive and negative entries. Let \(B\) be its binary version.

If a rectangle selects at most \(m\) anchor rows and at most \(m\) anchor columns, its score is at most \(4m^2<L^2\). The full anchor on its own scores \(L^2\). Thus an optimum uses more than \(m\) anchor rows or more than \(m\) anchor columns. In the row case each omitted anchor column has strictly positive contribution, since its anchor entries contribute more than \(m\) and its original entries can lose at most \(m\). All anchor columns must occur. Each omitted anchor row then has positive contribution by the same argument. The column case is symmetric.

With the whole anchor selected, both border sums vanish by balance, independently of which original rows and columns occur. Hence
\[
\sigma(B)=L^2+\sigma(A),\qquad
W(B)=L^2+Lm+W(A),\qquad R_1(B)=Lm+R_1(A).
\]

## Calibrating the threshold

Take the least power of two \(N\ge4M\), put \(p=N-M\), and let \(D\) be an integer with
\[
M^2\le D\le p^2/2.
\]
The displayed fixed threshold belongs to this interval. Since \(N\) is divisible by four, it is exactly \(N(N-1)/4\). Since \(N\ge4M\), it is at least \(M(4M-1)\ge M^2\). Since \(p\ge3N/4\), one has \(p^2/2\ge9N^2/32>N^2/4\).

Use the upper-left \(p\times p\) submatrix of the order-\(N\) Sylvester Hadamard matrix \(H\), and multiply it by \(-1\) if necessary to make at least half its signs positive. The binary version \(P_0\) has at least \(p^2/2\) ones. For any two selected subsets of rows and columns let \(u,v\) be their indicator vectors extended by zeros to length \(N\). Then
\[
|u^{\mathsf T}Hv|\le\sqrt{N}\|u\|_2\|v\|_2\le N^{3/2}
\]
by \(H^{\mathsf T}H=NI\). The global sign choice does not change the bound. Therefore \(\sigma(P_0)\le N^{3/2}\).

Turn any excess ones in \(P_0\) into zeros to obtain \(P\) with exactly \(D-Lm-d\) ones. This target lies in \([0,p^2/2]\) since \(Lm+d\le M^2\). Turning ones to zeros can only decrease signed rectangle scores. Since \(m\le L/4\) and \(N<8M\le10L\), one has \(N^3<1000L^3<L^4\). Thus \(\sigma(P)\le N^{3/2}<L^2\le\sigma(B)\). In the output \(C=\operatorname{diag}(B,P)\), the best signed rectangle has score \(\sigma(B)\). This proves
\[
R_1(C)=R_1(B)+W(P)=D+R_1(A)-d.
\]

The construction writes \(O(m^2+1)\) entries. For each Hadamard cell the sign is the parity of the bitwise inner product of its two addresses, giving deterministic time \(O(N^2\log N)\) by direct generation. To check that the output is near the rank-one class, two Boolean selection vectors form a polynomial-size certificate checked by counting the disagreements.

## Scope of the verification

[The exported theorem](RankOneLinearPadding.lean#L102) constructs the power-of-two instance and checks the displayed exact equality in the Boolean outer-product representation. [The core proof](RankOnePaddingCore.lean) checks the distance and signed block identities. [The Hadamard proof](RankOneHadamard.lean) checks Walsh orthogonality, the rectangle bound and the existence of the pad with its specified number of ones. The finite numerical inequalities and the dimension change are included in the exported theorem. The finite-field rank-one characterization, deterministic runtime analysis and application of the source NP-hardness theorem are given in this note.

From the pinned Lean environment, build `RankOnePaddingCore`, `RankOneHadamard` and `RankOneLinearPadding` in that order, putting their oleans on `LEAN_PATH`. Run [AuditRankOneLinearPadding.lean](AuditRankOneLinearPadding.lean) with that path to reproduce [the axiom output](rank-one-linear-padding-audit.log).

## Relation to the existing task

The [RIGID-TOP MEMBERSHIP record](https://opengoat.com/c/pnp/t/0f52e4f576e730122392435816a8b3a2da17b7a65b8e7237ec3dcb8c0d56003c.json) specifies \(r+1\le N\), \(2r4^t\le N\), and the threshold
\[
D=\min\left(\left\lfloor\frac{N(N-r)}4\right\rfloor,
\left\lfloor\frac{Nt(N-r)}{2(r+1)}\right\rfloor\right).
\]
Putting \(r=t=1\) is admissible for \(N\ge8\) and makes both terms equal to the fixed threshold above.

That record already reports exact-threshold hardness using a fourth-power dimension blow-up, and the [RIGID-R1-PAD draft record](https://opengoat.com/c/pnp/t/dee5c960db93f5e9e059cb14c4a8a26f17f7d1af0768c26e8b51c32e884a1b45.json) describes an anchored construction of quadratic output order. Here the balanced anchor and the truncated Hadamard block give linear output order and calibrate a whole interval of target thresholds. The records also give the support-rounding observation over other finite fields. For a binary input, replacing every nonzero coordinate of each factor of a field rank-one outer product by one preserves its support and improves or preserves agreement with the binary matrix. The same reduction therefore applies over any fixed finite field.

On binary truth tables, polynomial-time exact membership at this admissible rank-one specialization would imply \(P=NP\). A natural proof may use a large constructive subproperty. The reduction establishes no hardness for locating such a subproperty and no usefulness statement against a circuit class.

## Higher target ranks

[Exact padding at higher rank](exact-rigidity-padding.md) sends binary rank-one instances to the full project threshold at rank \(r\) using one binary output that works over every field. A second construction preserves an arbitrary input rank over the binary field. The finite rank, sampling and support-dimension lemmas are covered by [the higher-rank audit](exact-rigidity-padding-audit.log).
