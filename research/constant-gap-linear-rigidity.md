# Constant-relative gap at the exact linear-rank rigidity threshold

Fix a finite field \(F=\mathbb F_q\) of characteristic \(p\), an integer \(t_0\ge1\), and a sufficiently small fixed positive rational \(\alpha\). On binary square matrices of power-of-two order \(N\) and rank threshold \(r=\lfloor\alpha N\rfloor\), for either exact Desk rounding \(D\) and each fixed \(1\le t\le t_0\), there is a constant \(\epsilon>0\) such that distinguishing
\[
R_r(C)\le D \qquad\text{from}\qquad R_r(C)>(1+\epsilon)D
\]
is coNP-hard by a deterministic polynomial-time map that takes satisfiable instances to the near side and unsatisfiable instances to the far side. The same map gives a gap of order \(N\) beyond \(D\). On orders divisible by both the tile size and the denominator of \(\alpha\), one can prescribe the exact ratio \(r/N=\alpha\). [Desk thresholds and incidence parameters](linear-rank-binary-exact-padding.md) · [Exact rank fraction](exact-rank-binary-anchor.md)

## A binary generator for an odd-characteristic distance gap

For a full-column-rank matrix \(A\in\mathbb F_p^{n\times d}\), set \(\mu(A)=\min_{x\ne0}\operatorname{wt}(Ax)\). Austrin and Khot prove deterministic gap hardness for minimum distance over every fixed finite field, including on codes of relative distance bounded below by a positive constant. In their gap problem let \(h\) be the yes threshold and \(1+\gamma\) the hardness factor. Take a positive rational \(\gamma\le 1/2\) within the two guarantees of the theorem. On codes of relative distance at least \(\gamma\), thresholds \(h<\gamma n/2\) are automatic no instances. Thresholds \(h\ge n\) are automatic yes instances. On the remaining instances the two promises \(\mu(A)\le h\) and \(\mu(A)\ge(1+\gamma)h\) differ by at least \((\gamma^2/2)n\). The input generator can be turned into a full-column-rank matrix by choosing a basis. [Austrin and Khot, Theorem 1.1](https://arxiv.org/pdf/1010.1481#page=2)

We convert the generator over the prime field to a binary one. Fix the relative distance \(\delta>0\) of the every-rank binary anchor for characteristic \(p\). Choose an order \(H=\Theta_p(n)\) with \(H\ge C_p d\) and \(\delta H>n\). Select \(d\) independent columns of a binary anchor of order \(H\) and exact rank \(d\). This gives a binary matrix \(E\in\{0,1\}^{H\times d}\) whose nonzero input vectors have image weight at least \(\delta H\). [Every-rank anchor](exact-rank-binary-anchor.md).

Replace each input variable \(x_j\) by \(p-1\) copies \(x_{j,1},\ldots,x_{j,p-1}\) and one variable \(u_j\). In the original rows, a coefficient \(a\in\{0,\ldots,p-1\}\) is replaced by a one on each of the first \(a\) copies and a zero on every other copy. For each fixed \(h'\in\{1,\ldots,p-1\}\), append the rows computing
\[
E\,(x_{1,h'}+u_1,\ldots,x_{d,h'}+u_d)^{\mathsf T} .
\]
These rows are binary. Within one group the support pairs \(\{x_{j,h'},u_j\}\) are disjoint as \(j\) varies. If any guard vector is nonzero, the appended part has weight at least \(\delta H>n\). Otherwise all copies for variable \(j\) equal \(-u_j\), all appended rows vanish, and the first \(n\) outputs equal \(Ax\). A consistent vector is nonzero exactly when \(x\ne0\). As \(\mu(A)\le n\), the new binary generator \(\widetilde A\) has exactly the same minimum distance. It is injective and has \(n+(p-1)H=O_p(n)\) rows, so the distance gap is still linear in its block length. For the approximation field \(F\), the minimum distance of this prime-field matrix is unchanged. Expand any extension-field input in a prime-field basis. Its support of outputs contains the support of each prime-field component, and at least one component of a nonzero input is nonzero.

## Rectangular replication preserves the distance gap

Write \(B\) for that binary generator after conversion, of dimensions \(n\times d\) with \(1\le d\le n\), relabelling the dimensions. The source promises now have the form \(\mu(B)\le h\) versus \(\mu(B)>h+\lambda n\), for a constant \(\lambda>0\). Its rank-deficit-one rigidity is
\[
R_{d-1}(B)=\mu(B).
\]
Indeed a rank-at-most-\(d-1\) prediction kills a nonzero vector \(x\), so it changes at least one entry in each row where \((Bx)_i\ne0\). Conversely, for a nonzero \(x\), fix a column where \(x\) is nonzero and use one change in that column per violated row to kill \(x\).

Repeat every row of \(B\) exactly \(d\) times without increasing its column count. The resulting rectangle has \(m=dn\) rows and \(d\) columns. Pad its columns with zeros to make an \(m\times m\) matrix \(B'\). With \(s=d-1\) we have \(R_s(B')=d\mu(B)\), either by the same kernel argument before zero padding or by sampling one replica of each source row. Zero columns do not change the optimum. This gives \(R_s(B')\le m\), and every target row has at most \(d\) nonzeros.

Take \(N\) as the least allowed order above \(\max(c m,2Q^2,N_0)\), with \(c\) a sufficiently large fixed constant and \(N_0\) the fixed lower cutoff for the rank window and threshold bounds. Let \(M=N/4\). Use the binary rank-\((r-s)\) anchor and the tiled pad with weight \(K=D-dh\). The cap and floor estimates give \(0\le K\le NQ/2\) for sufficiently large \(c\). The order condition \(M\ge C_p(r-s)\) follows from the rank window.

The arbitrary-payload proof applies with these rectangular parameters. Its first estimate only needs \(R_s(B')\le\delta^2 M^2/(128r)\), which follows from \(R_s(B')\le m\), the lower bound \(M^2/r\ge NQ/(32t_0)\), and \(N\ge cm\). Its row repair only needs the cheap-row cutoff \(\delta M/(4(s+1))=\delta N/(16d)\) to be at least \(\max(d,Q)\). This holds for large enough fixed \(c\) because \(m=dn\) and \(n\ge d\). Also \(m\le M\), so the payload fits. The resulting matrix \(C\) satisfies
\[
D+d(\mu(B)-h)-Q(2Q-1)(d-1)\ \le\ R_r(C)\ \le\ D+d(\mu(B)-h).
\]
[Arbitrary-payload repair](arbitrary-payload-linear-rigidity.md) · [Lean small-rank gain bound](SparsePadSmallRankGain.lean).

On the yes side this is at most \(D\). On the no side the extra distance before the pad loss exceeds \(\lambda dn=\lambda m\), and the loss is \(O_Q(d)=o(m)\) as \(n\to\infty\). For large input, the excess is at least \(\lambda m/2\). As \(N\le 2cm\) and \(D\le NQ/2\) for large input, one may take \(\epsilon=\lambda/(4cQ)\). Trivial thresholds and small source lengths can be sent to fixed large examples of the two sides, obtained by applying the same construction to a one-dimensional all-ones generator and choosing its threshold to be either its length or half its length. Every step is deterministic polynomial time. The finite pad gain is Lean-checked. The binary generator construction, rectangular replication, and reduction are given by the written proof.
