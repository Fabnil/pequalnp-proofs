# Robust planar cut lower bounds with unrestricted input copies

There is an explicit family of safe four-state ordered words on \(N+O(1)\) raw address bits with either rank two or rank one. A predictor for any coherent cut with error at most \(1/128\) on uniform nonterminal addresses needs \(\Omega(N\log^2 N)\) vertices when its circuit graph is planar. The same lower bound applies to uniform legal addresses or to the full raw cube with a separate terminal indicator. The circuit may use arbitrary depth, repeated physical input nodes, unbounded fan-out, bounded-fan-in Boolean gates, AND, OR, fixed-modulus weighted MOD and arbitrary-weight linear threshold gates. Every physical input node counts toward circuit size.

More precisely, the forced probes alone are uniform on \(N\) bits, and every planar circuit of size at most \(cN\log^2 N\), evaluated on these probes, has absolute correlation at most \(2^{-\Omega(N^{1/9})}\) with the forced bit. Here \(c>0\) is an absolute constant for a fixed choice of bounded fan-in and fixed moduli. The transition decoder is represented by an arithmetic circuit over \(\mathbb F_2\) with \(O(N\log N\log\log N)\) gates and joint degree \(O(\log N)\).

The exact bounded-fan-in Boolean lower bound of order \(N\log^2 N\) for unrestricted input duplication already appears in Gröger's work. The proof below gives constant-error hardness and exponentially small probe correlation, permits arbitrary-weight linear threshold gates, and separates planar cut size from the decoder's algebraic gate count. [Gröger, FCT 1991](https://link.springer.com/chapter/10.1007/3-540-54458-5_66)

## A decoder from field multiplication

Let \(m=2\cdot3^a\), \(k\ge 4\), \(N=(k+1)m\), and \(F=\mathbb F_{2^m}\). Divide the raw pin bits into \(k\) data words \(x_1,\ldots,x_k\) and one mask word \(\lambda\). Use the polynomial basis of \(F\) and complement the raw bits in the mask word, so the last pin vector sets \(\lambda=0\). Fix the binary-linear map \(L:F\to\mathbb F_2\) that reads the constant coefficient. Define
\[
H(\lambda,x)=L\!\left(\lambda\prod_{i=1}^k x_i\right).
\]
This has degree \(k+1\) over the binary field. It is one when all words encode 1, since \(L(1)=1\). The fields are uniform: set \(D=3^a\), use the modulus \(T^{2D}+T^D+1\), and note that its roots all have multiplicative order \(3^{a+1}\) in the algebraic closure. Their Frobenius orbits have length \(m\), since the order of 2 modulo \(3^{a+1}\) is \(2\cdot3^a\). For the latter identity, \(\nu_3(2^{2\cdot3^j}-1)=j+1\) follows by induction, using \(u^2+u+1\equiv3\pmod9\) for \(u\equiv1\pmod3\). Thus the modulus is irreducible.

An \(m\)-bit field product uses \(O(m\log m\log\log m)\) binary arithmetic gates by Cantor–Kaltofen polynomial multiplication. Reduction is linear size: \(T^{3D}=1\) and \(T^{2D}=1+T^D\) reduce every term of the product of two degree-\(<m\) input polynomials with at most two output monomials. The same product circuit is applied \(k\) times, giving \(O(N\log N\log\log N)\) gates. The ordinary expanded wire list has \(O(N\log^2 N\log\log N)\) bits. An encoding that permits a repeated circuit template stores just one field-product wire list and a prescription to apply that circuit to the running product and successive words. This encoding uses \(O(m\log^2 m\log\log m)\) bits, or \(O(N\log N\log\log N)\) when \(k=\Theta(\log N)\). Both encodings describe the same expanded circuit. [Cantor and Kaltofen](https://users.cs.duke.edu/~elk27/bibliography/91/CaKa91.pdf#page=8)

Use the [two-phase four-state probe](repeated-input-separator-cuts.md#dense-forced-probes). For \(H=0\) the two letters are \((0,2,2,3)\) and \((0,1,1,3)\). For \(H=1\) they are \((1,2,3,3)\) and \((0,0,1,2)\). Each full block fixes states zero and one, and zero is the start while one is the taboo terminal. In the middle of a positive block state one is reached from the start. In the middle of a negative block that same state reaches the taboo terminal. Thus its label must be \(H\), for every coherent cut.

For state bits \(u,v\) and phase bit \(\rho\), the decoder rows are
\[
u+v+uv+\rho(u+v), \qquad
uv+\rho(u+v)+(1+\rho+v)H.
\]
The image has exactly two elements because a positive block sends all states to at most two, both block types preserve that range, and the last block is negative and maps that range into \(\{0,1\}\). A prepended clock half that resets all states to zero gives rank one and multiplies both rows by the leading clock bit. The degrees are at most \(k+2\) and \(k+3\), respectively. The forced probes have mass at least \(1/32\) in all three address distributions. Restricting the address to them fixes constants and leaves every pin bit as one free coordinate.

## Choosing a partition despite repeated inputs

Fix any circuit for the probe function, including its placement of input copies. Let \(w\) be the treewidth of its undirected graph and suppose that it contains at most \(rkm\) physical data nodes, where \(r\ge1\) is an integer. Mask nodes are free in this occurrence hypothesis. At least \(q=\lfloor k/2\rfloor\) groups have at most \(2rm\) physical nodes each. Select \(q\) such groups. In each, at least \(m/2\) variable labels have at most \(4r\) copies. Set
\[
p=(1-1/q)^{4r},\qquad
b=\left\lfloor\frac{mp^2}{1024rk}\right\rfloor,\qquad
d=\left\lfloor\frac{mp}{8}\right\rfloor .
\]
Suppose \(b\ge1\). Give unit weight to data input nodes and zero weight to all others. Recursively separate any component of weight larger than \(b\) using a tree-decomposition bag of size at most \(w+1\). Such a bag splits weight into components of weight at most half the parent's weight by a weighted centroid in the decomposition tree. The recursion removes a set \(S\) of at most \(2rkm(w+1)/b\) vertices. Indeed, the ancestors and descendants cannot share a weight interval \((2^j b,2^{j+1}b]\), so there are at most \(rkm/(2^j b)\) nodes of that interval. Every final component has at most \(b\) physical data input nodes.

If \(|S|<m/4\), discard labels occurring in \(S\). Every chosen group still has at least \(m/4\) candidate labels. Color the remaining components independently and uniformly in \([q]\). Keep a candidate of group \(i\) if none of its occurrence components has color \(i\). Its survival probability is at least \(p\). Distinct candidate survival indicators of the same group are independent when their sets of occurrence components are disjoint. Each candidate can intersect at most \(4rb\) candidates, so the survivor count in a group has variance at most \(m(1+4rb)\). Chebyshev bounds the failure probability of fewer than \(mp/8\) survivors by
\[
\frac{64(1+4rb)}{mp^2}\le \frac{320}{1024k}.
\]
There is therefore a coloring with at least \(d\) survivors in every chosen group. Keep exactly \(d\) per group. The coloring and live indices depend on the graph alone, so all their bit values remain independent and uniform. In the number-on-forehead communication model, party \(i\) sees all live groups except group \(i\). On fixing all other bits publicly, party \(i\) can evaluate every component of color \(i\), as soon as the predecessor values on \(S\) are available.

## A correlation bound after arbitrary public restrictions

Fix the words of the \(k-q\) discarded groups and let their product be \(a\in F\). The uniform inputs with \(a=0\) have probability at most \((k-q)2^{-m}\). For every other fixing, write \(\mu=a\lambda\), which is uniform on \(F\). Each chosen data word varies on a coset \(c_i+U_i\), where \(U_i\) is the \(d\)-dimensional binary coordinate subspace of its live bits. Fix all \(c_i\). For the sign \(f_\mu(x_1,\ldots,x_q)=(-1)^{L(\mu\prod_i x_i)}\), its \(q\)-fold box norm satisfies
\[
\|f_\mu\|_{\Box}^{2^q}
=\mathbb E_{z_i\in U_i}(-1)^{L(\mu\prod_i z_i)}.
\]
In the defining box average take two independent copies \(x_i^0,x_i^1\) of each word. The sum of the exponents at all box corners equals \(L(\mu\prod_i (x_i^0+x_i^1))\) by distributivity, and each \(x_i^0+x_i^1\) is uniform on \(U_i\). For a nonzero product of the \(z_i\), multiplication permutes \(F\), and the nonzero functional \(L\) is balanced. Thus
\[
\mathbb E_\mu \|f_\mu\|_{\Box}^{2^q}
=\Pr[\text{some }z_i=0]\le q\,2^{-d},
\qquad
\mathbb E_\mu\|f_\mu\|_{\Box}\le(q\,2^{-d})^{1/2^q}.
\]
This works for all surviving coordinate sets with no switching variables chosen to fit a particular circuit. The mask remains uniform in the input distribution. It becomes public only in the communication analysis.

By repeated Cauchy–Schwarz, the correlation of \(f_\mu\) with a single cylinder intersection is at most \(\|f_\mu\|_{\Box}\). A \(B\)-bit deterministic protocol has at most \(2^B\) transcript leaves, each a cylinder intersection on which the output is fixed. Applying the inequality leaf by leaf, then averaging over \(\mu\) and all public bits, bounds absolute correlation by
\[
(k-q)2^{-m} + 2^B(q\,2^{-d})^{1/2^q}.
\]
The bound also applies to public-coin protocols of the same worst-case cost after fixing and averaging their coins. [Viola and Wigderson, 2008](https://theoryofcomputing.org/articles/v004a007/)

## Simulating a separator gate

Process the separator vertices in topological order. For any predecessor outside \(S\), the party of its component color can compute its value from local inputs and earlier separator values. Assign every predecessor to one such party, and assign public predecessors to any party. A bounded-fan-in gate sends a constant number of bits. AND, OR and weighted MOD send one constant-size summary per party, with the gate output then broadcast. Include one final output bit if the output lies outside \(S\).

For a threshold gate the partial weighted sum is an integer known to each party. A threshold function on \(h\) incoming Boolean values admits integer weights and threshold of \(O(h\log(h+2))\) bits each. To see this, impose a strict unit margin on the signed inequalities over the Boolean cube after shifting and scaling a representation. Their normal vectors span \(\mathbb R^{h+1}\), and the resulting nonempty pointed polyhedron has a vertex with \(h+1\) linearly independent tight rows. Cramer's rule and the determinant bound for \((h+1)\times(h+1)\) sign and zero matrices give the stated bit length. Multiple wires from the same predecessor can be combined. For total circuit size \(s\) the integer partial sums have \(B_{\rm int}=O(s\log(s+2))\) bits. Use Viola's public-coin \(\mathrm{Sum\text{-}Greater}\) protocol with per-gate error \(\delta\) and cost \(O(q\log q\log(B_{\rm int}/\delta))\). The comparison and graph are public. A union bound over the gates gives probability at most \(s\delta\) of any simulation error. Consequently the circuit correlation is at most
\[
(k-q)2^{-m}+2^B(q\,2^{-d})^{1/2^q}+2s\delta
\quad\text{for}\quad
B=O\!\left((|S|+1)q\log q\log(B_{\rm int}/\delta)\right).
\]
For the basis without threshold gates take the error term to be zero and \(B=O(q(|S|+1))\). [Viola, *The communication complexity of addition*, Theorem 4](https://www.khoury.northeastern.edu/home/viola/papers/ccsum.pdf#page=3)

## Parameter choices

Let \(k=\lfloor(\log_2 m)/16\rfloor\) and \(r=\lfloor(\log_2 m)^2/2^{14}\rfloor\). For large \(m\), \(p\ge m^{-1/16}\) since \(\log_2(1-1/q)\ge -3/q\). Therefore \(b\ge m^{7/8}/(\log m)^{O(1)}\) up to constants, and \(d/2^q=\Omega(m^{7/8})\). If a planar circuit has \(s\le rkm\), its treewidth satisfies \(w+1=O(\sqrt{s})\), so
\[
|S| \le m^{5/8}(\log m)^{O(1)} < m/4 .
\]
For threshold gates choose \(\delta=2^{-m^{1/8}}/(s+1)\). The simulation costs \(B\le m^{3/4}(\log m)^{O(1)}\), which is \(o(d/2^q)\). The resulting circuit correlation is at most \(2^{-\Omega(m^{1/8})}\), hence at most \(2^{-\Omega(N^{1/9})}\). Error at most \(1/128\) on uniform addresses would imply error at most \(1/4\) on the probes, requiring correlation at least \(1/2\). This proves the planar lower bound. The usual planar separator bound on treewidth follows by putting each separator in the bags for its balanced descendant regions and summing the square roots of their geometric size bounds. [Lipton and Tarjan](https://www.cs.princeton.edu/courses/archive/fall06/cos528/handouts/appplanar.pdf)

There is also a treewidth and duplication tradeoff for the bounded-fan-in, AND, OR and fixed-modulus basis. In the feasible parameter range \(b\ge1\) and \(d\gg q2^q\), constant positive correlation implies \(|S|=\Omega(d/(q2^q))\). If the chosen \(S\) already had size at least \(m/4\), it satisfies that bound directly. Thus
\[
w+1=\Omega\!\left(\frac{b\,d}{rk m q\,2^q}\right).
\]
When \(mp^2/(rk)\) and \(mp\) tend to infinity, substituting \(b,d\) gives a loss of \(\exp(O(k+r/k))\) times a polynomial in \(r,k\). Choosing \(k\) of order \(\sqrt r\) yields a family with \(N\exp(-O(\sqrt r))\) treewidth up to polynomial factors when the above parameters are feasible. This is a family different from the sparse quadratic pin function, which has a linear-size formula with unrestricted copies at fixed host degree.

Increasing \(q\) far beyond \(\log m\) cannot improve the lower bound by the box-norm step as written. For a fixed \(\mu\), averaging the product character over \(z_1\) gives an indicator between zero and one, equal to one when \(z_2=0\). Therefore \(\|f_\mu\|_{\Box}^{2^q}\ge 2^{-d}\) for every \(\mu\), even before taking the mask average. The quantity \(d/2^q\) in the exponent expresses a limitation of this proof.

## Verification and scope

The finite Lean checks show that the box derivative evaluates the additive character on the product of differences and that averaging over the mask cancels every nonzero product. The theorem \(\texttt{sum\_masked\_boxes}\) combines both identities for any finite set of boxes. The separator construction, communication bounds and asymptotic estimates are a written proof. The earlier two-phase transition audit applies without change. The forward-reachability cut has exactly one state at each layer. It is zero at each block boundary and during the optional preparation half, and \(H\) inside the active blocks. Thus unrestricted circuit graphs compute this coherent cut with the same asymptotic gate count as the decoder, using XOR and AND for binary arithmetic and a constant number of address tests. The lower bound concerns planar circuits and more generally the stated treewidth and input-occurrence regime. [Lean](FieldMaskBox.lean) · [Audit](field-mask-box-audit.log) · [Finite transitions](DenseTwoPhaseCut.lean)
