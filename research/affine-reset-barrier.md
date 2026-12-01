# A whole-output obstruction after an arbitrary affine restriction

The circuit to be compiled may be a single-output circuit with a depth-two Boolean part above arbitrary parities. For any fixed \(\eta>0\), the construction below defeats compilation even after the compiler chooses an affine restriction of codimension at most \(N^{1-\eta}\), where \(N\) is the number of data bits. The compiled upper circuit may have any fixed depth and polynomial size. Its binary probe dictionary must have girth more than \(6k\) on the selected slice, with \(k\) as in the bounded-independence threshold below. The source has polynomially many raw variables in addition to the data bits. Exact correctness is enough for the statement, and it also holds with uniform error \(O(2^{-W})\) at a sufficiently small constant, where \(W\) is the block width defined below.

## The data labels and source function

Take a constant-rate binary linear code of dimension \(N\), length \(M_0=O(N)\), and relative distance at least \(\delta>0\), and let \(g_1,\ldots,g_{M_0}\in\mathbb F_2^N\) be its generator columns. The code can be constructed in polynomial time by a Reed–Solomon outer code and a binary inner code of length \(O(\log N)\) found by greedy enumeration. For example take outer dimension \(\lceil N/r\rceil\) and twice that length over \(\mathbb F_{2^r}\) with \(r=\lceil\log_2(4N)\rceil\). Such an outer code has relative distance at least half. On each symbol use an injective linear map of dimension \(r\) and length \(Cr\) with constant relative distance. It can be found by extending its image one basis vector at a time, avoiding the union of small Hamming balls around current codewords. The union has fewer than \(2^{Cr}\) points for a sufficiently large fixed \(C\) and sufficiently small constant distance. Padding the information word to the outer dimension and restricting to its first \(N\) information bits preserves the distance. [Concatenated code construction](https://people.csail.mit.edu/madhu/FT04/scribe/lect10.pdf)

In the raw data basis \(e_1,\ldots,e_N\), include every \(e_i\) and every nonzero prefix

\[
  p_{j,i}=\sum_{a=1}^i (g_j)_a e_a,\qquad 1\le i\le N
\]

among the data labels. Repeated data vectors may use the same label. Include \(u+1\) copies of each nonzero label for the allowed codimension \(u\). With \(L\) copies in total, choose \(W=u+\lceil\log_2(8L)\rceil\). Each copy \(\ell\) has its own raw block \(Z_\ell\in\mathbb F_2^W\), and its label is a data form \(a_\ell\). Use the single-output function

\[
  F(X,Z)=\bigvee_{\ell=1}^{L} B_\ell(X,Z),\qquad
  B_\ell=[Z_\ell=0]\wedge[a_\ell(X)=1].
  \tag{1}
\]

Each \(a_\ell\) is a bottom parity and each \(B_\ell\) is an AND of that bit and \(W\) negated raw bits. The source has \(O(N^2(u+1))\) terms and polynomial wire count. It may also be written over a bottom modular layer by using \([3\sum_i a_{\ell,i}X_i\equiv3\pmod6]\) for the parity and unary modular tests for the raw block bits.

## Surviving Fourier signal on a chosen slice

Include any extra compiler input variables in the ambient binary space. The source \(F\) ignores these variables. Write the chosen nonempty affine slice as \(A=z_0+H^\perp\), with \(H\) the space of normal covectors of dimension at most \(u\). On \(A\) use the uniform distribution. A homogeneous covector \(v\) represents the zero frequency on \(A\) exactly if \(v\in H\).

Project \(H\) to the coordinates of all \(Z\)-blocks. Choose a set \(P\) of coordinate positions on which this projection is injective, of size at most \(u\). At most \(u\) blocks meet \(P\); call the others good. The normal span \(H\) meets the sum of the good block spans and the data/auxiliary covector span only in data/auxiliary-only covectors. Indeed the \(Z\)-part of such a normal vanishes on \(P\), so it is zero. It follows that the images of all good block spans are linearly independent from each other and from the image of the entire data/auxiliary span modulo \(H\). Consequently their full raw words are jointly independent uniform samples on \(A\), independent also of the data and auxiliary observations. Every data label has a good copy by the \(u+1\) repetitions.

Fix a good copy \(\ell\) whose data form \(a=a_\ell\) is nonconstant on \(A\). Its trigger \(B_\ell\) has probability \(2^{-W-1}\). Choose a covector \(v\) supported on block \(\ell\) outside the projection of \(H\) to that block, which is possible since \(W>u\). There is a direction \(d\in H^\perp\) supported on block \(\ell\) with \(v(d)=1\), by duality on the block. Translation by \(d\) pairs the points of \(A\) and shows that \(\chi_v=(-1)^v\) has zero correlation with every function ignoring that block. The same holds for \(\chi_{v+a}\) because \(a\) ignores the block.

Write \(F_{-\ell}\) for the OR after omitting the \(\ell\)-th term. Since

\[
  (-1)^F=(-1)^{F_{-\ell}}-2 B_\ell(1-F_{-\ell}),
\]

both frequencies \(v\) and \(v+a\) have absolute correlation exactly \(2\Pr_A[B_\ell=1,F_{-\ell}=0]\) with \((-1)^F\). The first term cancels by the translation, and on \(B_\ell\) the respective character values are \(1\) and \(-1\). For each \(j\ne\ell\), the ambient flat \(Z_\ell=Z_j=0\) has codimension \(2W\), so on \(A\) it has probability at most \(2^{u-2W}\). Therefore both correlations are at least

\[
  2^{-W}-2L2^{u-2W}\ge 2^{-W-1}.
  \tag{2}
\]

If a data form becomes constant, its homogeneous frequency modulo \(H\) is zero and needs no Fourier detection. Distinct data forms may become equal modulo \(H\), but (2) uses a different block character for each selected copy and has no cancellation from the other terms.

## Why bounded independence forces short representations

Denote the compiled dictionary's binary summation map by \(\mathcal P:\mathbb F_2^M\to V^*/H\), sending the \(i\)-th coordinate vector to its probe normal on \(A\). Assume \(\ker\mathcal P\) contains no nonzero vector of weight at most \(6k\). If a nonconstant affine character \(\chi_\nu\) is outside all sums of at most \(k\) probe normals, then conditioned on either sign of \(\chi_\nu\) the binary ports are exactly \(k\)-wise uniform. Any set of at most \(k\) ports has independent normals and adjoining \(\nu\) preserves independence modulo \(H\). Therefore a depth-\(d\), size-\(S\) AND/OR upper circuit has correlation at most \(2\varepsilon\) with \(\chi_\nu\) whenever \(k\ge C_d\log^{C_d}(2S+M)\log(1/\varepsilon)\). This is the contrapositive of bounded-independence fooling, applied to the two conditional laws. The same argument allows raw bits as free ports provided they appear in the binary girth condition. [Harsha and Srinivasan, bounded independence](https://arxiv.org/abs/1604.08121)

Choose \(\varepsilon=2^{-W-6}\) and allow compiler disagreement probability at most \(2^{-W-6}\) under the uniform law on \(A\). Disagreement changes a signed correlation by at most twice that probability. By (2) and the inverse implication, each of the two frequencies has a representation of weight at most \(k\). Subtracting their supports over \(\mathbb F_2\) gives a representation of the data frequency \(\bar a=a+H\) of weight at most \(2k\). Thus correctness of the complete single-output function forces a short representation of every projected data label. Zero has the empty representation. The proof does not assume that separate decoder circuits are supplied.

Write \(R(\bar a)\) for these representatives, unique among words of weight at most \(2k\) by the girth condition. A prefix relation \(p_{j,i}=p_{j,i-1}+e_i\), whenever \((g_j)_i=1\), corresponds to a relation among three representatives of combined weight at most \(6k\). Because its image is zero modulo \(H\), the relation holds between the representative vectors themselves. Prefix steps with \((g_j)_i=0\) leave the representative unchanged. In particular the linear map \(T:\mathbb F_2^N\to\mathbb F_2^M\) defined by \(T(e_i)=R(\bar e_i)\) satisfies

\[
 \mathcal P T(a)=a+H\quad\text{for every data covector }a,\qquad
 T(g_j)=R(\bar g_j)\quad\text{for all }j.
\]

This gives \(\operatorname{rank}T\ge N-u\). Each nonzero row of \(T\) applied to the generator columns is a codeword of weight at least \(\delta M_0\). At least \(N-u\) rows are nonzero, so some column \(T(g_j)\) has weight at least \(\delta(N-u)\). The bound \(2k\) on every column gives a contradiction as soon as \(2k<\delta(N-u)\).

For a fixed upper depth and polynomial \(S,M\) in the total input length, the stated fooling threshold takes \(k=O_d((u+\log N)\log^{C_d}N)\), which is \(o(N)\) for \(u\le N^{1-\eta}\). The input dimension and all source gate and wire counts are polynomial in \(N\). The promised codimension budget is measured relative to the \(N\) data bits. All claims concern girth on the chosen slice. A dictionary that has large girth on the full cube can acquire relations on a restricted slice.

## Residue probes on the original Boolean input

The same obstruction applies to a coded \(\mathrm{MOD}_6\) dictionary on the original raw coordinates if its projected binary normals modulo \(H\) have the same girth and its ternary combinations satisfy a quantitative distance bound. For every combination of at most \(k\) symbols with nonzero ternary part, suppose its raw coefficient vector has at least \(w\) nonzero entries modulo three. Set \(\rho=\cos(\pi/6)\). On the original product cube the corresponding phase expectation has magnitude at most \(\rho^w\). Adding any binary character, as a multiple of three in the coefficients modulo six, keeps the bound. This lets us use arbitrary affine slices without treating a ternary linear sum as ternary-linear after binary substitution.

Indeed \(1_A/\Pr[A]\) expands as a signed sum of the characters in \(H\). Thus on \(A\) every relevant phase with nonzero ternary part has magnitude at most \(2^u\rho^w\). On either label of a nonconstant binary character \(\chi_\nu\) the corresponding conditional moment is at most \(2^{u+1}\rho^w\). If \(\nu\) has no \(k\)-sparse representation modulo \(H\), all nontrivial pure-binary moments of order at most \(k\) cancel exactly on both labels by projected girth. Summing the remaining absolute moments bounds the repair cost by

\[
  (1+5M)^k\,2^{u+1}\rho^w .
\]

If this is at most \(2^{-W-6}\), the finite-group moment repair and a dyadic encoding of the symbols allow the same inverse implication with total error at most a constant times \(2^{-W-6}\). The encoding uses \(O(W+\log M)\) bits per residue and adds two Boolean layers. Choose \(k\) above the resulting bounded-independence threshold with that encoding included, which still has order \(O_d((u+\log N)\log^{C_d} N)\) in the polynomial regime. The contradiction by (2) then applies to the single output. [Coded modular inverse argument](coded-modular-probes.md) · [Moment repair precedent](https://eccc.weizmann.ac.il/eccc-reports/2002/TR02-048/index.html)

## Polynomial precision and up to half the data rank

Allow one more Boolean layer in the **source**. The same method then handles any choice of affine slice of codimension \(u\le N/2\), with inverse-polynomial compiler error measured under the uniform law on that chosen slice. Both outputs of the source have probabilities bounded below by absolute constants on every such slice.

Let \(\mathcal L\) be the set of \(m\) distinct nonzero source labels from the prefix construction. In addition to those labels include \(b=\lceil m/N\rceil\) extra copies of each data basis vector. Repeat the entire multiset \(N^4\) times, obtaining \(L=N^4(m+Nb)\) copies. Here \(N^5\le L=O(N^6)\). Give each copy \(\ell\) an independent raw control block. Its trigger \(C_\ell\) is the AND of \(t\) ORs on disjoint sets of \(r\) raw bits, using

\[
 r=\lceil2\log_2 N\rceil,\quad p_0=2^{-r},\quad
 t=\left\lceil\frac{\ln(16L)}{-\ln(1-p_0)}\right\rceil,\quad
 p=(1-p_0)^t.
\]

Then \(t=O(N^2\log N)\) and \(1/(32L)\le p\le1/(16L)\). Set \(B_\ell=C_\ell\wedge[a_\ell(X)=1]\), and again \(F=\bigvee_\ell B_\ell\). There are \(O(Lt)\) Boolean gates and \(O(Ltr+Nm)\) wires. The source is OR–AND–OR above affine literals. The third Boolean layer computes the individual width-\(r\) ORs.

On \(A\), again declare a control block bad if it meets a pivot coordinate of the projected normal span on all control variables. At most \(u\) blocks are bad. The rest are independent uniform blocks independent of the data, and every old label has a good copy. For any two distinct blocks, choose pivots of the normal span projected to their coordinates alone. At most \(u\) of their \(2t\) subclauses contain a pivot, so the raw inputs in the other subclauses are jointly independent uniform on \(A\). Thus the probability that both triggers pass is at most \((1-p_0)^{2t-u}\le2p^2\) for large \(N\). The same argument gives probability at most \(2p\) for each single trigger. These bounds allow arbitrary correlations between the bad blocks and the data.

Take a good copy \(\ell\) of a data form \(a\) nonconstant on \(A\). Some single raw coordinate character \(v\) of the control block lies outside the normal-space projection to the block, since that space has dimension at most \(u<tr\). For either frequency \(v\) or \(v+a\), the contribution of \((-1)^{F_{-\ell}}\) still cancels. In the remaining term \(B_\ell(1-F_{-\ell})\), replace \(F_{-\ell}\) by the OR over just the other good copies. The change in signed correlation is at most \(2\sum_{j\text{ bad}}\Pr_A[C_\ell C_j]\le4u p^2\).

The new expression factors over the control block of \(\ell\) and all data plus other good blocks. The magnitude of the raw-coordinate Fourier coefficient of \(C_\ell\) is

\[
 p_0(1-p_0)^{t-1}=\frac{p p_0}{1-p_0}.
\]

Its marked width-\(r\) OR contributes \(-p_0\), since the excluded word is zero, and the other ORs contribute their passing probabilities. Conditional on any data assignment, the probability that no other good trigger fires is at least \(1-Lp\). Also \(a\) equals one with probability half and \(\chi_a\) is constant on that event. Hence each of the two signed correlations of \(F\) has magnitude at least

\[
  (1-Lp)\frac{p p_0}{1-p_0}-4u p^2
  \ \ge\ \frac12 p p_0
\]

for large \(N\). This is inverse polynomial in \(N\). The inverse argument and the same prefix map contradiction now apply with precision \(\varepsilon=p p_0/100\) and \(k=\log^{O_d(1)}N\), even when \(u\) is linear in \(N\). The compiled error can be as large as \(\varepsilon\) under the uniform slice measure. In the raw \(\mathrm{MOD}_6\) extension use \((1+5M)^k2^{u+1}\rho^w\le\varepsilon\) for the corresponding moment budget, with the encoding size included in the threshold.

For the density claim, at least \(N-u\) basis vectors remain nonconstant, so for large \(N\) there are at least \(L/5\) good designated basis copies of nonconstant vectors. Each has \(B_\ell\) of mass \(p/2\). For two good copies the simultaneous mass is at most \(p^2\). Thus the union over just those copies has mass at least \(Lp/10-(Lp)^2/2\), bounded below by an absolute positive constant. The upper bound on each single trigger gives \(\Pr_A[F=1]\le2Lp\le1/8\). The construction therefore avoids a trivial constant approximation even after allowing the affine reset.
