# Block moment matching for mixed affine circuits

Let there be \(b\) finite blocks with a product reference distribution \(\mu\). A bottom predicate can depend arbitrarily on at most \(w\) blocks, where \(w\ge1\). Above the predicates, use \(d\) layers of unbounded-fan-in AND/OR, with input polarities and constants available. Let \(S\ge2\) count the upper gates plus the distinct bottom predicates. The theorem allows arbitrary sharing and arbitrary interleaving of predicates at the upper gates. For affine probes, a description specifies their linear coefficients and the blocks that they read. The more general predicate model charges one port for each predicate and grants its truth table.

For fixed \(d\) there are \(c_d,C_d>0\) such that
\[
 k_*(w,S,d,\epsilon)=
 \left\lceil C_d w(\log(2+S))^{c_d}\log(2/\epsilon)\right\rceil
 \tag{1}
\]
suffices for \(\epsilon\)-fooling. Here \(0<\epsilon<1/4\), and fooling means that the output probabilities of the circuit under \(\mu\) and under any \(\nu\) agreeing with \(\mu\) on every set of at most \(k_*\) blocks differ by at most \(\epsilon\). If \(k_*\ge b\), the distributions coincide. The constants are independent of the alphabet sizes and of the probabilities of individual symbols. The linear width factor is necessary in general: a single predicate computing parity of \(w\) binary blocks distinguishes independent fair bits from uniform even parity, which matches every \(w-1\) marginals.

## The product-space tail and its use in moment matching

For a product probability space, the block degree of a function is the largest number of nonconstant coordinates in a term of an orthonormal tensor basis expansion. Restrict each alphabet to the support of its reference law. Agreement on the one-block marginals also places \(\nu\) on this product support. The span of terms of block degree at most \(j\) is also the span of functions depending on at most \(j\) blocks. Block degree is subadditive under multiplication. Marginal agreement on at most \(j\) blocks gives identical expectations on this span.

For a depth-\(d_0\) circuit on \(w\)-local bottom predicates, let \(F_{>D}\) be its block-degree projection above \(D\). We use
\[
 \|F_{>D}\|_{2,\mu}\le
 A_{d_0}\sqrt{s}\exp\left[-c_{d_0}D/
                  \left(w(\log(2+s))^{d_0-1}\right)\right],
 \tag{2}
\]
where \(s\) is a fixed-depth polynomial in the gate and predicate count. For Boolean independent coordinates this is the global random-restriction estimate in [Heterogeneous affine branches](heterogeneous-affine-branches.md). The first switching round has retention \(\Theta(1/w)\), with subsequent rounds retaining \(\Theta(1/\log s)\). At the first round, express each local predicate in the ordinary normal form of width \(w\) whose top gate merges into its parent. The switching lemma counts those width-\(w\) bottom formulas and does not charge their expanded clause counts. Later rounds use the common partial decision trees and the union bound over their leaves. This is what permits a linear loss in \(w\). [Håstad, Lemmas 3.3 and 3.8](https://www.csc.kth.se/~johanh/paritycorr.pdf)

For finite product blocks, sample two independent points from each block, then let one independent Boolean selector choose between them. With the two points in every block fixed, a \(w\)-block predicate is a \(w\)-local Boolean predicate of the selectors. Apply the Boolean tail estimate there. To transfer it, write \(F_J\) for the orthogonal component supported exactly on block set \(J\). After averaging over the sampled points, \(\|F_J\|_2^2\) contributes its fraction \(\Pr[\operatorname{Bin}(|J|,1/2)>D/4]\) to the selector tail above \(D/4\). For one nonconstant unit tensor factor the selector constant and linear coefficients are the half-sum and half-difference of its two evaluations. Each has second moment \(1/2\), cross terms from distinct tensor basis vectors vanish on averaging, and the factors multiply. For \(|J|>D\) the binomial fraction is bounded below by an absolute constant, with small \(D\) absorbed in the constants of (2). This proves (2) for arbitrary finite product spaces. [Feng, Yang, Yu and Zhang, Lemmas 4.5 and 4.6](https://arxiv.org/html/2607.08303v1#S4)

Now apply Harsha and Srinivasan's probabilistic polynomial with witness to the ordinary AND/OR circuit with its predicate outputs treated as Boolean inputs. For any error parameter \(\delta>0\), this gives a pair \((P,E)\) where \(P\) is a real polynomial, \(E\) is a Boolean error circuit of depth \(d+O(1)\) and size \(\operatorname{poly}(S\log(1/\delta))\), and for every input the probability over the pair that \(E=1\) is at most \(\delta\). The identity \(P=F\) holds wherever \(E=0\). The degree of \(P\) and the logarithm of its uniform bound \(B\ge1\) are at most \((\log(2+S))^{O(d)}\log(2/\delta)\). Substitution of the actual predicates multiplies the degree bound by at most \(w\); the magnitude bound stays the same because the substituted values are Boolean. The error circuit still uses the same \(w\)-local predicates. [Harsha and Srinivasan, Lemma 10](https://arxiv.org/pdf/1604.08121)

Fix \(a=\epsilon/8\), and choose a deterministic pair with \(\Pr_\mu(E=1)+\Pr_\nu(E=1)\le a^2\) by averaging, using \(\delta=a^2/4\). Let \(Q\) be the block-degree projection of \(E\) under \(\mu\), at degree large enough that \(\|E-Q\|_{2,\mu}\le a/(B+1)\). Equation (2) allows this at degree \(w(\log(2+S))^{O(d+1)}\log(2/\epsilon)\). Here it suffices to treat \(\log(2/\epsilon)\le S\), since otherwise the right hand side of (1) can cover all at most \(wS\) blocks used by the whole circuit. In the nontrivial case the logarithm of the error circuit size is \(O(\log(2+S))\). We also have \(\|Q\|_{2,\mu}\le a\).

Put \(R=P(1-Q)\). Under \(\mu\),
\[
 \|R-F\|_2\le \|P(E-Q)\|_2+\|P(1-E)-F\|_2
          \le 2a,\qquad \|R\|_2\le 1+2a.
\]
Take \(k_*\) at least twice the block degree of \(R\) and of \(Q\). The moments of \(R,R^2,Q^2\) are then identical under \(\mu,\nu\). Under \(\nu\), on the clean set \(|F-R|=|FQ|\le |Q|\). On the error set it is at most \(1+|R|\). Thus Cauchy–Schwarz gives
\[
 \mathbb E_\nu|F-R|\le a+a^2+a(1+2a)=2a+3a^2.
\]
Combining both error bounds and the common expectation of \(R\) proves (1). This also gives a low-degree \(L^1\) approximant on the actual dependent input distribution. Its choice is nonuniform in the pair \((\mu,\nu)\), which suffices for correlation bounds. [Finite transfer in Lean](BlockMomentTransfer.lean)

## Quadratic derivatives with public affine readings

Let \(V=\mathbb F_2^N\) with uniform input \(X\). Let \(q:V\to\mathbb F_2\) be quadratic, normalized by \(q(0)=0\), with polar form \(B\). A fixed public affine reading has linear part \(H\) of rank \(m\), and direction space \(W=\ker H\). Let the common latent blocks on \(W\) be surjective linear readings \(A_i:W\to\mathbb F_2^{r_i}\), and write \(D_i\le W^*\) for their spaces of linear forms.

On each public fiber, suppose the target circuit restricted to that fiber has a representation of the above kind on these same latent readings, with width \(w\), size \(S\) and depth \(d\). Affine offsets, the choice of which \(w\) blocks a port uses, and all upper wiring are allowed to depend on the public value. An actual circuit using public inputs and these fixed block readings meets the representation hypothesis. The proof in fact allows a different size-\(S\) circuit on each fiber. It gives an impossibility result for this more generous representation, with no construction cost assigned to choosing the fiber circuit.

Set
\[
 r=\operatorname{rank}\big(v\mapsto B(v,\cdot)|_W\big)
   =\dim W-\dim(W\cap\operatorname{rad}B),
 \qquad
 M(k)=\sum_{\substack{J\subseteq[b]\\ |J|\le k}}
                 \prod_{i\in J}(2^{r_i}-1).
\]
The empty product contributes one for the zero form. The rank identity follows by taking the transpose of the bilinear pairing with one argument restricted to \(W\). For nondegenerate \(B\), \(r=N-m\).

Let \(k=k_*(w,4S+O(1),d+2,\epsilon)\). Assume the combined map \(A_J\) onto the product of the blocks is surjective whenever \(|J|\le k\). In dual language this says that any such collection of the \(D_i\) sums directly. There may be short dependencies among actual probes within blocks, including repeated probes and arbitrary local combinations of latent readings. Then
\[
 \left|\mathbb E_X(-1)^{C(X)+q(X)}\right|^2
           \le 2\epsilon+\min\{1,M(k)2^{-r}\}.
 \tag{3}
\]
In particular the part of the proof that uses rank has no penalty proportional to the reciprocal of a public fiber's density.

To prove (3), use the autocorrelation identity for \(e(x)=(-1)^{C(x)+q(x)}\):
\(\left(\mathbb E e\right)^2=\mathbb E_{v,x}e(x)e(x+v)\).
For a uniform global shift \(v\), the linear form \(\ell_v=B(v,\cdot)|_W\) is uniform in an \(r\)-dimensional image. At most \(M(k)\) forms can be written as sums of nonzero forms from at most \(k\) block spaces. Call a shift good if its derivative form is outside this set. On a public fiber \(x=z+u\), \(u\in W\), the derivative of \(q\) is \(\ell_v(u)\) plus a fixed bit, using symmetry of the polar form. Both \(C(x)\) and \(C(x+v)\) have circuits over the same \(A_i\) on \(u\). The shift swaps the public label and adds constants to the block readings, even when \(v\notin W\).

For a good shift, \(\ell_v\) is nonzero, and \( (A_J,\ell_v)\) is surjective for each \(|J|\le k\). Indeed, if the extra linear form failed to increase the rank, it would factor through \(A_J\) and lie in \(\sum_{i\in J}D_i\). Thus conditioning \(u\) on either value of \(\ell_v\) leaves the same independent uniform marginals on up to \(k\) blocks. Use (1) on the XOR of the two circuits, whose depth increases by at most two and whose size is at most \(4S+O(1)\), counting both polarities of each circuit. The difference of its mean acceptance on the two labels is at most \(2\epsilon\), which is also the absolute autocorrelation on that public fiber. The exceptional shifts contribute at most their probability. Averaging proves (3). [Finite uniformity of the label and readings](PublicMomentProjection.lean) · [Finite autocorrelation and quadratic derivative](SparseDirectionFourier.lean)

The common block spaces matter. For \(q(x,y)=x\cdot y\), allow all of \(x\) as public input and choose different one-dimensional latent spaces on different fibers. On each fiber the single reading \(y\mapsto x\cdot y\) computes the target, with no dependency among its nonzero latent readings. The spaces in that argument vary over exponentially many values of \(x\). In (3) it is precisely the use of one set of spans that permits counting good global shifts. Checking the claimed affine block representations is a linear-algebra computation on the given dictionary. The many-block surjectivity requirement is a separate structural hypothesis; in the families below it follows from polynomial interpolation.

## Explicit dictionaries outside the global sparse-direction condition

For a short construction, let \(Q=2^r\) and let the message be the \(D=Q/2\) coefficients of a polynomial \(P\) over \(\mathbb F_Q\) of degree below \(D\). Regard these coefficients as \(N=rD\) binary inputs. Take all \(Q\) evaluations \(P(t)\) as latent blocks. Any \(D\) of these are jointly uniform. As actual probes include all \(\operatorname{Tr}(\lambda P(t))\) for \(t\in\mathbb F_Q\) and \(0\ne\lambda\in\mathbb F_Q\). Each probe is unary on a block. In each block these probes form a rank-\(r\) projective geometry, so the dictionary has triangles and contains arbitrarily large projective geometry restrictions. Every nonzero message polynomial is nonzero at at least \(Q-D+1\) points. At any such point exactly \(Q/2\) of the trace probes change. Hence every nonzero direction changes a constant fraction of all \(Q(Q-1)\) probes, and on any \(h\) independent directions some probe changes at least \(c h\) times. This defeats the shared sparse-direction criterion. The entire dictionary is explicit and polynomial in \(N\).

One may expose any number \(t_0\le D/2\) of whole evaluations as the public reading, and add any functions of their values to the circuit's per-fiber constants. Interpolation gives \(D-t_0\) jointly independent remaining blocks and rank \(N-rt_0\) in (3). For \(k\le (D-t_0)/4\), the count \(M(k)\le (1+Q^2)^k\) is at most \(2^{c'(N-rt_0)}\) for an absolute \(c'<1\). Thus (3) gives \(\log(2+S)=\Omega_{d,\gamma}(((D-t_0)/w)^{1/c_{d+2}})\) for any fixed positive correlation \(\gamma\) with a nondegenerate quadratic. In particular it rules out every polynomial while \(w\le N^{1-\eta}\) for any fixed \(\eta>0\). For an affine port of width \(w\), its description in this construction is just the list of at most \(w\) evaluation points and their coefficients.

There is also an explicit **linear-size dictionary which is a union of eight full binary bases**. This version has large latent alphabets and allows arbitrary mixing of the eight dictionaries throughout the upper circuit.

1. Pick an even integer \(s\) and \(p=2^{s-1}-1\). Put \(r=sp\). Identify an \(r\)-bit symbol with a polynomial \(U\) of degree below \(p\) over \(\mathbb F_{2^s}\). At \(2p\) distinct nonzero points \(t\), output the binary coordinates of both \(U(t)\) and \(tU(t)\). Splitting the points into two \(p\)-sets identifies four full binary bases of readings on the symbol. Each nonzero \(U\) has at least \(p+1\) nonzero evaluations. The number of multipliers \(t\) with some \(a\ne0\) of total binary weight \(\operatorname{wt}(a)+\operatorname{wt}(ta)\le s/8\) is at most \(2^{2sH_2(1/16)}=o(2^s)\). Count pairs \((a,b)\) of that weight, since each pair defines at most one \(t=b/a\). Hence the inner code has distance \(\Omega(r)\) in its \(4r\) coordinates.
2. Put \(L=2^{s/2-1}\). Over \(\mathbb F_{2^r}\) take outer polynomials of degree below \(L\) and evaluate at all \(2L\) elements of the subfield \(\mathbb F_{2^{s/2}}\). This subfield exists because \(s/2\) divides \(r\). Encode each evaluation symbol by the inner code. The raw input dimension is \(N=rL\), the output readings number \(8N\), and any \(L\) of the latent evaluations are jointly uniform. Taking each of the four inner bases on each of two \(L\)-sets of outer points gives eight full bases of the raw dual space. Every nonzero outer polynomial has at least \(L+1\) nonzero symbols, so every nonzero input direction changes \(\Omega(N)\) actual probes. Duplicate readings, if merged, have multiplicity at most eight. Among actual probes there are dependencies already inside inner blocks of rank \(s\). The basis changes within a symbol are never needed by the tested circuit.

The fields and their subfields can be constructed in deterministic polynomial time in the description size. For the large field one can use Shoup's irreducible-polynomial construction in fixed characteristic; solve the linear equations \(z^{2^{s/2}}=z\) for the subfield and enumerate its \(2L\) points. This uses the usual evaluation-code distance argument with a multiplier encoding. [Shoup, deterministic construction over fixed characteristic](https://www.shoup.net/papers/detirred.pdf) · [Justesen, concatenated-code construction](https://doi.org/10.1109/TIT.1972.1054893)

Here \(L=\Theta((N/\log N)^{1/3})\). For \(k\le L/4\), \(M(k)\le(1+2L\,2^r)^k\le2^{N/2}\). Therefore, for unary probes, (3) gives a stretched-exponential size lower bound at every fixed depth, and exponentially small in \(L/(\log S)^{c_d}\) correlation. The same implication holds for bottom predicates on \(w\) symbols when \(L/w\) grows as a power of \(N\). It is a uniform statement over choices of the Boolean upper wiring. Allowing large symbols in (1) has a quantitative use here: there are only \(\Theta(N^{1/3}/\log^{1/3}N)\) outer evaluations to count, while a single symbol has \(\Theta(N^{2/3}\log^{1/3}N)\) bits.

## Fixed-output search consequence

Use the existing pinned 3-CNF with \(N=2n\) raw pins and a total unique witness whose last prefix bit is \(x\cdot y\) on the two halves of the raw bit vector. This formula has \(19n-8\) literal occurrences and ordinary linear-size selector. On the sparse board the designated cover flag reads that bit. For the ordered cut, put the bit most significant in the witness word and read state 1 at the fixed second-scan midpoint. The cut's address has the pins, the binary local witness index and constant-many phase and state bits. Fix the local and state fields before testing the common public and block representation on the pin variables. This preserves depth and can only remove gates. If either readout has the above block structure, then (3) bounds its probability of success, and hence also the fraction of pin inputs with a valid full cover or a coherent full cut block, by \(1/2+|\operatorname{corr}|/2\). The original succinct verifier and board sizes are linear in the input dimension. [Existing fixed readouts and verifier](sparse-directions-probe-minors.md)

The proof applies to arbitrary interleaving of the tested blocks at every logical layer. The hypothesis still requires common block spaces with long cross-block dependencies, possibly after fixed public readings. Establishing a usable substitute for this hypothesis for unrestricted affine dictionaries remains open.
