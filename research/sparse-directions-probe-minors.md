# Inner product with affine probes from an excluded-minor class

Let \(X\) be uniform on \(V=\mathbb F_2^N\). A probe is an affine bit \(a_j(X)+b_j\), with \(a_j\in V^*\). A circuit has \(M\) probes and at most \(S\) unbounded-fan-in AND/OR gates in depth \(d\), above the probes. Input constants, wiring, and either polarity of a signal are available. Negations above the probes can be pushed to them by computing both polarities of each gate, at most doubling \(S\). No uniformity is assumed.

The binary matroid of the probes is the column matroid on the normals \(a_j\). Repeated normals, zero normals, and affine offsets are allowed. A family belongs to a fixed proper minor-closed class if there is a fixed binary matroid \(F\) that is absent as a minor of every probe matroid in the family.

## Statements

Let \(q:V\to\mathbb F_2\) be a quadratic with nondegenerate polar form. Subtract \(q(0)\) if necessary. Suppose there are independent directions \(u_1,\ldots,u_h\) such that
\[
  \#\{i:a_j(u_i)=1\}\le w\qquad (1\le j\le M),
  \qquad h,w\ge 1.
\]
For every fixed \(d\ge2\) and every circuit \(C\) as above,
\[
 \left|\mathbb E_X(-1)^{C(X)+q(X)}\right|
 \ \le\ A_d\exp\!\left(-\,\frac{c_d h}{w\,[\log(2+S+M)]^{d-1}}\right).
 \tag{1}
\]
The independent directions are a certificate of size \(Nh\) bits. Their independence and the \(M\) width inequalities can be checked by linear algebra on the given probe matrix. They are not extra inputs to \(C\). The theorem needs no efficient procedure for finding them.

If the probe matroid belongs to a fixed proper minor-closed class \(\mathcal M\) of binary matroids, there are such directions with \(h/w\ge c_{\mathcal M}\sqrt N\). For any fixed \(d\ge2\), exact computation of \(q\), or any fixed positive absolute correlation with \(q\), therefore requires
\[
 S\ \ge\ \exp\bigl(\Omega_{\mathcal M,d,\gamma}
          (N^{1/(2d-2)})\bigr)
 \tag{2}
\]
for correlation at least \(\gamma>0\). In (2) redundant probe occurrences are merged for the purpose of applying (1). For a regular probe matroid one can take \(h=N\) and \(w=O(\log(2+N))\), strengthening \(\sqrt N\) in the correlation exponent to \(N/\log(2+N)\). Both statements concern the matroid of the actual whole dictionary. They require no assumption on the matroid obtained by adjoining a derivative to it.

## From sparse directions to correlation

Write \(Uz=\sum_i z_i u_i\). For any \(b\in V\), the probes at \(b+Uz\) are \(w\)-local affine functions of independent \(z\)-bits. Their constants can depend on \(b\) at no cost in this restriction argument.

Here is the form of the switching argument used below. Given two depth-\(d\) circuits with the same locality bound \(w\) on \(m\) independent input bits, any Boolean combination of their outputs has correlation with full parity at most
\[
 A_d \exp\!\left(-\,\frac{c_d m}{w[\log(2+S+M)]^{d-1}}\right).
 \tag{3}
\]
The circuits may have different probe offsets. To obtain an alternating layered form, push signs to the leaves, unfold each single-output DAG to a formula, flatten adjacent gates of the same type, and pad short paths with unary gates of the appropriate type. The number of gates and leaf positions is polynomial in \(2+S+M\) for fixed \(d\). A separate layering of either circuit suffices. At the bottom, replace each affine literal by a width-\(w\) DNF or CNF whose top gate has the type of its parent. Flatten these top gates into the parents. At this point each original bottom AND/OR gate is a single width-\(w\) CNF or DNF. Its number of clauses may be large. The bound counts the number \(s\) of circuits in this collection and of gates above them. In particular \(\log(2+s)=O_d(\log(2+S+M))\).

Use Håstad's multi-switching lemma (Lemma 3.8) on all the current bottom formulas of the two circuits together. For a collection of at most \(s\) formulas of width \(t\), set \(p=1/(48t)\), \(L=\lceil\log_2(2s+2)\rceil\). On \(m'\) remaining bits, a random \(p\)-restriction has at least \(pm'/2\) live bits and admits a common \(L\)-partial decision tree of depth at most \(\lfloor pm'/4\rfloor\), except with probability at most
\[
 e^{-\Omega(pm')}+s\,2^{-\lfloor pm'/4\rfloor}.
\]
At each leaf of that tree, convert each bottom formula's depth-\(L\) tree into width \(L\) in the opposite normal form and merge into its parent. Thus one gate layer is removed and each leaf has at least \(pm'/4\) live bits. The number of current bottom formulas and gates above them is still at most \(s\). Average over the leaves according to their measure under the uniform live variables. The parity target on a leaf is parity of all live bits times a fixed sign. Each subsequent random restriction uses fresh randomness conditional on the current leaf; the averaging preserves the uniform expectation.

Apply this reduction \(d-1\) times, starting with width \(w\) and using width \(L\) on subsequent rounds. Only the two output formulas remain, with \(m''=\Omega_d(m/(w L^{d-2}))\) live variables. At the last step use \(p'=1/(10L)\) and the ordinary switching lemma (Lemma 3.3) on these two formulas. Except with probability \(\exp(-\Omega(p'm''))\), each has a decision tree of depth at most \(\lfloor p'm''/8\rfloor\), and at least \(p'm''/2\) variables survive. Computing both trees uses fewer queries than the number of live variables, so any Boolean combination of their outputs has zero correlation with parity. In the regime \(m/(wL^{d-1})\) larger than a sufficient depth-dependent constant, every multi-switch step has \(pm'\ge \Omega_d(L\,m/(wL^{d-1}))\). The factor \(s\) in its failure bound is absorbed into the exponential. The complementary regime is covered by increasing \(A_d\). This proves (3), including for mixed normal forms across the two circuits at a given round. [Håstad, Lemmas 3.3 and 3.8 and Theorem 3.1](https://www.csc.kth.se/~johanh/paritycorr.pdf)

To apply (3), let \(e(x)=(-1)^{C(x)+q(x)}\), \(\gamma_0=\mathbb E_x e(x)\), and let \(B\) be the polar form. For independent uniform \(x,\delta\),
\[
 \gamma_0^2=\mathbb E_{\delta,x} e(x)e(x+\delta),
 \qquad
 q(x)+q(x+\delta)=q(\delta)+B(x,\delta).
\]
Nondegeneracy of \(B\) and independence of \(u_i\) make \((B(u_i,\delta))_{i=1}^h\) uniform on \(\mathbb F_2^h\). Except for an \(\exp(-\Omega(h))\) fraction of shifts, at least \(h/3\) coordinates are active. For each such shift, write \(x=b+Uz\) with \(b,z\) uniform and independent, and condition on \(b\) and on the inactive coordinates of \(z\). The derivative of \(q\) is full parity on the active coordinates, up to a constant. The derivative of \(C\) is the XOR of two circuits to which (3) applies on those coordinates. Uniform averaging, then a square root, gives (1). The proof allows the polar form of \(q\) restricted to \(\operatorname{im}(U)\) to be zero.

There is also a one-copy Fourier argument that gives a weaker dependence on depth and sparsity. For every \(\xi\in\mathbb F_2^h\),
\[
 \mathbb E_{b\in V}\left(\mathbb E_{z\in\mathbb F_2^h}
  (-1)^{q(b+Uz)+\xi\cdot z}\right)^2=2^{-h}.
 \tag{4}
\]
Expand the square. The terms with \(z\ne z'\) contain the nontrivial character \(b\mapsto (-1)^{B(b,U(z+z'))}\), which averages to zero. The diagonal has \(2^h\) terms of value one. For any Boolean slice circuit \(C_b(z)=C(b+Uz)\), split its spectral inner product with \(q(b+Uz)\) at degree \(\lfloor h/4\rfloor\). By Cauchy-Schwarz and (4), the average contribution from low degrees is at most \(\sqrt{2^{-h}\sum_{i\le h/4}\binom{h}{i}}=\exp(-\Omega(h))\). On each slice expand the \(M\) probes into size \(O(2^w)\) normal forms and merge into the first AND/OR gates. The expanded circuit has depth at most \(d+1\) and size at most \(\operatorname{poly}_d(2+S+M)2^{O(w)}\). Tal's tail bound and Cauchy-Schwarz bound the contribution from high degrees by \(\exp(-\Omega_d(h/(w+\log(2+S+M))^d))\), up to a constant prefactor. This uses no correlation assumption on an individual slice and remains valid if a different circuit of the stated bound is chosen on each parallel slice. [Tal, Theorem 1](https://doi.org/10.4230/LIPIcs.CCC.2017.15)

## From binary matroid structure to directions

Write the dictionary over a basis of its span as \([I_r\mid D]\), where \(r=\operatorname{rank}(a_j:j\le M)\). The change of basis is an analysis coordinate change. It does not add gates to the model. The ambient dual directions corresponding to the rows have independent images under the \(r\) basis probes, and the remaining \(N-r\) coordinates can be taken in their common kernel.

Make a set system on the \(r\) rows, with one range equal to each column support. Consider any \(t\) ranges and let \(J\) be the selected columns of \(D\). Transposed row patterns on \(J\) are columns of the matrix obtained by contracting the basis columns outside \(J\) in the dual standard representation \([D^\mathsf T\mid I]\). They lie in a rank-at-most-\(t\) minor of the dual probe matroid. The dual of a fixed proper minor-closed binary class is another such class. By the growth rate theorem, at rank at most \(t\) its simplification has at most \(K_{\mathcal M}t^2\) elements. Over \(\mathbb F_2\), its elements are the distinct nonzero columns. The all-zero pattern adds one. Basis columns of \([I_r\mid D]\) can distinguish at most \(t\) extra rows, so the dual shatter function of the set system is at most \(K'_{\mathcal M}t^2\) for \(t\ge1\). Also the original class has at most \(O_{\mathcal M}(1+r^2)\) distinct column supports, including the empty support. [Geelen, Kung and Whittle, Theorem 1.1](https://www.math.uwaterloo.ca/~jfgeelen/Publications/kung.pdf)

The low-crossing matching theorem applied to the rows gives \(\lfloor r/2\rfloor\) disjoint pairs, with every column support splitting at most \(O_{\mathcal M}(\sqrt{r}+\log(2+r))\) pairs. For odd \(r\), leave one row out before applying the matching theorem. The direction of a pair is the sum of its two coordinate directions. It changes a probe exactly when the column support splits the pair. Distinct pairs give independent directions by disjointness. The \(N-r\) kernel directions can be added at no cost in width. Thus
\[
 h=N-r+\lfloor r/2\rfloor,\qquad w=O_{\mathcal M}(\max(1,\sqrt{r})),
 \qquad h/w=\Omega_{\mathcal M}(\sqrt N).
\]
This suffices even for \(r\le1\), using kernel directions alone for \(N\ge2\). Duplicate normals and the two possible offsets need at most \(2O_{\mathcal M}(1+N^2)\) distinct probes. This proves (2). [Csikós and Mustafa, Lemma 11](https://doi.org/10.4230/LIPIcs.SoCG.2021.28)

For a regular matroid, its dual is regular. The binary cycle space of the dual is the row space of the original probe matrix. Apply Knauer's logarithmic congestion basis theorem in terms of the cycle-space dimension \(r\); the cases \(r\le1\) have congestion at most one. Lift the basis rows to independent input directions, then adjoin kernel directions. This gives \(h=N\) and \(w=O(\log(2+r))\). No hypothesis of regularity of a larger matroid with the target added is used. [Knauer, Theorem 1.5](https://arxiv.org/abs/2609.02080)

The same regularity argument applies on any common subspace \(W\) of input directions for which \((a_j|_W)_j\) has a regular column matroid. It gives \(h=\dim W\) and \(w=O(\log(2+h))\), while the target in (1) is still the original quadratic on all \(N\) uniform bits. This includes dictionaries that become regular modulo any set of shared public linear forms. It covers codimension \(N-N^\epsilon\) when \(\dim W\ge N^\epsilon\), for fixed \(\epsilon>0\). The slice through zero may have zero polar rank.

Suppose instead that the dictionary matrix is \(A=B+E\) over \(\mathbb F_2\), where the columns of \(B\) give a regular matroid and \(\operatorname{rank}E\le c\). Start from a full basis of the ambient directions for \(B\) with width \(O(\log(2+N))\), as above. Divide that basis into disjoint blocks of \(c+1\) vectors. In each complete block choose one nonzero combination in \(\ker E^\mathsf T\) by rank-nullity. The resulting directions are independent. A probe of \(A\) sees a block direction exactly as the corresponding probe of \(B\) does, and any nonzero reading uses at least one of that probe's original support positions in the block. Thus \(h=\lfloor N/(c+1)\rfloor\) with width still \(O(\log(2+N))\). For example, \(c\le N^{1-\epsilon}\) permits stretched-exponential bounds at every fixed depth, even when \(c\) grows with \(N\).

An elementary quantitative consequence does not use the growth rate theorem. Suppose the dictionary omits the rank-\(k\) projective geometry \(\mathrm{PG}(k-1,2)\) as a minor, with \(k\ge2\). The column-support set system has VC dimension less than \(k\). If \(k\) rows were shattered, contraction of the other basis columns would give all nonzero patterns on these rows and hence the forbidden minor. The dual VC dimension is at most \(D_0=2^k-1\). Indeed, if \(2^k\) ranges were shattered in the dual, label them by the \(k\)-bit strings. The \(k\) row patterns equal to the individual bit positions of those labels would then be shattered in the primal. By the Sauer bound the dual shatter function is at most \((2t)^{D_0}\) for \(t\ge1\). The explicit bound of the same matching lemma gives width at most \(2r^{1-1/D_0}+\ln M\), with kernel directions as before. If \(S+M\le N^A\) for a fixed \(A\), then \(h/w\ge c_A N^{1/D_0}\), with \(c_A\) independent of \(k\). Substitution in (1) shows that any such circuit with fixed positive correlation must have a projective-geometry minor of rank at least
\[
 \log_2\ln N-\log_2\ln\ln N-O_{d,A,\gamma}(1).
\]
The class-dependent estimate (2) gives the stronger exponent when a fixed exclusion is known. [Csikós and Mustafa, Lemma 11 and its dual-shatter formulation](https://doi.org/10.4230/LIPIcs.SoCG.2021.28)

## An explicit total search family

Use the [width-three inner-product verifier](coset-depth-three.md). Its \(2n\) pins are \(x_1,\ldots,x_n,y_1,\ldots,y_n\); its \(2n\) free bits are \(a_i,r_i\), with \(a_i=x_i\wedge y_i\), \(r_1=a_1\), and \(r_i=r_{i-1}\oplus a_i\) for \(2\le i\le n\). There are \(4n\) variables, \(7n-2\) clauses, \(19n-8\) literal occurrences and a width-two primal tree decomposition. Evaluating the equations constructs a total selector in \(O(n)\) ordinary fan-in-two gates. Its unique extension has \(r_n=\sum_i x_i y_i\bmod 2\). This target has nondegenerate polar form on the \(2n\) pins.

In [SparsePinnedTriples](SparsePinnedTriples.lean), the unique extension gives exactly one full cover on each pin input. The coordinate for the fixed positive cycle triple of \(r_n\) is the bit \(r_n\), by the existing decoder. No Boolean gate is needed to read it. There are \(O(n)\) vertices and allowable triples. A multi-output flag selector in the model above must obey (2), even if gates are shared across flags. On a pin input where a putative selector returns a valid cover, that single flag is correct.

In [OrderedWitnessCut](OrderedWitnessCut.lean), put \(r_n\) in the most significant free position. The clear state-1 labels of the second pass have initial value \(1\), final value \(0\), and every adjacent \(1\)-to-\(0\) change is at an accepting index. The unique accepting index is \(j\). All labels at positions at most \(j\) are \(1\), since an earlier zero would imply an earlier downward change. All labels at positions greater than \(j\) are \(0\), since a later one would imply a later downward change. Thus the fixed clear layer at \(2^{2n-1}\) in the second pass reports exactly \(r_n\). The graph is described by the linear-size verifier and the phase convention, with a \(2n\)-bit local witness index plus \(O(1)\) phase and state bits, and \(2n\) pin bits. The expanded graph is exponential in \(n\). Fixing the state and local address bits projects the probe normals to pin coordinates and changes their offsets. Apply (2) to this projected dictionary. If the full dictionary contains the unit normals for every fixed address and state coordinate, then the projection is contraction of those elements, and membership in \(\mathcal M\) follows from membership for the full dictionary. Raw pin input coordinates used by the circuit are included as probes in this test.

For each fixed polynomial gate bound, the fraction of uniform pin inputs on which the entire cover is valid, or on which the whole cut block is coherent, is at most
\[
 \frac12 + O\!\left(\exp\!\left(-\Omega\!\left(\sqrt n/(\log n)^{d-1}\right)\right)\right),
\]
with constants depending on the class, depth and polynomial bound. For the cut, correctness means coherence across every layer of that block, with the prescribed endpoint constraints. The bound concerns one specified queried coordinate. The ordinary construction from a known selector has \(O(n)\) gates. This gives a family of treewidth two with a unique witness and the stated separation between ordinary and shallow selectors. [Selector-guided cut](ordered-cut-witness-search.md)

## Scope and finite Lean checks

The unrestricted prediction of a linear parity from an arbitrary affine dictionary is the prediction problem in BISS, and their Proposition 4.7 connects it to the unrestricted IPAP conjecture. Our use of independent directions relies on the existence of a large ratio \(h/w\), not merely a long representation of one parity. This hypothesis can fail for polynomial dictionaries. For \(M_0=32N\) independent uniform normals, Hoeffding's inequality and a union bound over all nonzero \(u\) show there is a dictionary where every nonzero \(u\) activates at least \(M_0/3\) probes. For any \(h\) independent directions, average probe width on these \(M_0\) columns is at least \(h/3\). Appending their pair sums preserves the obstruction and introduces short relations with only \(O(N^2)\) probes. Such dictionaries are outside the useful range of the direction criterion. The construction makes no claim that they compute or predict inner product. [BISS, §4.2](https://yuvalfilmus.cs.technion.ac.il/Papers/BISS.pdf)

The [Lean file](SparseDirectionFourier.lean) checks the finite autocorrelation and quadratic derivative identities used in (1), the unnormalized version of (4) for a general nondegenerate quadratic and for inner product, and the injectivity and column evaluations of matched directions. The asymptotic estimates, matroid-minor argument, switching proof and applications above are proved in this note using the cited primary results. The proof of the cut bound uses a fixed address.
