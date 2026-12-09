# Polynomially bounded witness sets as a single opaque affine space

Let \(V(x,w)\) be a Boolean verifier on \(q\)-bit witnesses, and suppose there are at most \(s\) accepting witnesses \(X_x\) for every \(x\). The bound \(s\) is public. There is a deterministic polynomial-time transformation to a verifier whose support for every \(x\) is a **linear** subspace of \(\mathbb F_2^{sq+1}\) of dimension exactly \(|X_x|\). Each transformed membership test uses at most \(s\) nonadaptive membership calls to \(V\) and polynomial work in \(s+q\). The parity-one slice is empty exactly when \(X_x\) is empty. Otherwise it is one affine space of dimension \(|X_x|-1\). The reduction does not compute or take as input the original witnesses.

The algebraic tool is the parity-extended binary BCH syndrome of a sparse support. Sublinear syndrome decoding is known, including in the set-reconciliation construction of Dodis, Ostrovsky, Reyzin and Smith. The use here is to recognize the **image of the whole subset space under a linear map** by decoding a putative image point and testing a short list of original witnesses. [Bose–Ray-Chaudhuri](https://doi.org/10.1016/S0019-9958(60)90287-4) · [BCH decoding of sparse sets, Appendix E](https://www.cs.bu.edu/~reyzin/papers/fuzzy.pdf)

## The syndrome subspace

Construct a common representation of \(K=\mathbb F_{2^q}\), identifying field elements with \(q\)-bit strings. Shoup's deterministic construction of irreducible polynomials has polynomial running time at the fixed base field \(\mathbb F_2\). All polynomial computations below are in this known field. Handle \(q=0\) by the one possible witness, and \(s=0\) by the constant zero subspace. If needed replace \(s\) by \(\min(s,2^q)\). [Deterministic field construction](https://www.shoup.net/papers/detirred.pdf)

For each field element \(w\), set

\[
v(w)=(1,w,w^3,\ldots,w^{2s-1})\in \mathbb F_2\oplus K^s.
\]

This ambient space is binary of dimension \(sq+1\). For a set \(B\) let \(\sigma(B)=\sum_{w\in B}v(w)\). From \(\sigma(B)\) one knows \(P_0=|B|\bmod 2\) and all odd power sums \(P_j=\sum_{w\in B}w^j\) through \(2s-1\). The missing positive even sums are recovered by \(P_{2j}=P_j^2\). In particular zero is a valid field element representing a witness. Its presence is distinguished by the parity coordinate even though it contributes nothing to the positive powers.

The first \(b\) moments \(P_0,\ldots,P_{b-1}\) of \(b\) distinct field elements are a Vandermonde matrix applied to the coefficients. This matrix is invertible. Since the compressed encoding recovers the first \(2s\) moments for all binary linear combinations, any list of at most \(2s\) distinct columns \(v(w)\) is binary linearly independent. In particular \(\sigma\) is injective on all subsets of size at most \(s\), by taking the symmetric difference of two colliding subsets. [Lean moment uniqueness and Frobenius](SparsePowerMoments.lean) · [Audit](sparse-power-moments-audit.log)

For the actual witness set \(X=X_x\), define

\[
L_X=\operatorname{span}_{\mathbb F_2}\{v(w):w\in X\}.
\]

This has dimension \(|X|\). Its points are exactly the syndromes of all subsets of \(X\). The first coordinate is a nonzero linear functional on \(L_X\) whenever \(X\ne\varnothing\), since it has value one on every generator. This proves the assertion about the parity-one slice. Its fixed first coordinate can be omitted for a verifier on \(sq\) bits.

## A deterministic decoder using only the short syndrome

Given a candidate binary vector, first recover its full \(2s\) moments as above. For \(\ell=0,\ldots,s\), in increasing order, seek a monic polynomial \(D_\ell(t)=t^\ell+\sum_{i<\ell}c_it^i\) satisfying

\[
P_{j+\ell}+\sum_{i<\ell}c_iP_{j+i}=0
   \quad\text{for }0\le j<2s-\ell.
\]

Use deterministic Gaussian elimination, and take the first feasible \(\ell\) and a canonical solution of its system. If none is feasible, reject. At \(\ell=0\) feasibility simply requires that all \(P_j\) vanish.

For the syndrome of a genuine \(B\) of size \(b\le s\), its locator \(D_B(t)=\prod_{w\in B}(t-w)\) is feasible, because the left side is \(\sum_{w\in B}w^jD_B(w)\). For any feasible degree \(\ell\le b\), there are at least \(b\) equations. The first \(b\), by the Vandermonde argument, force \(D_\ell(w)=0\) for all \(w\in B\). A monic polynomial with these roots has degree at least \(b\). Hence the least feasible degree is \(b\) and its locator is unique. The empty subset uses \(D_0=1\). [Lean for the locator over distinct points](SparsePowerMoments.lean)

Test whether the resulting polynomial divides \(t^{2^q}-t\). Modular repeated squaring computes the test without expanding that high-degree polynomial. The divisibility condition guarantees distinct roots, all in \(K\). To find them deterministically, split each remaining factor according to the trace bits \(\operatorname{Tr}(\beta_i t)\), using a public binary basis \(\beta_1,\ldots,\beta_q\) of \(K\). Compute those trace polynomials modulo the factor by repeated squaring and use polynomial GCDs for the zero and one cases. These trace bits separate distinct roots. The absolute trace is nonzero since its polynomial has degree \(2^{q-1}<2^q\) and nonzero leading coefficient. For any nonzero difference of roots, multiplication by that difference is invertible, so some basis trace detects it. Thus after \(q\) rounds every factor is linear. This requires only polynomially many field operations in \(s,q\).

Re-encode the recovered roots and check that their syndrome matches the candidate. This makes the decoder sound on unrestricted candidate vectors, including ones that were not obtained from any small subset. It either reports the unique possible set of at most \(s\) roots or rejects. To decide membership in \(L_X\), query \(V(x,w)\) on each recovered root and accept exactly when all are accepted. The root list is computed before any raw queries. For the affine slice, also require the parity bit to be one. All oracle calls are made on original \(q\)-bit witnesses.

The length \(sq+1\) is close to optimal for an injective universal subset syndrome. Counting alone gives length at least \(\log_2\sum_{j\le s}\binom{2^q}{j}\ge s(q-\log_2 s)\). This lower bound concerns the encoding of every sparse subset, regardless of verifier. It does not apply to a transformation that deliberately does not preserve those subset identities.

The \(s\)-read bound is optimal for any membership transformation whose output is a nonempty affine space of dimension exactly \(|X|\) on every \(s\)-sparse source. Each output membership tree of depth \(d\) has a multilinear representation of degree at most \(d\), so their sum represents the output cardinality with the same degree. Restrict the source to \(s\) free bits and fix the rest to zero. The count is then \(\prod_{i=1}^s(1+x_i)\), of exact degree \(s\). The argument uses no injection requirement and has no output-arity term. The parity-one output has count zero at weight zero and \(2^{j-1}\) at weight \(j>0\). On \(r\) free bits its top coefficient is \((1-(-1)^r)/2\); taking the largest odd \(r\le s\) gives \(d\ge s-1\). [Lossless encodings and constant-cardinality barriers](fixed-cardinality-affine-barrier.md)

There is also an arity lower bound for arbitrary dimension-preserving transformations. For \(N=2^q\) source points, every coefficient of degree exactly \(s\) in the cardinality polynomial is one. This follows by taking the preceding restriction separately on each \(s\)-subset of coordinates. A depth-\(d\) membership tree has degree-\(s\) coefficient mass at most \(2^s\binom ds\), by the usual decision-tree expansion and the degreewise Pascal induction. With \(r\) output bits, summing over the \(2^r\) output points gives
\[
2^r\,2^s\binom ds\ \ge\ \binom{N}{s}.
\]
For \(s\le d\le N\), it follows that \(r\ge s(q-\log_2 d-1)\). This gives the leading-order optimum \(sq(1-o(1))\) when \(d\) is polynomial in \(q\) and \(s\) and \(\log s=o(q)\). At the optimal locality \(d=s\), the same bound places the construction within \(s\log_2 s+s+1\) bits of optimal arity.

For the parity-one slice, let \(t\) be the largest odd integer at most \(s\). Use only \(t\) odd-power field coordinates and set the input parity bit to one rather than outputting it. Every odd subset has size at most \(t\), and \(s\le 2t\) keeps the at-most-\(s\) columns independent. The slice has width \(tq\) and uses \(t\) reads. Its count on every \(t\)-coordinate restriction is \(\bigl(\prod_i(1+x_i)-\prod_i(1-x_i)\bigr)/2\), with leading coefficient one. The same argument gives the corresponding arity bound with \(t\) in place of \(s\). [Lean degree-slice coefficient mass](TaggedDegreeMass.lean)

## Consequences for bounded ambiguity and ordinary cuts

Let \(\mathcal A_1\) be the class of decision languages with a polynomial-time verifier whose support on each input is empty or one binary affine space. For \(s\) polynomial in the input length the parity-one verifier above proves

\[
\mathsf{FewP}\ \subseteq\ \mathcal A_1\ \subseteq\ \mathsf{NP}\cap\mathsf{SPP}.
\]

All steps relativize: root decoding uses no source oracle, and the checks on the roots use the same oracle verifier. Consequently on the computable affine-slice oracle from the accepting-count separation, \(\mathcal A_1^A\) properly contains \(\mathsf{FewP}^A\). The separating language itself is not even decidable by a bounded-error randomized polynomial-time machine with adaptive access to a fixed \(\mathsf{Few}^A\) language. [Affine flag characterization](affine-flag-address.md) · [Adaptive relative separation](affine-adaptive-few-oracle.md)

The linear version, which always contains zero, encodes the exact accepting count as a dimension. This permits a readout for a \(\mathsf{Few}\) computation (a deterministic predicate of its polynomially bounded accepting count) without requiring a bounded-ambiguity verifier for the predicate itself. A joint affine-dimension evaluator on the promise can therefore evaluate any such count predicate. In particular when \(s=1\), dimension already distinguishes the zero-versus-one promise. That special case reduces with unchanged witness arity by first testing the known dummy \(0\), then adjoining it if it is unmarked: the resulting support is a singleton on no inputs and a line on yes inputs. The logarithm of its size is the desired bit. No such fixed-rank argument is needed.

The all-affine cut can read the original witness list, rather than an arbitrary encoded point. On an explicitly supplied affine basis of the true support, decode each vector. The union of the decoded subsets is \(X\). Otherwise the span of those basis vectors would omit the column of a missing witness, by independence. For the parity-one variant use the same reasoning: its linear span is \(L_X\), since it includes every generator. The decoding-and-union rule is a deterministic polynomial-time property of a known trial support. Ask for a bit of the sorted decoded list at one public midpoint. Thus a \(g\)-gate cut gives each such Boolean data-bit function with at most two constants added, and the whole explicit list in parallel by using the corresponding queries. [Arbitrary-property cut probes](arbitrary-property-apex-order.md)

Locality at the level of the signed clock can also stay \(s\). Verify the largest trial subspace from its candidate basis. Decode all its basis vectors first and collect the union of all recovered witnesses. Reject before querying if the union has size over \(s\) or if any vector cannot be decoded. Otherwise test every distinct recovered witness once. This is exact on the promised source: all basis syndromes are in the support if and only if they decode to subsets of \(X\), and a fully positive basis proves containment by affine closure. The maximum rank of a candidate subspace can be capped at \(s\), so a chain of its frame increments uses at most \(s+1\) points in the encoded ambient space. This gives \(O((s+1)(sq+1))\) address bits using padded increment unranking, and \(s\) nonadaptive reads per slot. This bound is for the affine-span representation. Direct clocks on an explicitly bounded number of marked points can use fewer address bits when no affine output is required.

## Boundary of the sparse decoder

Changing the promise to unboundedly many original witnesses keeps the abstract span linear, but a putative image point can then require a subset above the decoding radius. Enumerating an accepting subset as an additional witness gives a short certificate for span membership. Its relation on the augmented variables need not be affine. The obstruction to using this step for general SAT is exactly local membership in the span, not closure of the abstract span under addition. Any exact syntax-free compilation that preserves nonemptiness for arbitrary source supports with an always-valid affine output has an exponential degree budget in the source arity. [Raw-membership compiler barrier](affine-support-query-degree.md)
