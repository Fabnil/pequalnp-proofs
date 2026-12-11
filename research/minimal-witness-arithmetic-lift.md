# Arithmetic extraction from minimum Boolean witnesses

Let \(P\in K[X_1,\ldots,X_N]\) be computed by a size-\(s\) division-free arithmetic circuit over a field \(K\). Fix \(1\le d\le N\). Write \(W(\alpha)=\{i:\alpha_i>0\}\) and \(R(\alpha)=\{i:\alpha_i\ge2\}\) for the support and repeated variables of the monomial \(X^\alpha\). Assume \(|W(\alpha)|\ge d\) for every nonzero coefficient of \(P\). Define
\[
L_d(P)=\sum_{|W|=d}P(\mathbf1_W)\prod_{i\in W}X_i .
\]
Suppose a family \(\mathcal S\subseteq 2^{[N]}\) contains \(R(\alpha)\) for every nonzero coefficient with \(|W(\alpha)|=d\). Then \(L_d(P)\) has a division-free arithmetic circuit of size at most
\[
O\left((d+1)^2\sum_{S\in\mathcal S}3^{|S|}(s+|S|+1)\right).
\]
The construction is uniform given the list \(\mathcal S\). In particular, if there are at most \(t\) distinct repeated variables in any monomial with \(d\)-element support, the size is \(O((d+1)^2(s+t+1)(1+3N)^t)\). The exponent of a repeated variable can be unbounded, and the monomials with larger support have no repetition constraint.

## Extracting the minimum support layer

Let \(C_i\) be the linear operator
\[
C_i f=(1-X_i)f|_{X_i=0}+X_i f|_{X_i=1}.
\]
It replaces a positive exponent of \(X_i\) by one while leaving the zero exponent unchanged. Put \(D_i=C_i-I\) and \(D_S=\prod_{i\in S}D_i\), with the empty product the identity. Operators at distinct variables commute. On \(X^\alpha\), \(D_S\) is zero unless \(S\subseteq R(\alpha)\). If \(S\subseteq R(\alpha)\), it gives
\[
\prod_{i\notin S}X_i^{\alpha_i}\prod_{i\in S}(X_i-X_i^{\alpha_i}).
\]
Every term here has support \(W(\alpha)\). If this support has size \(d\), a degree-\(d\) term occurs precisely when \(S=R(\alpha)\), taking \(X_i\) from every difference. That term is \(\prod_{i\in W(\alpha)}X_i\) with coefficient one. Supports larger than \(d\) contribute zero to degree \(d\). Consequently,
\[
\left[\deg=d\right]\sum_{S\in\mathcal S}D_S P
=\sum_{\alpha:\,|W(\alpha)|=d}[X^\alpha]P\,\prod_{i\in W(\alpha)}X_i
=L_d(P).
\]
The last equality follows because on \(\mathbf1_W\) the surviving supports are subsets of \(W\), and the minimum support hypothesis makes them equal \(W\) when \(|W|=d\).

Each \(D_S\) expands into at most \(3^{|S|}\) evaluations of \(P\) with specified coordinates set to zero or one, multiplied by products of at most \(|S|\) factors chosen from \(X_i,1-X_i,-1\). This gives the circuit before homogeneous extraction. At each gate track its homogeneous components up to degree \(d\). Addition and subtraction act componentwise, and multiplication uses truncated convolution. The overhead is \(O((d+1)^2)\) independently of the degree of the original circuit. This gives the size estimate in any characteristic. For \(|R(\alpha)|\le t\), the family of all sets of size at most \(t\) has weighted sum \(\sum_{j\le t}\binom Nj3^j\le (1+3N)^t\).

If all relevant repeated variables lie in one fixed set \(J\), one can apply \(C_J=\prod_{i\in J}C_i\) directly before extracting degree \(d\). This costs \(2^{|J|}\) evaluations of \(P\), with corresponding products of literals. It accommodates arbitrary repetition patterns within \(J\).

## Matching and Hamiltonian cycle

For an \(n\times n\) bipartite graph use \(N=n^2\) edge variables and \(d=n\). Suppose \(P\) agrees with the perfect-matching decision predicate on Boolean inputs with exactly \(n\) edges. Suppose also that \(P\) vanishes **as a polynomial** whenever all variables of any one row are set to zero. Then every monomial meets all rows and has support of size at least \(n\). Since a graph of exactly \(n\) edges has a perfect matching precisely when those edges form a permutation, \(L_n(P)=\operatorname{perm}_n\). Vanishing when a column is zero is a further sufficient condition to ensure that even the individual monomials of size-\(n\) support are on perfect matchings. Under both vanishing hypotheses it suffices to bound repetitions only on actual perfect matchings.

For directed Hamiltonian-cycle decision the same row-vanishing hypothesis gives minimum support \(n\). Agreement on Boolean inputs with exactly \(n\) edges gives \(L_n(P)=\mathrm{HC}_n\). Alternatively assume every monomial support contains a directed Hamiltonian cycle, in which case the repetition hypothesis need only cover actual Hamiltonian cycles. The latter support condition follows for the ordinary arithmetization of a correct negation-free Boolean circuit, with AND mapped to multiplication and OR to \(a+b-ab\). Indeed, for a set \(W\) without a witness, evaluate at \(\mathbf1_W\). At every gate that evaluates to zero, the polynomial obtained by setting the variables outside \(W\) to zero is identically zero. An AND has a zero child, and an OR has two zero children. Hence the output polynomial is zero after this restriction and cannot have a monomial supported in \(W\). The transfer theorem also permits signed circuits that satisfy the formal support hypothesis by other means.

By the published arithmetic circuit lower bound for the permanent in characteristic other than two and for Hamiltonian cycle in every characteristic, the corresponding lift circuit satisfies
\[
  \log(s+t+2)+O((t+1)\log(n+2))\ \ge\ c(\log n)^{4/3}
\]
for each fixed characteristic and sufficiently large \(n\). Thus an arithmetic lift with polynomial size and the formal support condition has some monomial on a minimum support in which \(\Omega((\log n)^{1/3})\) distinct variables are repeated. When \(t=o((\log n)^{1/3})\) the lift size is \(\exp(\Omega((\log n)^{4/3}))\). With a single fixed set \(J\) of possible repeated variables, the analogous tradeoff has \(|J|+O(\log n)\) in place of \(O((t+1)\log n)\). These conclusions use Theorem 1.1 of [*VP ≠ VNP over every field*](https://hexagonmath.org/pdf/2611.00954v1#page=2). Its model uses formal arithmetic circuits, with the quantitative statement recorded in the [published Lean statement](https://github.com/anthropics/formal-math/blob/db8472ee0fe3ebea21765160a6e3a04f5eaba4c5/vp-vnp/Statement.lean#L36-L41).

On the [ordered quantified source](ordered-quantified-probes.md), take the pin field to be the edge-incidence matrix and the one existential block to encode a proposed cycle. The verifier tests the indicated cycle and its edges in polynomial time. The [ternary quartic compiler](ternary-quartic-polynomial-width.md) with [rank-one preparation](ternary-quartic-rank.md) gives one explicitly specified safe graph for each \(n\) with constant physical width, a polynomial-length clock address and a degree-four decoder over \(\mathbb F_3\). At its probe all non-edge address bits are fixed. Positive inputs reach the queried state from the start, and negative inputs have a suffix from that state to the taboo set. Restricting any arithmetic cut circuit at this literal probe costs only constant substitutions. The size and repetition tradeoff then applies whenever this restriction to the edge variables has the formal minimum-support property. The ordinary Boolean cut model by itself supplies only the values at Boolean inputs. The same transfer holds for matching with its polynomial-size verifier, using fields of characteristic other than two.

## Why support alone cannot suffice

Consider the formal polynomial
\[
P(X)=\left(\prod_{i=1}^n\sum_{j=1}^n X_{ij}\right)
     \left(\prod_{j=1}^n\sum_{i=1}^n X_{ij}\right).
\]
It has a size-\(O(n^2)\) arithmetic circuit and formally vanishes when any row or column is set to zero. It agrees with perfect-matching decision on Boolean supports of size \(n\) or smaller. Each support of \(P\) of size \(n\) is a matching, and its monomial is the square of the matching monomial, with coefficient one. Thus \(L_n(P)\) is the permanent with \(t=n\). In particular formal support and Boolean correctness just on the minimum layer do not admit a general polynomial-overhead extraction. Separately, the polynomial \(\prod_{i=1}^d X_i+X_1^{d+1}-X_1^d\), for \(d\ge2\), gives the same Boolean decision as the first term and has a squarefree monomial on its only \(d\)-element support. Its degree-\(d\) homogeneous part still contains \(-X_1^d\). This shows why the hypothesis on smaller formal supports matters.

Jukna's [read-\(k\) Boolean circuits](https://arxiv.org/abs/2207.08701) measure the largest individual exponent in at least one witness monomial of an AND/OR circuit interpreted using multiplication and addition. Here the repetition budget is the number of distinct repeated variables in every contributing monomial on the minimum support layer of a formal lift. The cap operators extract its aggregate coefficient, including cancellations. The circuit-size lower bound uses the quoted arithmetic result. Lean checks the degree-\(d\) contribution of each correction and its equality to Boolean evaluation after summing the coefficients of minimum supports. The implementation bound and graph transfer are written proofs. [Lean](WitnessMultiplicity.lean) · [Axiom audit](witness-multiplicity-audit.log)
