# Witness extraction by conditioning on shared rows

Partition the variables of a signed arithmetic circuit into groups \(G_i\). For a group \(i\), its promised inputs are the zero vector or a unit vector, a set \(A_i\) of size \(1+|G_i|\). Write \(q=\max_i |A_i|\). The domain is the full product \(\prod_i A_i\). A polynomial is set-multilinear in the groups here if each monomial uses at most one variable from each group, to exponent one, allowing some groups to be absent.

For a gate \(g\), let \(S_g\) be the set of groups appearing in its input subcircuit. Define a context set \(B_g\subseteq S_g\) in reverse topological order from the output toward the inputs. Start with \(B_{\rm out}=\varnothing\). For each binary gate \(g\) with children \(h_1,h_2\), pass \(B_g\cap S_{h_i}\) to child \(h_i\). At a multiplication also pass \(S_{h_1}\cap S_{h_2}\) to both children. At a shared child, take the union of the sets received from all parents. Put \(k=\max_g|B_g|\). The sets are computed from the directed acyclic gate graph and its group labels.

**Theorem.** For a division-free size-\(s\) circuit with addition, subtraction and multiplication, the unique set-multilinear polynomial agreeing with it on \(\prod_i A_i\) has a division-free circuit of size
\[
O\bigl(N+s(k+1)q^{2k}\bigr),
\tag{1}
\]
where \(N=\sum_i|G_i|\). The construction is uniform given the input circuit and groups. Its overhead is independent of the formal degree and of which formal monomials contain small supports or repeated variables. It therefore applies to arbitrary signed decision circuits under the stated context bound.

## Conditioning at shared gates

Let \(\ell_{i,u}\) be the polynomial equal on \(A_i\) to the indicator of state \(u\). For a unit-vector state it is the corresponding variable, and for the zero state it is \(1-\sum_{x\in G_i}x\). These are a basis for the affine polynomials on each group. Products over groups form a basis of set-multilinear polynomials, proving the uniqueness assertion. All \(\ell_{i,u}\) can be created once at cost \(O(N)\).

Store at each \(g\) the normalized set-multilinear polynomial for every cofactor with a fixed assignment \(\xi\) on \(B_g\). The polynomial for that cofactor uses only groups \(S_g\setminus B_g\). At an input gate the table consists of constants or the input variable.

At a multiplication with children \(h_1,h_2\), set \(T=(S_{h_1}\cap S_{h_2})\setminus B_g\). For each child \(h\), the given table fixes all of \(B_h\). The entry needed at the parent for a fixed assignment on \(B_g\cup T\) fixes only \((B_g\cup T)\cap S_h\subseteq B_h\). Interpolate the other groups of \(B_h\) using their \(\ell\) polynomials to obtain these child entries. Construct all such entries for this parent edge together. Their total cost is \(O((k+1)q^{|B_h|})\), by enumerating each full child assignment once and summing its term into the appropriate partial-assignment entry.

For each parent context \(\xi\), sum over assignments \(\tau\) to \(T\). For each \(\tau\), multiply the two child entries selected by \((\xi,\tau)\) and the product of the corresponding \(\ell_{i,\tau_i}\) over \(i\in T\). The two entries involve disjoint remaining groups because all shared groups are in \(B_g\cup T\). The factors supplying the indicators on \(T\) are also on different groups. Thus the parent cofactor remains set-multilinear and agrees on its promised inputs. There are at most \(q^{|B_g|+|T|}\le q^{2k}\) terms over all \(\xi\). Addition and subtraction can use the same partial interpolation with \(T=\varnothing\), followed by their respective operations on entries. Source tables are retained under sharing, so the bound sums over actual gates and edges rather than paths in the graph.

The one-product conditioning identity is the same operation used to separate intersecting child scopes in knowledge compilation. The circuit bound here follows by propagating contexts and reusing both full and partial tables at gates of an arbitrary signed circuit. It allows any number of repeated uses inside one group. For instance, \(\prod_{i=1}^m X_i^b+X_1^{b+1}-X_1^b\) on the binary cube has context width one for any \(b\ge2\), despite having repeated variables on the whole minimum witness and formal monomials on a smaller support. A small intersection at each product on its own gives a different condition, as shown below. [Darwiche and Marquis, *A Knowledge Compilation Map*](https://arxiv.org/abs/1106.1819)

## Bounded-degree perfect matching on the one-hot promise

Let \(G\) be a fixed bipartite graph with \(m\) left and \(m\) right vertices, with one input variable per allowed edge. Groups are the edge sets at the left vertices. Suppose a circuit agrees with perfect-matching decision only on the one-hot product domain. Its normalization from (1), projected to total degree \(m\), is the weighted perfect-matching polynomial of \(G\). Indeed the coefficient for a monomial choosing one edge on every row is the inclusion-exclusion sum of Boolean evaluations on its subassignments. Every assignment omitting one row has value zero, so that coefficient is the value when all \(m\) chosen edges are present. It is one exactly for a perfect matching. Ordinary homogeneous extraction costs \(O((m+1)^2)\) per gate by truncated convolution.

For each \(n\), a degree-three bipartite graph \(G_n\) with \(m=2n^2-n\) vertices on each side has a projection from its matching polynomial to the \(n\times n\) permanent. Split each old left vertex \(i\) into copies \(L_{i,1},\ldots,L_{i,n}\), and each old right vertex \(j\) into \(R_{j,1},\ldots,R_{j,n}\). The old edge \(ij\) now joins \(L_{i,j}\) to \(R_{j,i}\). For each left-vertex family add \(n-1\) dummy right vertices, with dummy \(a\) adjacent only to copies \(a\) and \(a+1\). Do the symmetric construction for each right-vertex family with dummy left vertices. Any perfect matching covers all the dummy vertices and hence uses exactly one original edge per copy family. These edges form a perfect matching of the old complete bipartite graph. Conversely, given one old chosen edge per family, exactly one path completion covers the remaining copies with the dummies. In order along the path, the dummies before the chosen copy use their left neighbors, and the dummies after it use their right neighbors. Substituting one for all dummy-edge variables therefore preserves weights and gives the permanent.

Every group of \(G_n\) has size at most three. Over any fixed field of characteristic other than two, (1) and the permanent bound imply, for decision circuits on this one-hot promise,
\[
\log(s+2)+O\bigl(k+\log(m+2)\bigr)\ \ge\ c(\log(m+2))^{4/3}
\]
for some constant \(c>0\) and large \(m\) in the family. In particular polynomial-size circuits require \(k=\Omega((\log m)^{4/3})\). With the complete bipartite graph and no degree-reduction gadget, \(q=n+1\) would instead give a term of order \(k\log n\). The same normalization and extraction apply to directed Hamiltonian-cycle decision with rows given by outgoing edges. For the complete directed graph, the Hamiltonian-cycle bound in characteristic two as well gives \(k=\Omega((\log n)^{1/3})\) for polynomial-size circuits. The arithmetic lower bounds are Theorem 1.1 of [*VP ≠ VNP over every field*](https://hexagonmath.org/pdf/2611.00954v1#page=2).

## A sharp failure of local product overlap

On the entire one-hot product domain of \(G_n\), perfect matching is equivalent to the edge-cover test that every vertex has at least one present incident edge. The promised graph contains at most \(m\) edges. Covering the left side uses exactly \(m\), and covering the right side then uses each right vertex exactly once. The edge-cover test has a linear-size signed arithmetic circuit in which one child of every product depends on at most one variable. To add an incident-edge clause with variables \(x_1,\ldots,x_r\) to a current product \(A\), compute
\[
A-\bigl(\cdots((A(1-x_1))(1-x_2))\cdots(1-x_r)\bigr).
\]
This is the product of \(A\) and the Boolean test that at least one of the \(x_j\) is present. Implement each intermediate \(B(1-x_j)\) as \(B-Bx_j\), so each multiplication has the input \(x_j\) as one child. The update uses the same \(A\) gate in both terms and increases the size by \(O(r)\). The local intersection of group scopes at a product never exceeds one. The total degree is at most twice the number of graph edges. Every formal monomial also covers all vertices because the whole product formally vanishes when all edges at any given vertex are set to zero.

The normalization of this skew circuit still has a hard top layer. Thus an upper bound like (1) in terms of the largest local overlap alone, even for local overlap one and polynomial total degree, is impossible under the cited permanent bound. The context parameter measures the accumulation of conditions through the circuit, including the union over parents at a shared gate.

The finite conditional product identity and the unique completion of one split path are checked in Lean. The circuit construction, degree extraction, and size conclusions are written proofs. [Lean](WitnessRowConditioning.lean) · [Axiom audit](witness-row-conditioning-audit.log)
