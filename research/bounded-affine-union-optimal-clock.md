# Optimal-order addresses for any fixed number of opaque affine components

Fix \(k\ge1\) and \(h\ge0\). The membership oracle on \(\mathbb F_2^q\) marks

\[
Y=S\setminus K,\qquad S=\bigcup_{i=1}^{m} C_i,\quad m\le k,
  \qquad K=\bigcup_{j=1}^{h}K_j.
\]

The affine spaces \(C_i\) are hidden. The affine spaces \(K_j\) are public, and any of the sets can be empty. There is a uniform deterministic signed word with \(O_{k,h}((q+1)^2)\) address bits and \(O_{k,h}(q+1)\) nonadaptive raw reads per letter. Each prefix height is zero or one and the final height is \([Y\ne\varnothing]\). Given any polynomial-time Boolean property of the canonical explicit description of \(Y\), the same bounds hold for its bit, using zero as the default on the empty support. The extra decoder work is polynomial in \(q\) and the time to evaluate the property, for fixed \(k,h\). Neither the component count nor the equations, offsets or directions of the true components are supplied.

The address order is sharp at linear locality even when the holes are empty. A subfamily of single affine supports already forces \(\Omega(q^2)\) address bits. The prior general upper bound \(O_k(q^{k+1})\) follows a chain of trial unions. Here intersecting shifted supports can increase the number of affine pieces. The induction instead decreases the number of direction types obtainable by intersection. [Raw-local address lower bound](affine-flag-address.md) · [Prior all-flags compiler](affine-union-feature-inverse.md)

## Hidden direction types and the induction parameter

Use \(p\) hidden primitive linear spaces \(V_1,\ldots,V_p\). A component of type \(I\), a nonempty subset of \([p]\), has direction \(V_I=\bigcap_{i\in I}V_i\). Multiple components can share a type or have the same direction with different types. The **type budget** is the cardinality of the family of nonempty unions of active types,

\[
\mathcal C=\left\{\bigcup_{j\in J} I_j:\ \varnothing\ne J
  \subseteq \{\text{current components}\}\right\}.
\]

We prove a compiler for promises with fixed \(p\), at most \(m\) current components, \(h\) public holes and \(|\mathcal C|\le r\). These four bounds are public. The primitive spaces, the components and their types are only used in the correctness proof. Initially give each of the at most \(k\) components its own primitive direction and singleton type. One can use \(p=m=k\) and \(r=2^k-1\). If \(r=0\) the support is empty and the word is idle.

Induction is on \(r\), uniformly for every \(m,h\). The number of components and public holes in a recursive call can increase to constants depending on the current parameters. Every recursive call will decrease \(r\). The large constants in the resulting decoder do not depend on \(q\).

## Trial codes and a public direction cluster

A trial \(T=\bigcup_i A_i\) consists of at most \(m\) nonempty affine spaces. Its visible part is \(T\setminus K\). Use the minimum number of trial arms and one canonical cover of that cardinality, modulo equality outside \(K\). Such a code is computable and verifiable in deterministic polynomial time. Apply the bounded-union canonicalization algorithm to the explicit host \(T\cup K\), with the public \(K_j\) included unchanged in each proposed output cover. Try each number of additional pieces from zero through \(m\). They may be taken inclusion-maximal inside the host, since enlarging a piece within the host preserves its covered set outside \(K\). The finite quotient search for maximal affine subsets therefore still applies. In its coverage check the fixed \(K_j\) are just given affine candidates, with fixed directions and offsets. Take the least code among the tuples with the minimum count. This reasoning also permits an explicit host with any other fixed number of input pieces. [Bounded-cover canonicalization](affine-union-gray-cuts.md)

The trial code takes \(O_{m,h}((q+1)^2)\) bits, including the increasing cardinality \(|T\setminus K|\) as its first field. Compute the cardinality by inclusion–exclusion on the explicit affines. Test \(T\setminus K\subseteq Y\) using a constant-bias hitting list on every trial arm, querying sampled points outside \(K\). A missed point in an arm outside \(K\) and outside \(S\) witnesses a whole nonempty flat of relative codimension at most \(m+h\) consisting of misses. For each true component and public hole use one defining equation violated at that point. A sufficiently small constant-bias list hits the flat. This costs \(O_{m,h}(q+1)\) reads for every trial. [Explicit constant-bias lists](https://eccc.weizmann.ac.il/report/2017/041/) · [Lean missing-flat lemma](AffineGapFlat.lean)

Write \(L=m(m-1)\) and \(b_0=\lfloor\log_2(h+1)\rfloor\). Pick a constant \(d\) such that

\[
d>(p+1)L+b_0,\qquad 2^{d-L-m}>2h+1.
\tag{1}
\]

Set \(c=d+\lceil\log_2(2m+h+1)\rceil\) and \(a=c+hc\). Start the cluster at a trial arm of largest dimension and let \(U\) be its direction. As long as an outside arm has \(\operatorname{codim}_U(U\cap\operatorname{dir}A_i)<a\), include it and replace \(U\) by that intersection. Choose every tie deterministically. Each step loses fewer than \(a\) dimensions. The union \(F\) of the clustered arms is \(U\)-periodic.

If the cluster contains all arms, the trial has bounded period codimension in its own affine hull. In fact every arm has dimension at most the starting dimension, and the final \(U\) is common to all. After quotienting by \(U\), each direction has dimension at most \((m-1)(a-1)\). Add at most \(m-1\) offset differences to bound the ambient affine hull dimension. Call this the small trial case. Its constant bound is \(c_0=m(m-1)(a-1)+m-1\).

Otherwise call the trial large and choose \(b\in(T\setminus F)\setminus K\). It exists by minimality of the trial cover, and can be found by prefix search and constant-size inclusion–exclusion. Refine \(U\) by intersecting each hole direction whose positive codimension in the running \(U\) is less than \(c\). Repeat until every hole direction either contains the refined \(U\) or has relative codimension at least \(c\). The total loss is at most \(h(c-1)\), and every outside trial arm still has relative codimension at least \(c\).

Choose a \(d\)-dimensional \(D\le U\) disjoint in direction from every outside trial arm and every far hole. Also require \(b+D\) to avoid each outside trial arm not containing \(b\). For an outside arm containing \(b\), direction disjointness ensures it meets \(b+D\) just at \(b\). These requirements can be met greedily. With current span of dimension \(t<d\), exclude the sums of that span with the forbidden directions or translated affine flats inside \(U\). There are at most \(2m+h\) such flats. Each has codimension at least \(c-t\), and their total fraction is less than one. Find the next vector by prefix search using explicit affine inclusion–exclusion. Since \(b\notin F\) and \(D\) preserves \(F\), the \(D\)-orbit of \(b\) meets \(T\) exactly at \(b\). Each public hole is now either \(D\)-periodic or meets each \(D\)-orbit in at most one point.

## An anchor deletes a type from all erosion queries

The whole tile of a large trial is idle unless

\[
T\setminus K\subseteq Y,\qquad
b+d'\notin Y\quad(0\ne d'\in D).
\tag{2}
\]

The tests pass when \(Y=T\setminus K\); the raw query list has linear size. Since \(b\in Y\), some actual affine component \(C_*\) contains \(b\). Fix its type \(I_*\) for the proof. The orbit \(b+(D\cap\operatorname{dir} C_*)\) lies in \(S\), and all but \(b\) must be hidden by the holes. Holes preserved by \(D\) miss this orbit because \(b\notin K\); the other holes each hide at most one point. Thus

\[
\dim(D\cap V_{I_*})\le b_0.
\tag{3}
\]

Consider every \(H\le D\) of codimension at most \(L\) in \(D\). There are constantly many, and their orbit tests are explicit. For \(y\notin K\), compute whether \(y+H\subseteq Y\cup K\). This uses at most \(2^d\) raw reads and equals membership in

\[
M_H\setminus K,\qquad
M_H=\{y:y+H\subseteq \textstyle\bigcup_{i\ne *}C_i\}.
\tag{4}
\]

Indeed the discarded \(C_*\) contributes at most \(h+1\) points to any such orbit, by (3). The stable holes miss \(y+H\), and far holes contribute at most \(h\) points. If the other components fail to cover the orbit, one missed point and one separating equation per component leave at least \(2^{\dim H-m}>2h+1\) missed points. The light component and holes cannot fill them. The reverse implication holds by coverage. [Lean affine gap and deletion](AffineGapFlat.lean)

Although \(M_H\) can require more than \(m\) affine components, it has a representation with fewer available direction types. For each assignment \(\alpha:H\to\{i:i\ne *\}\), use the affine intersection

\[
B_\alpha=\bigcap_{w\in H}(C_{\alpha(w)}-w),\qquad
J_\alpha=\bigcup_{w\in H} I_{\alpha(w)}.
\]

Retain it only if its direction meets \(H\) in codimension at most \(L\) inside \(H\). Nonempty retained terms have direction \(V_{J_\alpha}\). This union equals \(M_H\). Every term witnesses coverage. Conversely, a fully covered orbit has an irredundant subcover by its intersections with actual affine components. Each member cuts codimension at most \(m-1\) in the orbit: a private point and the violated equations of the other members leave a flat inside that member. The common direction of those intersections consequently cuts codimension at most \(L\). Assign each \(w\) to a covering member of this subcover. Its term is retained. For a nonempty term, all translates assigned to the same component are equal, since two translates of an affine space with the same direction are equal or disjoint. One shift per used component therefore determines the term. There are at most \((1+2^d)^m\) terms. [Lean codimension for private points](AffineCoverCodimension.lean)

Every generated type belongs to \(\mathcal C\), hence so does every union of generated types. Any such union \(J\) is a union of at most \(p\) generated types, by choosing one for each primitive index present in \(J\). Therefore

\[
\operatorname{codim}_H(H\cap V_J)\le pL.
\]

Inequality (1) gives \(\dim(H\cap V_J)>b_0\), so \(J\) cannot contain \(I_*\), by (3). In particular \(I_*\) itself has disappeared from the type family. Its cardinality is now at most \(r-1\). The measure counts actual unions of active types. In particular it drops even when an active proper subset of \(I_*\) remains and would still generate \(I_*\) under upward closure. [Lean direction-type descent](OrbitTypeDescent.lean)

## Comparing the cluster and checking the rest

Since \(F\) preserves every \(H\) considered, (2) gives \(F\setminus K\subseteq M_H\setminus K\). Test for additional points outside \(F\) using the compiler at budget \(r-1\) on (4), with the known holes enlarged to \(K\cup F\). The oracle for this call is just the translated-orbit test and the explicit hole restriction. Take the band-one OR of the finitely many answers and call it \(e\). On trial equality, every \(M_H\setminus K\) is \(F\setminus K\): for an orbit outside the \(D\)-periodic \(F\) and based outside \(K\), each residual trial arm and far hole has at most one point, whereas \(|H|>m+h\) by (1). Thus \(e=1\) certifies \(Y\ne T\setminus K\).

If \(e=0\), there is a second strict budget decrease. Take \(y\in F\setminus K\). Its entire \(D\)-orbit is covered by the actual components other than \(C_*\), by (4) with \(H=D\). Choose a member of an irredundant cover of this orbit by those components, of type \(I\). With \(H=D\cap V_I\), its codimension inside \(D\) is at most \(m-1\le L\) when a large tile is possible. Every actual component of any type \(J\subseteq I\) is \(H\)-periodic. Its points outside \(K\) belong to \(M_H\setminus K=F\setminus K\), so its entire contribution is irrelevant to \(Y\setminus T\). Drop all such components. No union of the remaining types is \(I\), whereas \(I\in\mathcal C\) before the deletion. The residual \(Y\setminus T\) is thus an instance with budget at most \(r-1\) and the holes \(K\cup T\).

Build the residual word using that recursive call, with oracle \(1_Y(y)[y\notin T]\). Guard it by the complement of the \(e\) word using reverse-negated signed tiling. When \(e=0\) the residual satisfies its promise. When \(e=1\) the guard has zero total, so every tile starts at zero and both orientations stay in the unit band irrespective of the outer word's heights. Take band-one OR with \(e\) and complement for the final equality tile. The tile is idle if (2) fails. Otherwise it has total \([Y=T\setminus K]\) and stays in band one. [Lean guarded signed tiling](GuardedSignedWord.lean)

Scan the public space of trial codes in increasing visible cardinality, using these tiles at canonical large trials. At most one tile has total one. If there is one, every later trial fails relative containment or is invalid, since a proper visible subset has smaller size. Thus the whole large word has band one and tests whether the canonical trial for the true \(Y\) is large. An optional property makes a rejected trial's entire tile idle, so the same scan tests that property on the large cases. Induction establishes this even for trial codes that need not have a representation by the promised hidden types.

## A bounded-period fallback with punctures

If the canonical trial is small, some lift \(S_0\) of \(Y\) has period \(D_0\) of codimension at most \(c_0\) in \(\operatorname{dir}(\operatorname{aff}S_0)\). This lift has at most \(m\) affine components. A fallback on the relative support needs a canonical apex even when filling the holes admits several possible lifts. The following completion supplies it.

Choose a fixed integer \(t\ge0\) with \(h2^{-(t+1)}<2^{-m}\). Call a flat \(B\) good when for each \(K_j\) it is disjoint from \(K_j\) or the restriction \(B\cap K_j\) has codimension greater than \(t\) in \(B\). For every good \(B\) with \(B\setminus K\subseteq Y\), one has \(B\subseteq S_0\), indeed inside every valid lift with at most \(m\) components. Otherwise an uncovered point in \(B\) gives a missing flat of codimension at most \(m\) inside \(B\), while the holes occupy strictly less than fraction \(2^{-m}\) of \(B\). This would leave a missed point outside \(K\).

Let \(Y^\#\) be the union of all these good flats. It depends only on \(Y,K,m\). It is contained in \(S_0\), and its part outside \(K\) is precisely \(Y\), since each point of \(Y\) itself is a good singleton. If \(Y\) is empty, no good nonempty flat is accepted. Refine \(D_0\) by intersecting all hole directions of positive current relative codimension at most \(t\), repeating as needed. The final \(D'\) loses at most \(ht\) dimensions. Every hole either is preserved by \(D'\) or has relative direction codimension greater than \(t\) on \(D'\). If \(B\) is accepted, then \(B+D'\) is also accepted. For a preserved hole, disjointness and the linear image that computes the relative codimension are unchanged by adding \(D'\). For a far hole, the direction \(D'\) alone gives the required codimension. And \(B+D'\subseteq S_0\), since \(D'\) preserves \(S_0\). Thus \(Y^\#\) has period \(D'\), of codimension at most \(c_0+ht\) in its affine hull.

Enumerate flags of explicitly coded bounded-period sets \(R\) with this period codimension bound. A vertex must be a union of good flats. This is a public polynomial-time test. Refine the exact period of \(R\) using the same rule for the hole directions. Every good flat \(B\subseteq R\) can be enlarged by the refined period while remaining good and inside \(R\). The quotient of \(\operatorname{aff}R\) has constant dimension. Enumerate its affine flats, lift them and check goodness and containment in \(R\), and see whether they cover \(R\). This exhausts the admissible vertices without needing the true support.

For an active flag, test \(R\setminus K\subseteq Y\) on its largest vertex. This uses the relative containment test on the constantly many parallel cosets in that vertex's code. Every eligible vertex is contained in \(Y^\#\), and \(Y^\#\) is itself a vertex in the small case. Strict inclusion of vertices increases the cardinality of \(R\), whose possible values are constant-size multiples of powers of two. The flag code has \(O_{m,h}((q+1)^2)\) bits by the bounded-period decoder: there are \(O_{m,h}(q+1)\) possible cardinality ranks, at most \(q+1\) affine-hull frame increments in total, and \(O_{m,h}(q+1)\) quotient data bits at each flag node. This word is band one on small or empty supports. Its local letter is a legal sign on every oracle. [Bounded-period code and unranking](constant-codimension-fallback.md)

For an arbitrary property use the reordered apex traversal. At the candidate \(R\), compute the property on \(R\setminus K\) from its explicit cosets and the public holes. If the property is defined through the canonical relative code with at most \(m\) arms, use the canonicalization above and use a default value if \(R\setminus K\) has no such code. At the apex it has the code of the actual \(Y\). Pairing orders the two cancelling letters in the direction corresponding to the apex property, and the singleton apex supplies the entire final bit. [Arbitrary-property apex pairing](arbitrary-property-apex-order.md)

Guard the fallback by the complement of the **unfiltered** large word. Then OR it with the large word for the requested property. This completes the induction. Each chain of calls has depth at most \(2^p-1\); the number and parameter sizes of calls at each node depend only on fixed \(p,m,h,r\). Product and scan indices add their bit widths, so the total remains \(O_{p,m,h,r}((q+1)^2)\). Each sign computation makes constantly many linear-size batches of raw reads. In a product, compute the needed inner letter in both possible traversal orientations, then select it with the outer sign. This keeps queries nonadaptive at the stated bound. The constants can grow rapidly with \(k\).

## One shared graph and the original circuit question

For a fixed verifier \(V(x,y)\) with \(n\) public bits and \(q\) witness bits, assume for every \(x\) the support has the stated promise. Put one forward word and its reversed negation in each public input-and-query block. A terminal up shift gives a common graph on four ordered states, with saturated shifts and idles, start state one, forbidden finish three and exact rank three. The state-two label at each midpoint is forced in every coherent cut. Its address has \(n+O_{k,h}((q+1)^2)\) bits for any fixed polynomial-length query parameters of at most quadratic width. The transition decoder is a polynomial-size circuit in the verifier size and the input width, with no hidden decomposition in its description. [Four-state forcing](shared-gray-shift-cuts.md)

One arbitrary property per bit gives all bits of the canonical cover in parallel. To read the greatest witness, the property of a known relative cover is the chosen bit of its lexicographically greatest point, found by prefix feasibility with affine inclusion–exclusion. For feasible inputs a \(g\)-gate cut gives all witness bits with \(qg+2\) gates and no dependencies between their addresses. For a pinned CNF in the class with a satisfying extension for every pin input in the selector domain, these bits meet the total-selector hypothesis of the sparse triples transfer. [Sparse transfer](https://github.com/Fabnil/pequalnp-proofs/blob/6a9668c947ca2972d1a0089a990c288d43c9ca66/research/SparsePinnedTriples.lean#L2082)

The canonical cover also suffices to evaluate a full coherent cut with polynomial overhead. At a large-scan boundary compare the canonical trial of the actual support with the addressed code. For the current non-idle tile, compute an explicit cover of each recursively queried set: (4) can be written as intersections of the shifts of the explicitly known \(Y\cup K\), followed by deleting \(K\cup F\). This gives a constant-size explicit description, even if it contains more affine pieces than the recursive cap. Canonicalize it at the recursive cap by the fixed-hole search; the correctness proof guarantees such a cover on each enabled call. For the residual use the known cover of \(Y\) with the additional public holes. In a small branch the actual bounded-period lift is the known canonical trial. Its quotient after period refinement shows the apex as the union of all good subflats of that lift. Reordered flag heights are computed from the ancestor intervals of the apex pairs, as in the flag readout. Through a zero-total guard one needs only the current outer letter and the inner prefix, since every tile boundary has height zero. The backward half is handled by reflection, and the downset of the actual trajectory gives the cut. [Prefix evaluation in reordered flags](arbitrary-property-apex-order.md#ordinary-circuit-transfer)

For the quantified transfer, each letter's positive and negative indicators are Boolean formulas of size \(O_{k,h}(q+1)\) on the raw membership bits, computed from its public index. They are a constant-depth composition of the large-tile gate, the relative-containment conjunctions and the constant-size orbit and signed-product operations. Using the level-preserving signed products therefore gives the same quadratic local address bound for each virtual quantified level. For a fixed number \(r\) of blocks, require the semantic marked set at each context to be a bounded affine union, marking true children at existential blocks and false children at universal blocks. The shared layer address is

\[
n+O_{k,r}\!\left(\sum_{i=1}^{r}(q_i+1)^2\prod_{j>i}(q_j+1)\right),
\]

where \(q_i\) are ordered from the inner to the outer block. The physical slot uses \(O_{k,r}(\prod_i(q_i+1))\) matrix calls. The signed band is \(r\); the final ramp forces the answers with exact rank two on \(r+2\) states. [Layered product and forced labels](quantified-gray-shift-cuts.md)

The theorem depends on a fixed component count. It does not bound the ordinary cut circuit size for a particular verifier description. The raw-local lower bound is about the signed word's address space, even for arbitrary signed words with exact terminal height. It gives no general ordinary circuitization barrier for SAT.

## Why counting pieces fails

Even eroding four affine spaces along a line can require six affine pieces. On a quotient with independent blocks \(E_{ij}\) for each unordered pair of four indices, take the \(i\)-th affine graph over the direct sum of blocks incident to \(i\), with one fiber bit. On \(E_{ij}\), let the two linear labels differ by a nonzero form. Full fibers occur exactly on one affine half of each pair block. An affine contained in this union that includes two distinct points of one block cannot meet any other block, since the sum of those two points with a point of the other block lies outside the union. With sufficiently large blocks, each of the six halves needs its own pure component in a minimum cover. The same example gives \(\binom m2\) pieces from \(m\) original components. The type-budget decrease in (3)–(4) permits this kind of growth. [Full example and low-count closure](affine-orbit-saturation.md)

## Verification scope

Lean checks the missing affine flat, the criterion for discarding a small orbit contribution, the strict decrease of the type budget in both recursive branches, and the orientation and band of the reordered cancellation pairs. The geometry of the cluster selection, finite quotient canonicalization, indexed decoder and circuit and complexity transfers are written proofs. To run AffineGapFlat.lean, first compile AffineCoverCodimension.lean into a directory on the Lean search path with Mathlib available. The direction-type source is Mathlib-only. [Gap audit](affine-gap-flat-audit.log) · [Type descent audit](orbit-type-descent-audit.log) · [Sign audit](reordered-apex-pairs-audit.log)
