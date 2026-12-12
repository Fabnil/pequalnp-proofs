# Cubic addresses for the two-affine-union clock

Let \(V(x,y)\) be a Boolean verifier, where \(x\) has \(n\) bits and \(y\) has \(q\) bits. For every public \(x\), suppose that \(S_x=\{y:V(x,y)=1\}\) is empty or a union of at most two affine subspaces of \(\mathbb F_2^q\). The two pieces are hidden. There is one deterministic shared four-state word of saturated unit shifts and identities with rank three and layer address length \(n+O(q^3)\). Each indexed transition is computable in polynomial time with \(O(q+1)\) verifier calls. It gives the same prefix and canonical-description probes as the [explicit-cover flag clock](affine-union-readout.md). The signed band is one. The cubic term matches the order of the address lower bound for explicit enumeration of every flag of two-affine unions.

The geometric step is a polynomial-time inverse for the degree-two feature span. It accepts a list of points and returns a two-affine cover of its quadratic closure exactly when that closure has such a cover. It receives no membership oracle and always rejects if it cannot produce a valid cover. This provides a trial-union decoder whose address entries are points rather than quadratic-size affine covers.

## Recovering a union from its quadratic span

Write \(\nu(y)=(1,(y_i)_i,(y_i y_j)_{i<j})\) and \(D=1+q+\binom q2\). For a finite point list \(P\), set

\[
L=\operatorname{span}\{\nu(p):p\in P\},\qquad S=\{y:\nu(y)\in L\}.
\]

The list \(P\) spans the lift of \(S\) by definition. Membership of a trial point in \(S\) is one linear-system test. If \(P\) is empty then \(S\) is empty, since \(\nu(y)\) has constant coordinate one. More generally, if a subspace \(L\) is provided as an arbitrary matrix rather than as point generators, the guarantee here applies when actual lift generators are available. The address decoder below always has those generators explicitly.

Any union \(A\cup B\) of at most two affine spaces is equal to the inverse image of the span of its lifts. An outsider violates one affine equation for each component. Taking the product of these equations as functions vanishing on the respective spaces gives a degree-at-most-two Boolean polynomial that vanishes on the union and is one at the outsider. The same argument works with one component, and the constant polynomial separates the empty set. Consequently whenever \(P\subseteq A\cup B\), its quadratic closure is also contained in \(A\cup B\).

### Computing all periods by linear algebra

Assume \(P\ne\varnothing\), fix \(p_0\in P\), and put \(W=\operatorname{span}\{p+p_0:p\in P\}\). The affine hull of \(S\) is \(p_0+W\). Indeed every affine equation vanishing on \(P\) is in \(L^\perp\) and therefore vanishes on \(S\), and \(S\) contains \(P\). A period \(v\), with \(S+v=S\), thus lies in \(W\).

Translation by \(v\) induces a linear involution \(T_v\) on the lifted coordinates, since every monomial of degree at most two after translation is a linear combination of such monomials. In particular \(\nu(y+v)=T_v\nu(y)\). Hence \(v\) is a period exactly when \(p+v\in S\) for every \(p\in P\). In one direction these conditions give \(T_v(L)\subseteq L\), so \(T_v(L)=L\) and the full inverse image is preserved. The other direction follows from \(P\subseteq S\).

Interpret \(I=L^\perp\) as the space of degree-at-most-two Boolean polynomials vanishing on \(S\). For each \(f\) in a basis of \(I\), define the bilinear polar

\[
B_f(w,v)=f(w+v)+f(w)+f(v)+f(0).
\]

Since \(f\) vanishes on \(P\),

\[
f(p+v)+f(p_0+v)=B_f(p+p_0,v).
\]

Solve linear equations for the subspace \(R\subseteq W\) of vectors \(v\) with \(B_f(w,v)=0\) for every basis polynomial \(f\) and every basis vector \(w\) of \(W\). Within \(R\), all translation tests reduce to \(f(p_0+v)=0\) for the basis polynomials. The restriction \(v\mapsto f(p_0+v)\) to \(R\) is linear. Its constant value at zero is zero, and the additive defect at \(u,v\in R\) is \(B_f(u,v)=0\) because \(R\subseteq W\). Over \(\mathbb F_2\), additivity and zero at the origin imply linearity. Thus the exact period subspace \(J\) is the joint kernel of these restrictions, obtained by evaluating each polynomial on the shifted basis points of \(R\). This computation works also if \(S\) fails the two-component promise.

### Removing the periods and identifying the components

Take a linear quotient projection \(\pi:\mathbb F_2^q\to \mathbb F_2^q/J\) and a linear representative map \(s\) using a complement obtained from row reduction. Put \(\bar P=\pi(P)\) and \(\bar S=\pi(S)\). The exact test for a trial quotient point is

\[
t\in\bar S\iff \nu(s(t))\in L.
\]

All choices of lift have the same membership because \(J\) is the full period subspace. The quadratic lift of \(\pi\) is a linear map on lifted coordinates, by substitution of linear forms. Thus \(\bar P\) spans the quotient's degree-two feature span of \(\bar S\). Also \(\bar S\) is equal to the inverse image of that span: if \(\bar\nu(t)\) lies in it, then \(\nu(s(t))\) is in the span of \(\nu(s(\pi(p)))\), and each \(s(\pi(p))\) lies in \(S\).

If \(S=A\cup B\), saturate the components by \(J\) before quotienting. The sets \(A+J,B+J\) still lie in \(S\) as translations by \(J\) preserve it, and their union is \(S\). Their quotient directions intersect trivially. A shared direction in the quotient lifts to a direction of both saturated spaces, hence preserves their union and therefore lies in \(J\). In the one-component case the quotient is a point.

For a nonzero vector \(u\) in the direction of \(\bar A\), trivial direction intersection gives

\[
\bar S\cap(\bar S+u)=\bar A.
\]

Translation by \(u\) preserves \(\bar A\). If \(z\in\bar B\setminus \bar A\), then \(z+u\) cannot belong to \(\bar A\), since this would imply \(z\in\bar A\). Nor can \(z+u\) belong to \(\bar B\), since this would put \(u\) in the direction of \(\bar B\).

Form a list of candidate affine spaces using only \(\bar P\) and the trial membership test for \(\bar S\).

1. Include the singleton at every projected sample point.
2. For each pair of distinct projected sample points \(p,p'\), put \(u=p+p'\) and include the affine hull of \(\{y\in\bar P:y+u\in\bar S\}\), if nonempty.
3. Retain a candidate \(C\) only if \(C\subseteq\bar S\). For each basis polynomial of \(I\), evaluate \(f\circ s\) on the base point of \(C\) and on the points obtained by adding one or two of its basis directions. These Hamming-weight-at-most-two tests determine every coefficient of the degree-two restriction, so characterize containment exactly.
4. Search for one or two retained candidates covering every point of \(\bar P\). Return their preimages under \(\pi\) if such candidates exist. If none exist, reject.

Under the promise, the affine hull of the sample in each true component with at least two sample points occurs in step 2: use two distinct sample points of that component to get a direction that isolates it. A component with one sample point contributes a singleton, and a component with zero sample points can be disregarded in this search. These sample hulls cover \(\bar P\) and all pass step 3. Conversely any one- or two-component cover passing steps 3 and 4 is exactly \(\bar S\). The containment test puts it inside \(\bar S\). The quadratic separation lemma applied to the cover puts the quadratic closure of \(\bar P\) inside it. This proves completeness and soundness also on inputs for which the closure is an invalid trial union. There are at most \(|P|+\binom{|P|}2\) candidates, with polynomially many linear-algebra operations and pair tests. The decoder never calls \(V\).

The period quotient is necessary for this particular isolation step. For example, two disjoint parallel affine spaces have all nonzero directions in common and translation by any of those directions leaves their whole union unchanged. For two components with partially shared directions, removing the true period accounts for the shared directions and also for any period exchanging the pieces. For three components the proof of the quotient assertion no longer applies. For instance, in \(\mathbb F_2^5\) the three linear planes with directions \(\langle e_1,e_2\rangle,\langle e_1,e_3\rangle,\langle e_4,e_5\rangle\) have common period zero as a union, but the first two directions intersect in \(\langle e_1\rangle\). A period must be in the union because it contains zero. A nonzero vector in the third plane cannot translate \(e_1\) back into the union, and a nonzero vector in either of the other planes cannot translate \(e_4\) back into the union. This example obstructs the present recovery argument for general \(k\).

## Ranking the virtual flag tree

The nodes of the real tree are rooted flags of strictly increasing nonempty two-affine unions, with an empty root. Represent a flag extension from a current feature span \(M\) to a larger child span \(L\) by a canonical list of \(\delta=\dim L-\dim M\) point generators. Repeatedly choose the lexicographically least point of the child whose lift escapes the maintained span, then adjoin its lift. Given an explicit child cover, each choice is polynomial-time. Intersect the components with a trial bit prefix and compute the feature span of that slice from the zero-, one- and two-coordinate evaluations in each sliced component. The prefix can contain an escaping point exactly when that span escapes the maintained span. Binary prefix search therefore gives the least point. The result is independent of which explicit cover the recovery algorithm returned.

To evaluate a node from its address, start with zero span. At each depth check that the new points are independent modulo the previous span and compute their enlarged span. Decode the proposed child using the accumulated point list, then validate that the increment equals the canonical list for the recovered child. A proper inclusion holds because the span strictly increases and membership is the inverse-image predicate. Failure at any test makes the node and all its descendants idle. Every real flag has one address. Each root-to-node path uses at most \(D\) point slots, each of \(q\) bits.

Put \(A=2^q\). Pad to a virtual tree with \(f\) remaining feature dimensions at a node, where for each \(1\le\delta\le f\) there are \(A^\delta\) potential children, one for every word of \(\delta\) points. Each has \(f-\delta\) remaining dimensions. This padding includes invalid choices. Order children by decreasing \(\delta\), then by lexicographic order of the point words. The forward order at each node lists the node itself and then each child subtree in its reverse order. Its reverse order is the reflection of the whole list. The subtree length is

\[
F(0)=1,\qquad F(f)=1+\sum_{\delta=1}^f A^\delta F(f-\delta)
=1+\sum_{\ell=1}^f A^\ell 2^{\ell-1}
=1+A\frac{(2A)^f-1}{2A-1}.
\]

For the second equality count all compositions of the total \(\ell>0\) of used point slots. In particular \(F(D)\le (2A)^D\) and \(\lceil\log_2 F(D)\rceil\le(q+1)D\).

The exact zero-based forward unranking routine for a node with \(f\) remaining dimensions is as follows.

1. The index zero selects the node. Otherwise subtract one, then skip whole groups of slots of size \(A^\delta F(f-\delta)\) for successive \(\delta=f,f-1,\ldots,1\) until the remaining index belongs to one group.
2. Divide that remaining index by \(F(f-\delta)\). The quotient \(i\) gives the point word of index \(i\), written as a fixed-width \(q\delta\)-bit string. The remainder \(j\) gives the index within the child's reverse order.
3. Recurse in the child forward order on \(F(f-\delta)-1-j\), with \(f-\delta\) remaining dimensions.

For ranking, if the first edge uses \((\delta,i)\) and the suffix has forward rank \(b\) at that child, the forward rank at its parent is

\[
1+\sum_{e=\delta+1}^f A^eF(f-e)+iF(f-\delta)+F(f-\delta)-1-b.
\]

Use zero for a terminal node. These routines require at most \(D\) levels of arithmetic on \(O(q^3)\)-bit integers. If desired, pad the forward list with idle slots to \(T=2^{\lceil\log_2 F(D)\rceil}\) so reflection from the reverse half uses a fixed-width binary complement.

## Signed band and forced cut probes

For a public row, a nonempty valid node is active if its largest trial union lies in the hidden support \(S_x\). The final trial union is the only object that needs an opaque containment test, since validation already ensures all preceding objects are its subsets. Take the two explicit trial components recovered at that node. For each, query the verifier on the images of an explicit public constant-bias list in its affine coordinates, with bias strictly smaller than \(1/4\). Any outsider would produce a nonempty flat of codimension at most two lying outside the support, as in the previous clock. This requires \(O(q+1)\) raw calls. Alternatively, the elementary weight-at-most-two test needs \(O(q^2+1)\) calls without the explicit small-bias construction. Both tests give exact containment on the promise. A row can also specify a bit prefix to pin the hidden support or an upward-closed side predicate on trial unions. The predicates and their public parameters are evaluated on the recovered trial objects and incur no extra calls. A pinned point's membership is one local verifier evaluation and its prefix test.

An active node of odd depth emits \(+1\); one of even depth emits \(-1\). All other slots emit zero. If the row has an upward-closed side predicate, require it of every member of a nonempty flag, using the explicit trial covers produced during validation. Keep the root regardless. For a row with nonempty marked support \(S\) and an accepting side predicate, each active flag \(C\) omitting \(S\) pairs with its extension \(C,S\). Its canonical child \(S\) has strictly greater rank than any other active child, so comes first among active children. It has no active descendants. The two members of the pair are adjacent in the traversal with idle slots erased, with the even member first in either orientation. The root forms the first pair with the singleton \(S\) and does not emit. Thus the signed nonzero list is \(+1,-1,+1,\ldots,+1\), and the forward prefix height is always zero or one. For empty or excluded \(S\) every slot is idle. The opaque membership calls concern only the largest trial union.

For each public row concatenate this guard with its reverse-negation. These blocks preserve states 1 and 2. Their four-state transition product is identity or \(D_{\rm shift}\circ U\); append one final \(U\) so the full product is \(U\) and its rank is three. Start state 1 finishes at 2 and state 3 is forbidden. With no nonzero event in the forward guard, midpoint state 2 follows the upper track to forbidden state 3 and must be excluded by any coherent cut. With a nonzero event, state 2 at the midpoint is actually reached from state 1 and must belong to every coherent cut. A query whose row pins a prefix therefore gives prefix extendibility from one fixed public midpoint address. Wiring the previous answers into successive prefixes gives lexicographically greatest witness recovery in \(qg+2\) gates from a \(g\)-gate cut under the circuit conventions of the earlier result.

An \(O(q^2)\)-bit code of a known trial union is available via the known polynomial-time canonicalization of explicit covers, with decreasing cardinality in its leading field. A public code threshold is therefore an upward-closed side predicate among subobjects of the hidden support. The sequence of threshold probes recovers the entire canonical cover, including the reserved code for an empty row. Relative to the earlier construction the threshold, affirmative/negative forcing and probe budgets are unchanged; only the guard addressing differs.

Conversely, given the explicit canonical support for the row, one can compute the reachable downset cut at every shared layer in deterministic polynomial time. Unrank the layer's forward index, after reflection if it lies in the reverse half. The forward height is zero until the singleton \(S\) has fired. After that it is zero exactly between an even flag event and the following odd event of its pair. Here events are indexed by zero-based letter indices, so the zero-height layer range for events at \(a<b\) is \(a<t\le b\). The candidate base flag \(C\) of such a pair is an ancestor of the unranked slot, possibly the slot itself, because the interval between the two paired slots lies entirely in \(C\)'s contiguous subtree. Check all decoded ancestors, reconstruct each candidate union, validate it for activity on the now known support, construct the canonical extension by \(S\), and rank both endpoints. Take padding outside the virtual tree into account by using the known complete forward height there. This algorithm makes at most \(D\) ancestor checks and uses no membership oracle for the hidden support, since the support is now given. The reverse half uses the same forward height in reflected order. States 1 and 2 and the final shift then determine the cut label. Thus small circuits for the whole cut and for row canonical descriptions remain equivalent, with only polynomial local overhead.

## Scope

For fixed \(k\), the identical padded-tree compression would give \(O_k(q^{k+1})\) address bits if degree-\(k\) feature samples can be inverted in polynomial time on the at-most-\(k\) affine-union promise, with sound rejection otherwise. The argument here supplies that inverse for \(k=2\). For example, consider the five sample points \(0,e_1,e_2,e_3,e_4\) in \(\mathbb F_2^4\). Their quadratic closure is exactly those five points, since the equations \(y_i y_j=0\) for all \(i<j\) force weight at most one. No four of those points sum to zero, so any affine subspace in the closure has at most two points. The decoder rejects this list, which requires at least three affine pieces.

Lean checks the affine translation-isolation implication and the two polarization identities used to find periods. The translation action on the quadratic lift, the quotient argument, recovery algorithm and flag address proof are given above as mathematical arguments.
