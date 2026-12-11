# A quadratic compression for finding a missing parity in a 2-CNF

The input is a raw 2-CNF $D$ and disjoint pairs of its variables. The image consists of the bit vectors obtained by XOR inside each pair of a model of $D$. In a two-bit XOR pyramid, the retained clauses $\neg a_0\lor C$, for $C$ a clause of $D$, lose a parity upon downloading $a_0\lor a_1$ exactly when this image is incomplete. A variable with no prescribed partner can be paired with an otherwise unused variable, whose parity coordinate then extends both ways. [Pure guarded configurations](FullOldImage.md)

First test $D$ for satisfiability. If it is unsatisfiable, every phase is missing. For satisfiable $D$, substitute a signed constant for every variable fixed in all models, and identify variables that are equal or complementary in all models. These tests are 2-SAT with added units, equality or disequality. Draw one signed parity edge between the quotient endpoints of every queried pair. The edge records $p_i=\epsilon_i\oplus x_u\oplus x_v$, with a possible constant endpoint $c$ satisfying $x_c=0$. This is a multigraph. A loop, parallel pair or longer cycle gives a dependency among the parity coordinates and an immediate missing parity. In the remaining case the graph is a forest. Let $k$ be its number of components without the constant vertex.

**Theorem.** In polynomial time one can replace the instance by a raw 2-CNF on disjoint pairs with $O((k+1)^2)$ variables and clauses, preserving whether there is a missing parity. A missing witness for the reduced instance yields one for the original. There is a deterministic $2^{O(k+1)}\operatorname{poly}(L)$ algorithm for explicit input length $L$. Each missing parity is contained in an affine subspace of missing parities of codimension at most $2k+3$.

The compression applies with unrestricted treewidth. Repeated copies can give arbitrarily large parity trees and dense binary constraints among their variables. A fixed number of unanchored trees still gives a constant-size reduced instance. The unrestricted paired decision problem remains open here.

An unanchored tree with at most one port used in the formula can be eliminated before counting $k$. For every choice of its parity edges, its one used raw bit can take either value. Existentially forget that bit by resolving opposite pivot clauses and keeping clauses that avoid the pivot. This leaves a 2-CNF on the remaining ports and makes the loss set a product with the full cube on the discarded tree's parity edges. Empty trees can also be dropped. Thus $k$ in all the bounds can count only unanchored trees with at least two used ports, even when the formula has many existential auxiliary bits.

## One Boolean orientation per parity tree

Let $a$ be a reference assignment on quotient vertices with $a_c=0$ when there is a constant vertex. Each such $a$ induces a phase by the signed edge differences, and every phase of a forest is obtained this way. For a fixed phase, the lifts are exactly $x_v=a_v\oplus g_i$ on tree $i$, with a Boolean orientation $g_i$ for each tree. For the tree containing $c$ keep an explicit additional variable $g_0$ and a permanent unit $\neg g_0$ in the normalized formula. The constant can already have been simplified out of the raw clauses.

For each potential normalized implication arc, record each raw clause and implication direction that produce it. Such an option specifies values of at most two reference bits, belonging to the trees at the arc endpoints. Retain both prescriptions for a unit obtained by merging two distinct raw literals. A raw unit needs at most one prescription, and the permanent anchor unit needs none. Discard options with contradictory prescriptions. There are $O((k+1)^2)$ ordered arcs on the signed tree variables.

Every unsatisfiable 2-CNF without an empty clause has a simple directed implication cycle containing complementary literals. Apply Theorem 9.16 of Abbasizanjani and Kullmann to the normalized formula after omitting tautologies. The cycle uses each of the two literals for a tree variable at most once. Thus each tree supplies at most four endpoint incidences across all selected clause options. [Simple contradictory cycles](https://arxiv.org/pdf/2003.03639#page=62)

## A constant menu for each implication

Write a prescription $a_v=b$ as a token $(v,b)$, with opposite token $(v,1-b)$. For a family of sets of at most two tokens and a budget $q$, at most $2^{q+1}-1$ representatives suffice to preserve whether a member is disjoint from any specified forbidden set of size at most $q$.

Choose a set $S$ in the family and keep it. When $q>0$, for each $s\in S$ recurse with budget $q-1$ on the members excluding $s$. Keep all returned representatives. If a forbidden set $B$ is disjoint from $S$, the selected set suffices. Otherwise choose $s\in S\cap B$. Any option avoiding $B$ lies in that subfamily. A representative there avoids $B\setminus\{s\}$ and excludes $s$. The recurrence for the number kept is at most $1+2(2^q-1)$, and construction takes polynomial time for constant $q$. An empty family needs no representatives.

Apply this with $q=8$ to the options for each normalized arc. Keep the underlying raw clause of every chosen option. For a missing phase in the original instance, choose a reference assignment and a simple contradictory cycle, together with one valid option per arc. Replace the options one at a time. An option for an arc can conflict only with requirements on its two endpoint trees. Forbid the opposite tokens to every current requirement of the other arcs on those trees. There are at most eight such tokens by the incidence bound. The old option avoids the forbidden set, so a kept option avoids it too. The full set of current requirements stays consistent. A signing satisfying the final options gives a contradictory cycle in the retained formula. Its phase can differ from the one we started with.

Conversely, a contradiction using the retained clauses contradicts the full quotient formula at the same signing. To compress the variables, keep only ports mentioned by retained clauses, plus the constant if needed. Use a star on the kept vertices of each tree. In an anchored tree retain $c$ and pin it to zero. A singleton free variable can use an otherwise unused partner. Omit empty trees. Give every star edge its own raw pair and equate copies of each shared endpoint with two binary clauses per link. This represents the same possible signings on kept ports with disjoint physical pairs. The number of ports, pairs and clauses is $O((k+1)^2)$, or $O((k+1)^2\log(k+2))$ bits under ordinary indexing. To lift a missing witness, recover a signing on the kept ports, extend it arbitrarily to omitted quotient vertices and evaluate the original signed parity edges.

## Deterministic search and affine certificates

A simple contradictory cycle uses at most $2(k+1)$ arcs, each reading at most two reference bits. If a bad signing exists, fixing at most $4(k+1)$ bits suffices to preserve a contradiction. An explicit universal set for this many coordinates contains an extension of each such partial signing. Testing its signings by 2-SAT gives the stated $2^{O(k+1)}\operatorname{poly}(L)$ algorithm. Enumerate all signings when there are fewer than $4(k+1)$ free reference coordinates. [Naor, Schulman and Srinivasan, Theorem 6](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/splitters.pdf#page=7)

For the codimension bound, fix the raw clauses and the chosen implication direction of each arc in a simple contradictory cycle. At a different reference signing, the source and target trees stay the same, although the literal signs can change. Require the arrival and departure signs to agree at each join of consecutive arcs. This is one affine equation per join on at most two reference bits of that tree. For two occurrences that gave a complementary pair, require opposite signs with one more equation. Together these equations define a nonempty affine subspace of reference space of codimension at most $2(k+1)+1$. Each signing in it gives a closed implication walk containing a complementary pair. Its image under the surjective forest-difference map has codimension at most the same bound. It includes the original missing phase. Each nontrivial equation in phase coordinates is a signed XOR along one path in the parity forest.

A second bound uses the number $d_i$ of ports actually used by the formula in each tree. Fixing relative signs on the cycle's used ports is enough in a free tree, because a common sign flip merely exchanges its two gauge literals. Fix absolute signs on those ports in the anchored tree. Therefore the codimension is also at most

$$
\sum_{\text{unanchored }i}\max(0,\min(4,d_i)-1)
+\min(4,d_0),
$$

where $d_0=0$ when there is no anchored tree.

## Why ordinary reachability does not settle the unrestricted case

For the unquotiented instance, build the union of the raw implication arcs and the two switch matchings in each raw pair. The matchings join the two signs of one coordinate to the two signs of the other. Keep the base and switch tags distinct if both span the same directed arc. With no empty clause, a phase is missing for some choice of switches if and only if this union contains a **simple** directed cycle through complementary literals with no two cyclically consecutive switch arcs. In the forward direction a fixed-phase switch is a matching. Two consecutive switch arcs in a simple cycle would therefore form a two-cycle, whose literal vertices belong to different raw variables and are not complements. In the reverse direction any two arcs from opposite matchings of one block share a literal vertex. On a simple cycle they would be consecutive, so all switch requirements of the cycle agree.

Allowing repeated vertices gives a false positive even with no fixed variables or signed equivalences in the base formula. Use pairs $(x,y),(u,v),(z,w)$ and clauses

$$
(\neg x\lor\neg u)\ (y\lor v)\ (u\lor z)\ (\neg w\lor x).
$$

For any parities on the first two pairs set $y=1$, choose $x$ to match the first parity, set $u=\neg x$, and choose $v$ to match the second. If $x=1$, set $z=1$ and choose $w$ to match the third parity. If $x=0$, set $w=0$ and choose $z$ to match it. Hence the image is full. Nevertheless the walk below contains $x$ and $\neg x$ with no consecutive switches. A subscript $S$ denotes a switch, and $B$ a base arc.

$$
x\xrightarrow{S}\bar y\xrightarrow{B}v\xrightarrow{S}u
\xrightarrow{B}\bar x\xrightarrow{S}\bar y\xrightarrow{B}v\xrightarrow{S}\bar u
\xrightarrow{B}z\xrightarrow{S}w\xrightarrow{B}x.
$$

## Counting at zero free components

The number of missing parities can already encode a $#\mathsf{P}$-hard count with $k=0$. Given a simple graph $H$, pair each vertex bit $x_v$ with a separate raw bit fixed to zero. For every edge $uv$ impose $\neg x_u\lor\neg x_v$. All the fixed bits collapse to $c$. The parity graph becomes one anchored star and the image is exactly the characteristic words of independent sets of $H$. Thus an exact count of missing words gives the number of independent sets by subtraction from $2^{|V(H)|}$. This separation between decision and counting concerns the parity-tree parameter. The clauses can still have arbitrarily large interaction treewidth. [Valiant, monotone 2-CNF model counting](https://doi.org/10.1137/0208032)

## Lean verification

[AvoidRepresentatives.lean](AvoidRepresentatives.lean) proves the bound and the avoidance guarantee for families of sets of size at most two. [ParityRepresentativeReplacement.lean](ParityRepresentativeReplacement.lean) proves that successive replacements preserve the existence of a globally consistent reference signing, using only the other requirements on the incident trees. It also verifies the bound on the forbidden set from the per-tree incidence bound. The quotient, the use of the contradictory-cycle theorem, the kernel reconstruction and the running-time bounds are proved in the text.
