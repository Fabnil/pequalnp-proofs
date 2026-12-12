# Linear-degree selection for constant-cardinality affine fibers

Take a raw 2-CNF with disjoint XOR pairs and full phase image. Work after the signed quotient and parity forest. Project away unanchored trees with at most one used port. Let \(r\) count the remaining free trees and \(R\) also include the anchored tree, if present. The remaining reference bits range over a full cube. If the feasible orientation sets are affine and all have the same cardinality, there is a simultaneous selector of degree at most \(5R\) for the retained raw coordinates and \(5R+1\) for the full assignment. The direction spaces of the affine sets may vary. Construction takes \(2^{O(R)}\operatorname{poly}(L)\) time for input description length \(L\). The cardinality condition is on the projected orientation lists.

## A cover by at most \(3R\) raw ports

Take a matching of the raw binary-clause primal graph and choose one actual clause per matched edge. Collapse each parity tree abstractly to a vertex, retaining the chosen clauses as multiedges. Internal clauses become loops. Any signing of this multigraph by one clause per nonloop and a unit per loop can be realized by some reference phase, up to renaming the orientation sign in each tree. Indeed, every chosen endpoint is a distinct raw port. A sign on a chosen root offset can be accommodated by complementing the orientation in that tree. Ignore the anchor unit for this contradiction argument. Thus the resulting multigraph has to be satisfiable under every signing.

The connected multigraphs with this property are trees, unicyclic graphs, and a theta graph with trees attached. A theta has three internally disjoint paths with common distinct endpoints. Cycles can have length one or two. Any signing of a path projects to at most one endpoint binary clause, by eliminating internal variables two adjacent clauses at a time. A desired endpoint clause is realized by a chain of signed implications. A cycle can be signed to force either value at a designated vertex, so two cycles meeting once, or two disjoint cycles connected by a path, admit a contradictory signing. Four parallel paths admit the signing forbidding all four endpoint pairs. A subdivision of \(K_4\) admits a contradiction by the six effective edge clauses

\[
(a\lor b),\ (a\lor c),\ (\neg a\lor d),\
(\neg b\lor\neg c),\ (b\lor\neg d),\ (c\lor\neg d).
\]

Both values of \(a\) force \(b=c=1\).

To see these obstructions suffice, start with a cycle \(H\). If the connected graph has greater cycle rank than \(H\), it has an ear with distinct endpoints on \(H\) or a cycle meeting \(H\) at most once. An added nonloop edge inside \(H\) is an ear, and an added loop is a cycle. An outside component with attachments to two distinct vertices of \(H\) provides an ear through that component. In the absence of these, an outside cyclic component provides a disjoint cycle, and two attachments to one vertex of \(H\) provide a cycle meeting \(H\) only there. Otherwise all outside attachments are trees joined by one edge, preserving cycle rank. The same argument applies starting from any connected \(H\) containing a cycle. The first ear to a cycle forms a theta. A second ear between both poles gives four paths. A pole and an interior vertex give two cycles meeting at the pole. Interior endpoints on the same branch give disjoint cycles, and endpoints on distinct branches give a \(K_4\) subdivision. Conversely, for a theta its three effective binary clauses cannot forbid all four endpoint assignments, and trees attached to a valid assignment can always be extended. A single cycle projects to at most one unit.

Each theta component on \(v\) vertices has \(v+1\) edges and \(v\ge 2\). Other components have at most \(v\) edges. Thus the matching size is at most \(3R/2\), and endpoints of a maximal matching give a cover by at most \(3R\) raw ports. Unit clauses need no cover endpoint.

## At most \(2R\) clauses determine one affine orientation list

Fix a satisfiable normalized 2-CNF on \(R\) orientations with affine solution set. Orient its literals as true or false by one model. Implications never go from the true side to the false side. Each false-to-true bridge has the form \(\neg u\to v\) for true literals \(u,v\) and comes from \(u\lor v\). A forced true literal \(t\) has a path \(\neg t\to t\), since otherwise the closure of \(\neg t\) is consistent and extendible. The first bridge on that path gives true-side paths \(u\to t\) and \(v\to t\), using contraposition for the path before the bridge.

Unforced true literals are equal throughout the models exactly when they are in the same true-side implication SCC. In one direction this follows from reachability. For the other, if both literals \(u,v\) are unforced, the assumptions \(u,\neg v\) are individually feasible. Their union is inconsistent exactly when their implication closures meet with opposite signs, giving \(u\to z\) and \(\neg v\to\neg z\), hence \(u\to v\). A consistent closure is extendible by setting it true and keeping a model on the remaining variables. Apply the argument in both directions to equivalent literals.

After substituting fixed values and identifying signed-equivalent variables, the free components of an affine 2-CNF model set vary independently. The quotient remains affine and bijunctive. Its coordinate functions are nonconstant and pairwise distinct up to sign, so each binary projection is full. There can be no nontrivial 2-CNF clause left. In particular there is no true-side implication between distinct free SCCs. Each bridge must have at least one forced endpoint, since otherwise both endpoints could be false in a model by this independence, also when they belong to the same free component.

Keep one spanning in-arborescence and out-arborescence within each true-side SCC, using at most \(2(R-c)\) clauses for \(c\) components. In the DAG on forced SCCs, each source \(C\) has a forcing bridge \(u\lor v\) for some \(t\in C\), with its forced endpoint \(u\) in \(C\). The other endpoint \(v\) is in \(C\) or in a single free SCC with an edge into \(C\). A path from \(v\) cannot traverse two distinct free components or enter a different forced component first, by the independence and source properties. Keep the bridge and that one edge if needed. This makes \(v\to u\) hold using the chosen arborescences and makes \(u\) forced. Keep one forced incoming edge for each downstream forced SCC. All forced literals and all unforced signed equalities are now preserved. They characterize the affine list. With \(f\) forced components and \(s\) sources, the number of clauses is at most \(2(R-c)+2s+f-s\le 2R\).

## Model-list cells

Query the cover offsets first. For any fixed orientation vector \(g\) in such a branch, its validity region \(W_g\) is a subcube or empty. Indeed every remaining raw clause depends on at most one free reference after substituting \(g\), since the clause has a cover endpoint or is a unit. The exact occurrence region of a model list \(S\) is \(\bigcap_{g\in S}W_g\), by constant cardinality. It is a subcube.

At a phase realizing \(S\), use the equivalent subset of at most \(2R\) normalized clauses. Fix at most one extra reference per chosen clause to preserve these clauses throughout a subcube. Every phase in it has its list contained in \(S\), hence equal by constant cardinality. Thus the exact model-list subcube, which contains this one, has codimension at most \(2R\) within the initial branch and at most \(5R\) globally. The model-list cells, including the initial branch conditions, partition the phase cube. Choose any one orientation in each cell and sum its contributions times the cell indicators. The indicator degrees are at most \(5R\), as are the degrees of retained raw outputs after adding affine offsets.

Each chosen retained raw assignment within a cell is expressed by constants and signed copies of independent unfixed references. Ordinary full-coordinate 2-CNF projection chooses the erased used ports affinely on this subcube, and raw ports are recovered by adding their phase offsets. Multiplying these affine pieces by cell indicators gives degree at most \(5R+1\).

There are at most \(2^{5R}\) cells by disjointness and their sizes. Within each initial branch, find a phase outside the cells found so far, test all \(2^r\) orientations, and compute the new cell by intersecting validity subcubes. Find a new phase by greedily extending a coordinate prefix with positive uncovered count, computed by subtracting the cardinalities of its intersections with the disjoint cells from the prefix cardinality. This gives \(2^{O(R)}\operatorname{poly}(L)\) construction time.

## Varying directions with two retained trees

Use XOR pairs \((g,a),(h,b)\), phases \(p=g\oplus a\), \(q=h\oplus b\), and clauses
\[
(g\lor h)\land(a\lor\neg b)\land(h\lor\neg b).
\]
When \(q=1\), the last clause forces \(h=1\), so \(b=0\) and \(g\) is free. When \(q=0,p=0\), substitution gives \(g=1\) and \(h\) free. When \(q=0,p=1\), the surviving constraints enforce \(h=\neg g\). Thus every orientation list has two points, with the three respective direction lines generated by \((1,0),(0,1),(1,1)\). Both trees survive projection since all four ports are used. In the \(q=1\) branch \(g,a\) vary independently while \(h,b\) are fixed. Both \(h,b\) vary over all phases and their XOR is the varying input \(q\), so there are no fixed ports or signed identifications.

[ConstantModelCells.lean](ConstantModelCells.lean) checks the model-list cell characterization, the codimension bound from an upper certificate, and the finite varying-direction example. The graph and orientation compression bounds are proved in text.
