# Exact selectors for small constant lists

Consider a raw 2-CNF with disjoint XOR pairs and full phase image. Perform the signed quotient and remove one-port unanchored trees as in [ConstantAffineSelectors.md](ConstantAffineSelectors.md). Let \(r\) be the number of retained free trees, and let \(R\) also count the anchor if present. Suppose that at every phase the projected orientation list has the same cardinality \(K\ge1\). Set
\[
d=5R+3\binom{\min(r,K-1)}{2}.
\]
There is a simultaneous selector of degree at most \(d\) on the retained outputs and \(d+1\) on all raw outputs. The lists need not be affine. Construction takes \(2^{O(d+r)}\operatorname{poly}(L)\) for explicit input size \(L\). In particular \(K=O(\sqrt R)\) already gives a linear bound.

## Free implication components

Fix a satisfiable orientation formula and a base model. Name each orientation literal true in the base model positively. Implication arcs do not go from the true side to the false side. Strong components on the true side come with opposite components on the false side, and every component forces equality of the truth values of all its literals. Call a true-side component forced if its literals are true in all models and free otherwise. Write \(q\) for the number of free components. These components encode each model by \(q\) coordinates once the forced values are fixed.

The model graph after contracting the components and fixing the forced coordinates is connected by single-coordinate changes. Given current and target models, take the quotient literals that are true in the target and false in the current model. If the set is nonempty choose a sink of the implication graph induced on it, which is acyclic by contraction. Turn the chosen literal on and its opposite off. Every outgoing implication from the new true literal already has a true target other than a possible self-loop. An implication into the newly false literal from an unchanged true source would give, by contraposition, an outgoing implication from the chosen literal to a different target-true, current-false literal. The sink property excludes it. Thus the flip preserves satisfaction and reduces the distance to the target. Compare the single-coordinate reconfiguration arguments in [Gopalan, Kolaitis, Maneva and Papadimitriou](https://doi.org/10.1137/07070440X).

Each free coordinate changes on an edge of the resulting graph because it takes both values. A spanning tree has an edge in each such direction, or equivalently the differences of the models span \(\mathbb F_2^q\). Hence \(q\le K-1\). The dimension deduction from the edges is checked in [SmallConstantModelLists.lean](SmallConstantModelLists.lean).

## A sparse equivalent subformula

Let \(c=q+f\) be the number of true-side components, with \(f\) forced. Preserve the equality constraints by keeping one spanning in-tree and one spanning out-tree inside every true-side component. This uses at most \(2(R-c)\) original clauses including the contraposed arcs they supply. Among free components keep one representative of each distinct quotient clause type. For two different free components there are at most three types that the base model satisfies. A self-type is either a tautology or a unit, and a unit would force its component. These representatives use at most \(3\binom q2\) clauses.

The directed graph between forced true-side components is acyclic. For each source component choose a literal \(t\) in it. Because \(t\) is forced there is an implication path \(\neg t\leadsto t\). Indeed, otherwise the forward closure of \(\neg t\) is consistent and extends to a model. To see this, reaching contradictory literals from \(\neg t\) would give a path \(\neg t\leadsto t\) by contraposition. A consistent closure can be made true while preserving the base model on any variables it does not fix. Contraposition prevents edges from those unchanged true literals into the newly false ones.

The first false-to-true bridge on the forcing path is supplied by a clause \(u\lor v\) with true-side paths \(u\leadsto t\) and \(v\leadsto t\). The path from \(u\) is the reverse complement of the prefix. A true path cannot go from a forced component to a free component, since that implication would force the latter. Therefore each of the two paths either stays in the chosen source or traverses free components and then enters the source directly. All free-to-free and within-component edges on these paths are preserved up to the chosen representatives.

If both bridge endpoints are free the bridge is already represented and at most two entering edges need to be kept. If one is forced keep the bridge and the one free entering edge. If both are forced keep the bridge alone. These clauses imply \(t\) and force the entire source. In downstream forced components keep one edge from a forced predecessor per component. With \(s\) forced sources this adds at most \(2s+(f-s)=f+s\) clauses. The resulting subformula forces all originally fixed signs and preserves every original equality and free-to-free clause. Each original mixed clause with a forced true literal is satisfied by the retained forced value. If a forced literal is false its partner must itself be forced true, so that clause is also satisfied. Thus the selected clauses are equivalent to the original formula.

The count is at most
\[
2(R-c)+3\binom q2+f+s
\le 2R+3\binom q2.
\]
These are actual normalized clauses from the phase in question, so each can be preserved by retaining its supplying reference values.

## From the subformula to a selector

First query the reference offsets of a raw vertex cover of size at most \(3R\). Within each branch, fixing an orientation makes its validity region a coordinate subcube or the empty set. A model list of size \(K\) is the exact list at a phase whenever all \(K\) of its orientations are valid there. Consequently each distinct list occurs on a subcube. At any chosen phase the equivalent subformula has at most \(2R+3\binom q2\) clauses. Every clause reads at most one more reference offset after the cover queries. Fix those offsets to preserve the subformula. All lists on the resulting cube are contained in the original list, and constant cardinality gives equality. The exact list cell contains this cube, so its codimension is at most \(d\).

The cells partition the phase cube. Choose one orientation in each cell and use the cell indicators to form the selector. Relative to a cell, the erased raw outputs extend affinely by ordinary coordinate-subcube 2-CNF projection. Multiplying by the indicators and recovering the parity-tree coordinates adds at most one to degree. Enumerating at most \(2^d\) cells by uncovered-prefix counts and testing \(2^r\) orientations per chosen phase gives the construction bound.

There is a limitation to sparsification based only on \(K\). The at-most-one relation on \(q\) free coordinates has \(K=q+1\) models and the \(\binom q2\) negative pair clauses are irredundant, since each forbidden pair can be made the only pair of ones. This concerns the equivalent-subformula step. It does not show a lower bound on selector degree. The [quadratic model-list example](QuadraticModelCells.md) separates exact list identification from selection for full phase images of constant, larger cardinality.
