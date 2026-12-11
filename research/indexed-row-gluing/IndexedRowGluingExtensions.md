# Equality-pattern characterization and balanced hard catalogues

Use the [indexed row gluing model](IndexedRowGluing.md). A bag has a permutation from common row positions to its own catalogue positions. Agreement compares the bits at the same common position.

## Exact characterization for three rows

First require that copies of every column have the same weight in all bags containing it. For three rows, the columns of weight zero or three are constant. Any other column has a unique minority position, with minority bit determined by the weight. Write \(m_B(x)\) for the catalogue's minority position at active column \(x\) in bag \(B\).

Choose one common minority index \(c(x)\in[D]\) for each active column. For any two active columns \(x,y\) in the same bag, impose the equality pattern
\[
c(x)=c(y)\quad\Longleftrightarrow\quad m_B(x)=m_B(y).
\]
These constraints are necessary because a bag permutation sends \(c(x)\) to \(m_B(x)\) and is injective. They are sufficient because the local map \(c(x)\mapsto m_B(x)\) is then well-defined and injective. It is a bijection between its domain and image of equal size, and so extends to a permutation of \([D]\). This also aligns the background bits away from the minority position, since equal weights fix the minority bit.

Collapse the connected components of all equality constraints and put an edge between quotient vertices for every inequality constraint. An inequality loop makes the instance inconsistent. Otherwise gluing is equivalent to proper 3-colourability of this graph. The same construction gives \(D\)-colourability for \(D\ge3\) when each column is constant or has a unique minority position. It applies to arbitrary bag widths and arbitrary overlap geometry.

Let \(m_B\) denote the number of distinct minority positions used by active columns in bag \(B\). For a fixed proper colouring, the partial bag permutation has \(m_B\) specified images, giving \((D-m_B)!\) labelled extensions. Each labelled gluing determines the colouring on all active variables appearing in the bags, so the labelled gluing count is the number of colourings of the quotient graph multiplied by \(\prod_B (D-m_B)!\). [Lean equality-pattern theorem](MinorityRowGluing.lean)

## Sparse explicit comparison graphs

Sometimes the input specifies only certain pairs of bags to compare. For each variable, restrict that comparison graph to bags containing the variable. If this restricted graph is connected, agreements on its edges imply agreement for every pair of bags containing that variable. This gives the same gluing condition as a common global table. The local matchings must still refer to the same common row indices.

For the two-column edge bag reduction, add one unary bag at each vertex. Give it one row for each catalogue position and the shared one-column histogram. Compare only an edge bag with its two incident unary vertex bags. For each variable the comparison graph is a star, so the resulting model is equivalent to the original one. The graph of comparisons is the incidence subdivision of the source graph and is planar when the source is planar. It has maximum degree four if the source graph does. This assertion concerns specified comparisons. The graph joining every pair of overlapping bags can contain a clique on a unary bag and four incident edge bags and need not be planar. [Lean sparse-comparison theorem](IndexedRowComparison.lean)

## Balanced columns with every two-bit pattern present

For \(D=4\), give each edge bag the four rows \(00,01,10,11\), once each. A common column is a two-element subset of the four row positions, namely the positions of its 1s. Two columns fit the edge catalogue exactly when their subsets intersect in one point. Partition the six two-element subsets into three classes, each consisting of one subset and its complement. Two members of different classes intersect in exactly one point, while a subset and either member of its own class have intersection size zero or two. The target adjacency relation is the complete tripartite graph with parts of size two. Taking complement classes gives a proper 3-colouring, and picking one representative per class realizes any proper 3-colouring. This proves NP-completeness with completely balanced columns and every two-bit pattern present in each edge catalogue.

The balanced result extends to every fixed even \(D\ge4\). Set \(w=D/2\) and \(a=\lfloor D/4\rfloor\). Give each edge the same catalogue with counts \(a,w-a,w-a,a\) for \(00,01,10,11\) respectively. All counts are positive. The common columns now correspond to \(w\)-subsets of \([D]\), and edge feasibility is intersection size \(a\). This equivalence follows from the four counts, and equal counts always allow a labelled bijection between the aligned common rows and the catalogue. The target finite graph on \(w\)-subsets is loopless because \(a<w\).

This target contains a triangle. For \(D=4t\), partition into blocks of four and use the two-element subsets \(12,13,14\) in each block. Combining sets across blocks gives pairwise intersections of size \(t\). For \(D=4t+2\) with \(t\ge1\), use one block of six and \(t-1\) blocks of four. In the six-block use \(123,145,246\), which pairwise intersect in one point, and in the remaining blocks use the previous two-element subsets. Each combined set has size \(2t+1\), again with pairwise intersections of size \(t\). Therefore homomorphism to this target is NP-complete by the [Hell–Nešetřil dichotomy](https://doi.org/10.1016/0095-8956(90)90132-J). The translation to the edge-bag input is polynomial for each fixed \(D\).

The four-row and general balanced reductions are mathematical consequences of the explicit catalogue counts. The Lean files in this note check the position characterization and sparse-agreement equivalence. The [main gluing note](IndexedRowGluing.md) handles unbalanced identical catalogues and the two-row algorithm.
