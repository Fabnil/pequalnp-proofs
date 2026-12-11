# Gluing indexed binary row tables on overlaps

Let each bag $B$ be a set of Boolean variables with a catalogue of exactly $D$ complete rows, indexed by $[D]$. A labelled gluing chooses a permutation $\pi_B$ from common row indices to catalogue indices, independently for each bag. The choices must give the same bit at $(x,i)$ in every bag containing variable $x$, for every common row index $i$. Equal catalogue rows retain distinct labels. This is the convention in the [theta endpoint-count card](https://opengoat.com/c/pnp/t/bb954721f627cf7a702fcae587457b2bb8c1b11ceb6ff756601310896db1b16f.json).

For a common separator, such as the two endpoints shared by the three theta paths, equal separator histograms are sufficient. In each separator class, pick a bijection from the reference bag's row indices to the other bag's row indices. A class of size $m$ contributes $m!$ choices. More generally, on a rooted tree of bags with the running-intersection property, equal histograms on every tree edge suffice. Starting with the root order fixed, choose the bijections from each parent to each child. Agreement propagates along the connected subtree containing any variable. The labelled choices multiply over tree edges and separator classes.

## Up to two rows

For one row, gluing requires just equality on overlaps. For two rows, write the catalogue column of variable $x$ in bag $B$ as $(a_{Bx},b_{Bx})$. Every pair of bags sharing $x$ must have columns of equal weight. If those columns are constant, this condition already gives the required equality. In the nonconstant case, the column at row $i\in\{0,1\}$ is $a_{Bx}\oplus i$ before swapping. Let $s_B\in\{0,1\}$ record whether bag $B$ swaps its rows. For a shared nonconstant column in bags $B,C$, agreement is exactly

$$
s_B\oplus s_C=a_{Bx}\oplus a_{Cx}.
$$

For each shared variable it is enough to compare all occurrences to one reference occurrence. Treat the resulting equations as edges of a graph on bags, labelled by their right-hand sides. Check consistency by propagating a swap bit choice from a root of each component. A conflicting label gives no gluing. Otherwise both root choices extend uniquely and independently in each component, so there are exactly $2^c$ labelled gluings for $c$ components, including isolated bags. A bag with two identical rows can still contribute two distinct permutations, even though swapping it gives the same common table.

## Three rows

For every edge $\{u,v\}$ of an arbitrary simple graph, choose one order $(u,v)$ and make a bag with the identical ordered catalogue

$$
(1,0),\qquad (0,1),\qquad (0,0).
$$

The two columns in each bag have one 1 and two 0s. Any two distinct bags intersect in at most one vertex, so all pairwise overlap histograms agree. Nevertheless, a gluing exists exactly when the graph is 3-colourable.

Indeed, for each nonisolated vertex $v$, let $c(v)$ be the common row index containing its unique 1. The two endpoints of any edge have different such indices because the catalogue excludes $(1,1)$. Isolated vertices can use an arbitrary colour. Conversely, from a proper colouring place the two endpoint 1s in rows $c(u),c(v)$ and use $(0,0)$ in the remaining row. This specifies the unique catalogue permutation for that edge, since its three rows have distinct labels and values. On graphs without isolated vertices the labelled gluing count therefore equals the proper colouring count with three named colours. For example, the six edge bags of $K_4$ pass every pairwise count check but cannot be glued.

The construction has one two-column bag per edge. With $D$ fixed, the decision problem is in NP by guessing the bag permutations and checking overlap consistency directly. The three-row case is NP-complete even for planar variable–bag incidence graphs with each variable in at most four bags. The incidence graph is the edge-subdivision graph of the source graph, and the source can be planar 3-colourability at maximum degree four. [Garey, Johnson and Stockmeyer, Theorems 2.2 and 2.3](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/JohnsonDavid2.pdf#page=10)

For any fixed $D>3$, extend each edge catalogue by $D-3$ further labelled copies of $(0,0)$. Feasibility now coincides with proper $D$-colourability. A reduction from 3-colourability adds a clique of $D-3$ vertices joined to every old vertex, using the extra colours on the clique. Given a proper colouring, each edge has $(D-2)!$ labelled choices for the zero rows. The sharp threshold for existence on arbitrary overlaps is therefore two versus three rows.

[IndexedRowGluing.lean](IndexedRowGluing.lean) checks the edge-catalogue equivalence at every row count $D\ge 2$, three-row permutation uniqueness, the $K_4$ obstruction, and the exact reduction of two-row gluing to pairwise parity constraints. The input-size and complexity deductions above are mathematical consequences of these equivalences.
