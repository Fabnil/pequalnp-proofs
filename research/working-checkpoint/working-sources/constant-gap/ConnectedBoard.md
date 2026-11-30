# Connecting degree-three perfect-cover boards

Let \(B\) be a finite set of triples, and let \(M=|B|\). Write \(I(B)\) for the bipartite incidence graph with one vertex for every row and every appearing label \((i,j)\), where \(i\) is the bank. A perfect cover is a set of rows meeting each appearing label exactly once. Suppose the label degrees are at most three and \(I(B)\) has no cycle of length at most \(2h\). These are the degree and `NoShort h B` hypotheses of the checked matching construction.

There is a nonempty board \(B'\) with connected incidence graph, the same degree and girth bounds, and \(|B'|\le 3M+1\). There are an injective row map \(\iota:B\hookrightarrow B'\), a bijection \(W\mapsto W'\) of perfect covers, and an integer \(0\le K\le M+1\) such that

\[
\iota(e)\in W' \iff e\in W,\qquad |W'|=|W|+K.
\]

Consequently, giving \(\iota(e)\) the original weight of \(e\) and every other row weight \(1\) preserves both optimum values up to adding \(K\). This holds on every input and preserves the weight alphabet \(\{1,2\}\). The membership identity also preserves the existence of a perfect cover under arbitrary Boolean enable flags on the old rows when every other row is enabled.

## Creating one port per component

A component containing a label of degree at most two already has a port. In each other component, let \(t\) be its number of row vertices and let \(G\) be its incidence graph. Every row and label has degree three, so \(G\) is a connected cubic bipartite graph with \(t\) vertices in each shore. Properly color its edges with the three banks. To obtain the coloring, a regular bipartite graph of positive degree \(d\) satisfies Hall's condition since the \(d|S|\) edges from any subset of a shore land at vertices of capacity \(d\). Remove a perfect matching and repeat for degrees two and one.

In a separate copy of \(G\), delete a non-cut vertex \(z\). A leaf of any spanning tree suffices. Put \(H=G-z\) and call the shore containing \(z\) before deletion the first shore. Choose an original row \(e\) in the component and replace it with the following gadget.

- Each edge of \(H\) is a fresh coordinate label in its edge-color bank, shared by the two endpoint rows.
- Each vertex of \(H\) defines a row. A neighbor of \(z\) has only two internal labels and uses \(e\)'s label in the missing bank. The three neighbors of \(z\) are distinct and their missing banks are distinct.

All new rows are distinct. Two gadget rows can share an internal label only along their edge of the simple graph \(H\), and each old external label is used by only one gadget row. Each gadget row has at least two fresh labels, so it differs from every retained old row. Original label degrees stay unchanged, every new label has degree two, and any new label provides a port. The modified component remains connected. Every component of the old incidence graph with the row vertex \(e\) deleted contains a neighbor of \(e\), and the gadget reconnects all three neighbors.

Every internal label must be covered exactly once. Thus the selected endpoint bits alternate across each edge of the connected graph \(H\), and the gadget has exactly two modes. It selects either the first shore of size \(t-1\) or the second shore of size \(t\). All three attachment rows lie in the second shore. The first mode represents \(e\) absent and the second represents \(e\) present. These modes meet the old three labels in exactly the same way as the original row bits. Choose any one second-shore row as \(\iota(e)\); all other original row images are retained rows. The extension is unique, adds \(t-1\) to cover cardinality, and adds the same constant to cover weight under the stated extension.

A cycle inside the gadget traverses the edges of a cycle in \(H\), each subdivided by one coordinate label. Its length is therefore larger than \(2h\). A simple cycle meeting both the gadget and the retained component uses exactly two of the three attachment edges, since the number of transitions between the parts is positive and even. Its internal portion traverses a simple path of length \(\ell\) in \(H\) between distinct neighbors of \(z\). That path together with \(z\) formed a simple cycle of length \(\ell+2>2h\) in \(G\). The corresponding portion of the new cycle already has length \(2\ell+2\ge \ell+2\) with the attachment edges included. Cycles entirely among retained vertices have the original bound.

## Joining the components

Index the \(C\) components by \(1,\ldots,C\) and let their chosen ports be \(u_i\), in bank \(a_i\). Add rows \(F_0,\ldots,F_C\) with pairwise fresh labels in all three banks. For each \(i\), add a row \(J_i\) through \(u_i\), a label of \(F_{i-1}\) in bank \(l_i\), and a label of \(F_i\) in bank \(r_i\), where \(\{l_i,r_i\}=\{0,1,2\}\setminus\{a_i\}\). Choose the order of the banks from left to right so that \(l_i\ne r_{i-1}\) when \(i>1\). At most one of the two choices is excluded.

Each backbone row \(F_i\) has a private label, which forces it into every perfect cover. Every connector row \(J_i\) shares labels with forced rows and hence is absent from every perfect cover. The degree of a port increases by one, and every fresh backbone label has degree one or two. The backbone incidence graph is a path with extra leaves. Each modified component is attached to it by one bridge, so there are no new cycles. The construction is also valid for \(C=0\), when \(B\) is empty and \(F_0\) is the unique row of \(B'\) and of its only perfect cover.

## Bounds and application

Let \(S\) be the set of saturated components, and write \(t_i\) for their old row counts. The row increment from each replacement is \(2t_i-2\). The joining step adds \(2C+1\) rows. Hence

\[
K=C+1+\sum_{i\in S}(t_i-1)\le M+1,\qquad
|B'|=M+\sum_{i\in S}(2t_i-2)+2C+1=M+2K-1\le 3M+1.
\]

The inequalities follow from \(\sum_{i\in S} t_i+(C-|S|)\le M\), since each remaining component has at least one row. A perfect cover of \(B'\) restricts to the unique forced backbone choice and the two-mode choices inside each replaced component, so the construction also preserves unsatisfiability. For \(M=rT>0\) replicated rows, this gives \(O(rT)\) rows and retains the same absolute incidence-girth lower bound. When \(r\) is polynomially bounded in \(T\), a logarithmic girth bound in \(T\) remains logarithmic in the new size. Each replacement obtains the required girth from the original cubic component using only that component's linear row budget.

The input has exactly \(|B'|\) binary weights. If the fixed board is encoded as well, renumber each bank's appearing labels consecutively. Each bank uses at most \(|B'|\) names, so the board description takes \(O((M+1)\log(M+2))\) bits. For a satisfiable nonempty board with old cover size \(q\), each bank has \(q\) appearing labels, and counting incidences in that bank gives \(M\le 3q\). With weights in \(\{1,2\}\), either optimum \(f\) is at least \(q\), so \(f+K\le 5f\). An approximation with absolute error at most \(\eta(f+K)\) to the connected value therefore gives absolute error at most \(5\eta f\) after subtracting \(K\).

The particular board in `clique_weight_board` already has a port in every component. Any component containing a `piece hs K K₀ t` has a private label by `piece_off` in either bank different from `K₀.1`. Its label lies in the range handled by `CoverModel.private_every`, and its ambient degree is exactly two by the private-label calculation in `abstract_degrees`. Trimming and copying preserve the upper bound of two. A component containing only `diagonal` rows consists of one row, as distinct diagonals have disjoint labels, and every label has degree one there. Thus for this board the joining step alone suffices, with \(K=C+1\). [Private-label counts](</Users/alexey/Desktop/Study/P and NP slop/research/HighGirthResolutionTripleCover.lean:2597>) · [Checked clique board and copies](</Users/alexey/Desktop/Study/P and NP slop/research/MonotoneRealBinaryMatching.lean:449>)

The checked `Switch` gives a related two-mode construction with two degree-one ports in a single bank. The port splitter above uses the same alternating-cover principle with three attachments in distinct banks. [Checked switch and `NoShort`](</Users/alexey/Desktop/Study/P and NP slop/research/HighGirthResolutionTripleCover.lean:2059>)
