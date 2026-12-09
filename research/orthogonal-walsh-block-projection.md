# A smaller deterministic clique projection by orthogonal Walsh blocks

The [monotone clique projection](monotone-clique-projection.md) uses a signed matrix indexed by graph vertices, with weight \(+1\) on the diagonal, \(0\) on edges and \(-1\) on nonedges. Its ideal rectangle optimum equals the clique number. Replace the zero weights by the balanced signs defined below. This reduces the deterministic projection to the exact Desk threshold from matrix order \(O(rv^5+q^rr^4)\) to **\(O(rv^4+q^rr^4)\)** over every fixed finite field \(\mathbb F_q\). For fixed field and rank the rigidity gap at the threshold is \(\Omega(N^{3/2})\), and the monotone and witness-decoding properties are preserved.

## Walsh blocks with disjoint Fourier subspaces

Let \(v\) be the vertex count. Take the smallest power of two \(v_0>v\), and identify the padded vertex labels with \(\mathbb F_2^{\log_2 v_0}\). Use distinct nonzero labels for the real vertices. Let \(w\) be a power of two and set \(h=v_0 w\). Within each block label the local row by \((a,c)\) and the local column by \((b,d)\), where \(a,b\in\mathbb F_2^{\log_2 v_0}\) and \(c,d\in\mathbb F_2^{\log_2 w}\). On block \((i,j)\) define the sign
\[
 H_{(i,a,c),(j,b,d)}=(-1)^{\langle a,j\rangle+\langle i,b\rangle+\langle c,d\rangle}.
\]
For a nonzero vector label, its character has zero sum. Thus each used block has every row sum and every column sum zero. Let \(u_i(a)=(-1)^{\langle a,i\rangle}/\sqrt{v_0}\). The \(u_i\)'s are an orthonormal basis of \(\mathbb R^{v_0}\). Let \(W_w\) denote the order-\(w\) Walsh matrix over the reals, with \(W_w^\mathsf T W_w=wI\).

On real vectors the block \((i,j)\) is \(v_0(u_j u_i^\mathsf T)\otimes W_w\). It maps the \(u_i\otimes\mathbb R^w\) subspace of column group \(j\) to the \(u_j\otimes\mathbb R^w\) subspace of row group \(i\), and is zero on the orthogonal complement of that input subspace. These input subspaces are mutually orthogonal over distinct block pairs \((i,j)\). The corresponding output subspaces are mutually orthogonal as well. In particular for every set of kept blocks \(E\), the masked matrix \(H_E\), zero on the remaining blocks, has
\[
 \|H_E\|_{2\to2}\le v_0\sqrt w=\sqrt{v_0h}.
\]
Explicitly, decompose the input in column group \(j\) as \(\sum_i u_i\otimes\eta_{ij}\). After applying the kept blocks, the squared output norm is \(v_0^2w\sum_{(i,j)\in E}\|\eta_{ij}\|^2\), at most \(v_0h\) times the squared input norm. Cropping to the real vertex groups preserves the bound.

Lean checks the [finite masked Gram identity](MaskedWalshGram.lean) assuming the two character orthogonality identities, including the cancellation across distinct column groups under arbitrary block masks. The real operator-norm estimate is given above. [Axiom audit](MaskedWalshGram.audit.log)

The binary graph matrix still has all ones on diagonal groups, zeros in nonedge blocks, and copies edge bit \(x_{ij}\) into the positive slots of \(H_{ij}\). Its signed difference from the inflated ideal matrix is exactly the mask retaining the edge blocks. For a rectangle with row and column indicator vectors \(u,z\), both norms are at most \(\sqrt{vh}\). Its deviation from the ideal score is therefore at most
\[
 |u^\mathsf T H_E z|\le vh\sqrt{v_0h}.
\]
Choose \(h\) to be the smallest value of the prescribed form \(v_0w\) strictly greater than \(16v^2v_0\). Then \(h=\Theta(v^3)\) and the deviation is strictly less than \(h^2/4\) on every rectangle, for every graph. Each bit still enters only through fixed positive slots of two blocks. The mirror anchor cancels the resulting Hamming weight in the same manner as before and doubles its multiplicity to at most \(4h^2\).

## Consequences at the exact threshold

The graph matrix now has order \(vh=\Theta(v^4)\), and the mirror anchor grows it by a constant factor. Apply the same rank-group and pad construction with the same formula \(d=\kappa-(k-1/2)h^2\) for the graph-independent budget. The resulting size is \(O(rv^4+q^rr^4)\), the thresholds remain admissible with \(t=\lceil(r+1)/2\rceil\), and the two sides are separated by more than \(h^2/4\). For fixed \(q,r\) this is \(\Omega(N^{3/2})\). The field-uniform rank lift instead gives order \(O(rv^4+(r+1)^{O(r)})\) with one output valid for all fields. The [witness decoder](decode-near-rigidity-witness.md) uses only the same pointwise discrepancy bound and therefore applies with the new blocks. [Exact-rigidity padding](exact-rigidity-padding.md)

For example, the monotone lower bound \(v^{\Omega(k)}\) for \(k=\lfloor v^{1/4}\rfloor\) now gives \(\exp(\Omega(N^{1/16}\log N))\) on the promised projected instances for fixed field and rank. The entries of each projected matrix are the inputs of the rigidity circuit, and their count is \(N^2\). [Cavalar, Kumar and Rossman](https://pmc.ncbi.nlm.nih.gov/articles/PMC9705498/)

## Barrier for balanced block replacement

Consider the construction class with a common block side \(h\), a constant \(+1\) diagonal block, constant \(-1\) nonedge blocks, and arbitrary row/column-balanced signs on the zero blocks. The following obstruction uses only balance, and applies to the threshold prescribed by ideal clique-score calibration.

For any \(3\le k\le v/2\), make a graph consisting of \(k-3\) mutually adjacent vertices joined to both sides of a complete bipartite graph on the remaining vertices. Its clique number is \(k-1\). Use the full groups of the \(k-3\) vertices on both sides of a rectangle, together with partial row groups in one independent side and partial column groups in the other. The full diagonal groups contribute \((k-3)h^2\). All edge-block contributions involving a full group vanish by row or column balance. The two independent sides each have \(\Theta(v)\) vertices; take equal-sized collections of groups on them. The remaining cross matrix is a square zero-total sign matrix of order \(m=\Theta(vh)\).

Every zero-total square sign matrix of order \(m\) has a rectangle of positive sum \(\Omega(m^{3/2})\). To see this, choose independent random row signs \(\varepsilon_i\). For every column, the expectation of the absolute signed column sum is \(\Omega(\sqrt m)\): its second moment is \(m\), its fourth moment is at most \(3m^2\), and Paley–Zygmund gives a constant probability of magnitude at least \(\sqrt{m/2}\). Choose column signs to match the signs of the sums. Some signed bilinear score is at least \(c m^{3/2}\). Split rows and columns by their chosen signs. Because the total matrix sum is zero, the signed score equals twice the sum of the two same-sign rectangles. One of these rectangles has sum at least \(c m^{3/2}/4\).

This makes the no-instance score at least \((k-3)h^2+c'(vh)^{3/2}\). To keep it below \((k-1/2)h^2\) requires \(h=\Omega(v^3)\). For fixed \(k\) there is also an obstruction to any fixed threshold in this block-replacement model. A yes graph with just one \(k\)-clique and isolated vertices has signed optimum at most \(k^2h^2\). For two diagonal components, write the score of any rectangle as \(z_1+z_2-r_1c_2-r_2c_1\), where \(r_i,c_i\) count selected rows and columns in component \(i\). If \(r_1\le r_2\), then \(z_1\le r_1c_1\le r_2c_1\), and the rectangle scores at most \(z_2\). If \(r_2\le r_1\), its score is at most \(z_1\). Induction reduces the maximum to a single component. The same no-instance exceeds the whole yes bound if \(h=o(v^3)\). This gives a limitation on balanced uniform block replacement.
