# A short rank-two clock with one unread bit per transition

Consider \(m\ge1\) rows of \(B\ge2\) raw Boolean bits. The decoder may make at most \(B-1\) reads at any fixed letter address. There is a uniformly addressable word over the two full saturated unit shifts, with a singleton start, a fixed probe and the final top state forbidden, such that every table gives a safe graph of full rank exactly two. The probe is forced to one exactly when some row is empty. Its horizon and width satisfy
\[
 \log_2(T+2)=O\!\left(\log_2(m+1)+\frac{m}{2^B}\right),
 \qquad
 \log_2(N+1)=O(\log_2(m+1)).
\]
The graph parameters and clock layout are independent of the raw table. A letter is computed in time polynomial in \(B\) and its address length. In particular, for \(B=\Theta(\log m)\) and \(B\ge\log_2 m-O(1)\) the horizon is polynomial in \(m\) and each address is decoded in time polynomial in \(\log m\). The same width and address bound permit more than \(B-1\) reads as well.

## An odd omitted pattern costs one query less

For an odd-weight nonzero pattern \(p\), list its \(s_p\) marked positions in increasing order and walk from \(v^0=0^B\) to \(v^{s_p}=p\) by setting those positions in order. Write \(e_j(x)\) for the indicator that all bits of \(x\) except the \(j\)-th flipped position agree with the corresponding common bits of \(v^{j-1},v^j\). Then
\[
 e_j(x)=[x=v^{j-1}]+[x=v^j],\qquad
 E_p(x):=\sum_{j=1}^{s_p}(-1)^{j-1}e_j(x)=[x=0^B]+[x=p].
\]
The interior path vertices cancel and the odd number of edges retains both endpoints with positive coefficient. Each \(e_j\) needs at most \(B-1\) raw reads. The score \(E_p\) is nonnegative and is zero exactly on the nonempty rows distinct from \(p\). If every chosen \(p\) is supported on the first \(b_0\) coordinates, there are \(b_0\) fixed term slots per row. Index the slots by the original coordinates in this range and use a zero term when that coordinate is absent from \(p\). Its sign otherwise comes from the number of earlier marked coordinates in \(p\).

Lean checks that fixing every coordinate except the flipped one specifies the two endpoints of the edge, and that the alternating sum for an odd path keeps both endpoints. [Lean](OddPathCylinder.lean) · [Axiom audit](OddPathCylinder.audit.log)

## A short address for the omitted patterns

For \(B\ge3\), put
\[
 s=\min\!\left(\left\lfloor\frac{B-1}{2}\right\rfloor,
        \left\lceil\frac{\log_2(2m)}2\right\rceil\right),
 \qquad M=2^{2s},\qquad b_0=2s+1 .
\]
Identify the vertex set \(V=(\mathbb Z/2^s\mathbb Z)^2\) with the odd patterns whose first \(2s\) bits label a vertex, whose next bit fixes odd parity, and whose remaining bits are zero. Partition the rows into \(G=\lceil 2m/M\rceil\) consecutive blocks of at most \(M/2\) rows. For each block the omitted-pattern choices not occurring in that block form an allowed set \(A_i\subseteq V\) of density at least \(1/2\). For \(B=2\), use the two singleton patterns, one row per block, \(b_0=2\) and the complete two-vertex walk with loops. Then \(M=2,\ G=m\).

For \(B\ge3\), the eight labelled transformations of the Margulis–Gabber–Galil graph are
\[
 (x\pm2y,y),\quad(x\pm(2y+1),y),\quad
 (x,y\pm2x),\quad(x,y\pm(2x+1))
 \pmod{2^s}.
\]
Together with eight copies of a self-loop these give a lazy degree-16 walk. Its normalized adjacency is nonnegative in spectrum and on the mean-zero space has norm at most \((1+5\sqrt2/8)/2<19/20\). The 64-step walk gives a labelled constant-degree multigraph of degree \(D=16^{64}\) with normalized norm at most \(1/8\) on that space. [Normalized spectral bound and the exact graph](https://devel.isa-afp.org/thys/Expander_Graphs/Expander_Graphs_MGG.html) · [Gabber and Galil](https://doi.org/10.1016/0022-0000(81)90040-4)

This walk graph meets any such sequence of allowed sets. Let \(W_i\) be the endpoints of walks staying in \(A_1,\ldots,A_i\). Its first density is at least \(1/2\). If \(W_i\) has density \(\alpha\ge1/4\), the set of vertices with no neighbor in \(W_i\) has density at most \((1/8)^2/\alpha\le1/16\). This is the expander-mixing inequality for a pair with zero edges, using indicator norms at most the square roots of their densities. Intersecting the neighbor set with \(A_{i+1}\) then gives \(W_{i+1}\) density at least \(7/16\). For the complete two-vertex walk, nonempty allowed sets can be visited in any order, and take \(D=2\).

Enumerate \(K=M D^{G-1}\) labelled walks, including repetitions of vertex sequences. A walk supplies its \(i\)-th vertex pattern to every row in block \(i\). If all rows are nonempty then some walk makes every row pay zero. If a row is empty then every walk pays at least one. The address of a walk consists of its starting vertex and fixed-size edge labels, so it has \(\log_2 M+O(G)\) bits. The choice of \(s\) ensures \(\log_2 M=O(\log(m+1))\), \(b_0=O(\log(m+1))\), and \(G=O(1+m/2^B)\).

## Exact word and forced probe

Write \(R=mb_0\), \(H=4R+2\), and \(N=H+1\). Use start state 2, probe state 2 at the boundary of two scans, and forbid \(N\) at the end.

For each candidate walk the first scan uses the following excursion. Start with \(2R\) up steps. Process its \(R\) padded signed terms of \(\sum_i E_{p_i}(x_i)\). For a term of value \(-1,0,1\), emit \(UU,UD,DD\), respectively. The scan thus stays within the signed heights \([0,4R]\) and ends at \(2R-2\sum_i E_{p_i}(x_i)\). Take \(H-2R\) more up steps, then reverse and negate the whole excursion's first half. This returns to zero in exactly \(2(H+2R)\) letters. The maximum is at most \(H\), with equality exactly when every row pays zero for this candidate. The first scan therefore attains \(H\) exactly if no row is empty.

In the second scan each row gets one excursion. Begin with \(H-4\) up steps. Split the row into its first \(B-1\) positions and its last position. For each group emit \(UU\) if all its bits are zero and \(UD\) otherwise. Reverse and negate again to return to zero. The length is \(2H\) and the maximum is \(H\) exactly on an empty row. Each group test takes at most \(B-1\) reads. End the entire word with \(H-1\) up steps.

Exactly one scan attains \(H\), every excursion stays nonnegative, and the terminal signed height is \(H-1\). The full signed range is \(H\), so the saturated product on \([0,N]\) has rank two. The initial state 2 clips to 1 in the shifted coordinates and ends at \(N-1\), giving safety. On a no-empty table the first scan attains \(H\), so the start is at 1 at the probe. The second scan and terminal ascent have maximum \(H-1\); from 2 they end at \(N\), forcing the probe to zero. On a table with an empty row the first scan has maximum at most \(H-1\), so the start reaches the probe at 2 and forces it to one. This is the saturated clipping and separated-peak criterion. [Lean certificate](OrderedRankTwoProbeCertificates.lean)

For the opposite polarity, swap the two catalogs of excursions and keep the final ascent. The catalog before the probe attains \(H\) exactly on the empty-row event. The endpoint argument gives the reversed forced label at the new boundary, with the same horizon, width, rank and read bound.

The probe time and horizon are \(t=2K(H+2R)\) and \(T=t+2Hm+H-1\). Dividing by the public block length and reading fixed-width walk fields gives the walk and position within the excursion. To recover the pattern for a row, apply the affine walk updates through its block. Mirrored positions are reversed and the decoded letter is negated. An edge indicator checks the \(B-1\) specified cells of the corresponding row. All timing arithmetic is public; only the cell tests use the raw table.

## Where the address estimate is tight

For candidates that specify an omitted odd pattern independently of the input at each row, each candidate covers exactly \((1-2^{1-B})^m\) of the product law of uniform odd rows. Any family covering every no-empty input needs at least \((1-2^{1-B})^{-m}\) candidates, so a candidate address takes \(\Omega(m/2^B)\) bits. The same lower bound applies to any score architecture that accepts exactly when a sum of nonnegative row penalties of degree at most \(B-1\) is zero, with each penalty strictly positive at the zero row. The alternating sum over a \(B\)-bit row shows that a penalty positive at zero and nonnegative everywhere must be positive at some odd row.

Independently, any deterministic clock with at most \(B-1\) reads per transition must have \((B-1)T\ge mB\). Evaluate the letters and simulate the graph to obtain a deterministic raw query algorithm for the empty-row decision. An adversary can return zero to the first \(B-1\) distinct queries in each row and one to its last query. Before every row has reached its last query, changing a still incomplete row to all zero gives the opposite answer on the same transcript. Thus \(\log(T+2)=\Omega(\log(m+1))\) for the full clock model.

When each letter reads within a single row fixed by its address, the matching bound on the total address length is \(\Omega(\log(m+1)+m/2^B)\). The stronger lower bound requires analysis of the two tests in the residual prefix certificate. The schedules here use just one row per letter and attain the bound. [Lower bound for one row per letter](row-additive-clock-bound.md)
