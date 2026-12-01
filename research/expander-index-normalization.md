# A whole-circuit barrier from indexed expander-code coordinates

There is an explicit Boolean family, computable by a linear number of gates above arbitrary binary affine probes at AND/OR depth two, that cannot be approximated to a fixed positive uniform error by shallow circuits above a dictionary satisfying the strong short-relation conditions below. This includes binary dictionaries and mixed raw-bit and MOD6 dictionaries. The obstruction concerns a single output. It persists after an arbitrary affine restriction of the data inputs keeping half their dimension. Address inputs remain free. The compiler can choose all its probes, add independent auxiliary bits, and rewrite the entire circuit.

For each member take a binary Tanner code of length \(M\) and dimension \(N\ge M/2\) with a generator matrix \(G\) having columns \(g_e\in\mathbb F_2^N\). Put \(r=\lceil\log_2 M\rceil\). On data \(x\in\mathbb F_2^N\) and address \(a\in\{0,1\}^r\), define
\[
 F(x,a)=\begin{cases}g_e\cdot x & \text{if }a\text{ addresses }e,\\ 0 & \text{otherwise.}\end{cases}
\]
The original circuit is the OR of \([a=e]\land[g_e\cdot x=1]\) over all edges. It uses \(O(M)\) gates when unbounded parity inputs are allowed, and \(O(M^2)\) explicit bits of coefficient and wire data. The family is constructible in polynomial time from a constant-degree expander and a constant-size base code.

## The code with erasures

Use a balanced bipartite \(D\)-regular multigraph with \(m_0\) vertices on each side and second singular value \(\lambda\le d_0/4\). There are \(M=Dm_0\) edge coordinates. At each vertex the incident \(D\) bits must form a word of a fixed binary linear code of dimension at least \(3D/4\) and distance \(d_0\ge cD\) for an absolute \(c>0\). This gives \(N\ge M/2\) because each vertex contributes at most \(D/4\) equations. One construction uses a constant power of the Margulis–Gabber–Galil graph and takes its bipartite double. Powering multiplies the normalized spectral gap parameter by itself, so a single sufficiently large power works for every graph size. A fixed local code with the claimed rate and distance exists by the volume bound and can be found by finite search at this constant length. The graph may have parallel edges, each with its own coordinate. These are standard expander-code ingredients. [Sipser–Spielman](https://cs.yale.edu/homes/spielman/Research/expanders.html) · [Gabber–Galil](https://doi.org/10.1016/0022-0000(81)90040-4)

Erase an arbitrary set \(B\) of edge coordinates. Consider the linear family of words on the remaining coordinates satisfying every local parity check at vertices that touch no erased edge. Identify these words with words on \(M\) coordinates by filling \(B\) with zeros. Set \(\theta=d_0/(4D^2)\) and \(t=2D|B|\). A word in this family has weight at most \(t\) or greater than \(\theta M\).

To prove the gap, let \(S\) be its nonempty support with \(|S|\le\theta M\), and \(v=|L_S|+|R_S|\) be the number of touched vertices. Expansion bounds the number of edges between the touched sets by
\[
 \frac{D}{m_0}|L_S||R_S|+\lambda\sqrt{|L_S||R_S|}
 \le \left(\frac{Dv}{4m_0}+\frac{\lambda}{2}\right)v .
\]
Since \(v\le2|S|\), the mean number of support edges at a touched vertex is at most \(\theta D^2+\lambda\le d_0/2\). At least half of the touched vertices have between one and \(d_0-1\) such edges, so their local word violates a parity check. Each touches an erased edge, and there are at most \(2|B|\) such vertices. Thus \(v\le4|B|\), giving \(|S|\le Dv/2\le t\).

When \(2t\le\theta M\), all words of weight at most \(t\) in the erased family form a subspace. The sum of two has weight at most \(2t\), to which the gap applies. Let \(E\) be the union of their supports. Every coordinate in \(E\) is one on half of this subspace, so \(|E|\le 2t\) by the mean weight bound. Thus every row satisfying the clean checks and nonzero on the remaining coordinates outside \(B\cup E\) has weight greater than \(\theta M\). Lean checks the passage from a weight gap to this common exceptional set. [Erased code supports](ErasedCodeSupports.lean)

## Short representations forced by a single output

Restrict the data to \(x=x_0+Ty\) with \(T:\mathbb F_2^m\to\mathbb F_2^N\) injective and \(m\ge N/2\). The new inputs \(z=(y,a,b)\) are uniform independent bits, with arbitrary auxiliary bit block \(b\). Let \(C\) be a depth-\(d\), size-\(S\) AND/OR/NOT circuit over \(P\) affine ports on \(z\). Each port is either a binary bit or a residue modulo six, used through membership literals. The binary parts form a matrix \(A_2\) with port normals as columns. Any raw-bit ports count as binary columns in this same matrix. Write \(A_3\) for the ternary parts of the modulo-six ports.

Choose an integer \(k\) and suppose the binary columns have no nonempty zero sum at weight at most \(D(r+1)k\). For the mixed model also assume every nonzero ternary combination of weight at most \(k\) has raw support of size at least \(w\). Let \(\rho=\cos(\pi/6)\), \(\epsilon=2^{-r}/64\), and assume
\[
   2(1+5P)^k\rho^w\le\epsilon .
\tag{1}
\]
For the binary-only model the left side may be set to zero. We require \(k\) sufficient for the bounded-independence bound at error \(\epsilon\), applied to a Boolean circuit of depth at most \(d+2\) and size \(O(S+P\log(P/\epsilon))\). It suffices that \(k\) is at least a suitable constant times \(\log^{C_d}(2S+P\log(P/\epsilon))\log(1/\epsilon)\). [Harsha–Srinivasan, Corollary 14](https://arxiv.org/abs/1604.08121)

If \(C\) has uniform error at most \(\eta\) for the indexed output, the set \(B\) of addresses of edge coordinates with conditional error above \(1/4\) has \(|B|\le 4\eta 2^r\le 8\eta M\). For each \(e\notin B\) let \(u_e=T^\top g_e\) and \(h_e(y)=(-1)^{g_e\cdot x_0+u_e\cdot y}\).

Each \((u_e,0\text{ on }b)\) must be the projection away from \(a\) of a sum of at most \(k\) binary columns. For \(u_e=0\), take the empty sum. Otherwise consider the two normalized laws on \(z\) with densities \(1\pm 1_{a=e}h_e(y)\) relative to uniform. They are nonnegative and have mean one. The expectations of the acceptance bit of \(C\) under these laws differ in magnitude by at least \(2^{-r}/2\), because at address \(e\) its sign agrees with \(h_e\) with probability at least \(3/4\).

In the absence of the claimed short representation, the pure binary nonconstant moments of both pushed-forward laws on the ports vanish up to order \(k\). The uniform part vanishes by the binary girth. After inserting \(1_{a=e}h_e(y)\), summing over the other raw coordinates vanishes unless the projected phase matches \((u_e,0)\). For a nonzero ternary part, both the unconditioned moment and the extra signed term are bounded by \(\rho^w\). For the signed term, expand \(1_{a=e}\) into binary characters with total coefficient absolute sum one. Multiplication by any binary character leaves the ternary coefficient and its support unchanged. This proves the bound without any restriction on where the nonzero ternary coefficients occur.

Under (1) each law can be repaired to exact \(k\)-wise uniformity with variation cost \(\epsilon\). The dyadic residue coupling and the Boolean fooling theorem add at most another \(2\epsilon\) per law. The repaired laws are both compared with the same product law on the ports. Their original acceptance expectations can thus differ by at most \(6\epsilon<2^{-r}/2\), a contradiction. For binary ports alone the moment repair and residue coupling are unnecessary. This use of two raw input laws treats the full circuit as one function and does not require it to decode any specified old wire. [Moment repair and residue coupling](coded-modular-probes.md#from-approximate-residue-moments-to-boolean-fooling)

## Relations after forgetting the address

Choose short representative vectors \(p_e\in\mathbb F_2^P\) for the good coordinates. Their evaluation by \(A_2\) is \((u_e,\nu_e,0)\) for some address offset vector \(\nu_e\). At a clean vertex each local parity check is a relation on at most \(D\) old columns, whose projected data parts also sum to zero. The corresponding sum of short representatives has weight at most \(Dk\) and evaluations supported only on the address coordinates.

Among all these check sums choose at most \(r\) representatives whose evaluations form a basis of their evaluation span. Any other check sum equals a combination of this chosen list. Subtracting that combination gives a binary zero relation in the full dictionary of weight at most \(D(r+1)k\), so it is empty. Delete the union of the supports of the chosen list, of size at most \(rDk\), from the short representatives. After this deletion every row of the representative matrix, viewed across the good code coordinates, satisfies all checks at clean vertices.

Drop also the exceptional edge coordinates \(B\cup E\) in the rank count. Before deleting any dictionary coordinates, the rank on these remaining columns is at least \(m-|B|-|E|\): the matrix of projected data normals is the image of the representatives, and deleting one column loses at most one from its rank. Deleting the \(rDk\) dictionary coordinates loses at most that much further rank. Hence at least \(m-|B|-|E|-rDk\) nonzero remaining rows are seen on the columns outside \(B\cup E\). Each such row has total weight greater than \(\theta M\) on the good columns by the weight gap and localization theorem. Each good column still has weight at most \(k\). Double counting gives
\[
   k\ \ge\ \theta\bigl(m-|B|-|E|-rDk\bigr).
\tag{2}
\]

Choose an absolute positive \(\eta\) small enough that \(2t\le\theta M\) and \(|B|+2t\le M/8\) whenever \(|B|\le8\eta M\). Then \(m\ge M/4\) makes (2) imply \(k(1+\theta rD)\ge \theta m/2\). In particular, when the chosen \(k\) is smaller than a suitable constant times \(m/(r+1)\), the shallow approximation is impossible.

Consequently any fixed-depth polynomial-size whole-output rewrite into polynomially many ports with binary girth \(\Omega(N/\log N)\) and ternary distance \(w=\Omega(N)\) fails even at the fixed uniform error \(\eta\). At these parameters, a polylogarithmic \(k\) meets the desired fooling error, respects the required girth multiple, and satisfies (1). The same calculation permits \(S=\exp(N^{c_d})\) for sufficiently small \(c_d>0\) with a polynomial number of ports. The explicit family therefore separates unrestricted binary affine probes from this certified class at the level of functions, including constant-error approximation.

## Application to a sparse pinned formula

Use \(N+r\) pin bits for the data and its index. Compute the address function by ordinary fan-in-two gates and impose the corresponding Tseitin equivalences in a width-three pinned CNF. There are \(O(M^2)\) free bits and literal occurrences, and a unique extension for every pin word. Its output bit is \(F\). The sparse cover flag for that bit and the clear-phase ordered cut at one fixed witness-scan address both read \(F\), with the output bit first in the witness order. The addressed data index is part of the pinned input and remains free in this restriction. Thus the same obstruction applies to exact compilation of either of these two fixed-output queries, and to approximations of their restricted functions. [Fixed-output transfer](coset-depth-three.md)
