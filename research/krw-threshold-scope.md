# Threshold outer composition and the missing depth step

The literal bound in Desk question \(\mathrm{og}\text{-}98933\mathrm{b}862\mathrm{ad}1\) follows from restriction. Use the standard De Morgan depth \(D\), equivalently the cost of the binary deterministic Karchmer–Wigderson protocol. Take \(1\le s\le m\), and write \(H=\mathrm{THR}^m_s\circ f\). When \(f\) is nonconstant, fix \(s-1\) of the other blocks to positive inputs and \(m-s\) to negative inputs. The remaining block computes \(f\). Hence \(D(H)\ge D(f)\), and \(s(m-s+1)\le m^2\) gives the requested inequality with the absolute loss \(2\log_2 m\). For constant \(f\), the same inequality holds with both depths zero. If constants are included, a fixed smaller loss coefficient than two fails for \(s\) near \(m/2\). [Desk board](https://opengoat.com/desk/board)

For a meaningful strengthened statement restrict to nonconstant \(f\). Explicit lower bounds available for every such \(f\) are
\[
D(H)\ge
\max\left\{
D(f),\
\left\lceil\log_2\bigl(mL(f)\bigr)\right\rceil,\
\left\lceil\log_2\bigl(\operatorname{ess}(f)L(\mathrm{THR}^m_s)\bigr)\right\rceil,\
\left\lceil\log_2\bigl(s(m-s+1)\lambda(f)^2\bigr)\right\rceil
\right\},
\]
Here \(L(f)\) is minimum formula leaf count, \(\operatorname{ess}(f)\) is the number of essential input variables, and \(\lambda(f)\) is the spectral norm of the bipartite sensitive-edge matrix. These estimates give an unbounded additive improvement when \(\log m\) exceeds the relevant gap between the depth and size measure. For example, if \(\log m\ge2(D(f)-\log L(f))\), the second bound gives \(D(H)\ge D(f)+\tfrac12\log m\). For spectrally tight inner functions the last bound gives the explicit threshold term with the full inner depth. Examples are AND, OR and parity with a power of two inputs.

## Formula and spectral arguments

Restrict all but one block as above. Every surviving literal is from the remaining block, so the original formula has at least \(L(f)\) literals of that block. This holds independently for every block and gives \(L(H)\ge mL(f)\). In the extreme cases \(s=1,m\) it is tight for size by the direct OR or AND of minimum-size inner formulas. A depth-\(d\) binary formula has at most \(2^d\) leaves.

There is also a restriction keeping one variable from each block. For each essential coordinate fix a sensitive edge in that coordinate. Independently in each block choose one of those edges uniformly and restrict the block to the edge. The free variable can be used with the polarity making the inner output equal to the new variable. Every projected formula computes the outer threshold, while the expected number of surviving leaves is at most the original count divided by \(\operatorname{ess}(f)\). This proves the third term. In particular \(\mathrm{THR}^m_2\) requires \(m\log_2 m\) De Morgan leaves, so this bound retains a \(\log_2\log_2 m\) contribution beyond \(\log_2 m+\log_2\operatorname{ess}(f)\). [Krichevskii–Hansel bound, Jukna, Thm. 6.53](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=199)

For the spectral bound let \(u,v\) be unit nonnegative left and right singular vectors for the sensitive-edge matrix of \(f\). In each leaf rectangle of a KW protocol, sensitive edges have the leaf's output coordinate as their unique differing bit. They form a matching, so their sum of \(u_xv_y\) is at most the square root of the rectangle's product mass measured by \(u_x^2,v_y^2\). Cauchy–Schwarz over the leaf rectangles bounds \(\lambda(f)\) by the square root of their number, since their product masses sum to one. This proves \(L(f)\ge\lambda(f)^2\).

On each fixed vector of outer input bits, tensor together the corresponding \(u\) or \(v\) for the disjoint blocks. The resulting vectors are orthonormal because the outer-bit fibers are disjoint. A sensitive edge between fibers changes one block along an inner sensitive edge, keeping the other blocks identical. The compression of the composed sensitive-edge matrix to these tensored vectors is \(\lambda(f)\) times the outer sensitive-edge matrix. The reverse norm inequality follows by bounding each block operator by \(\lambda(f)\) and applying the outer matrix to the vector of fiber norms. On \(\mathrm{THR}^m_s\), the nonisolated bipartite graph is biregular of degrees \(s\) and \(m-s+1\) on the two consecutive weight layers. Its norm is \(\sqrt{s(m-s+1)}\). This gives the last bound. The same floor holds with \(\lambda(f)\) replaced by the negative-weight adversary bound, using its composition property and the formula-size bound for its square. [Spectral sensitivity](https://arxiv.org/abs/2010.12629) · [Spectral adversary and formula size](https://arxiv.org/abs/quant-ph/0501057) · [Negative weights](https://arxiv.org/abs/quant-ph/0611054)

This proof also shows precisely what a distance-one weighted counting argument loses, namely \(D(f)-2\log_2\lambda(f)\). The loss is unbounded. Counting formulas gives Boolean functions on \(n\) inputs with \(D(f)=\Omega(n)\), while \(\lambda(f)\le n\) because every row and column of the sensitivity graph's adjacency matrix has sum at most \(n\).

## Why an averaged inner cost does not recover \(D(f)\)

For any distribution over unlike input pairs of an \(n\)-bit function, a correct deterministic KW protocol can have expected cost \(O(\log n)\). Choose a public random mask and compare the two masked parities. They differ with probability exactly one half on every unlike pair. Once a mask has different parities, bisect the coordinate interval and compare the masked parities on one half. A differing half always exists, so after at most \(\lceil\log_2 n\rceil\) splits a differing coordinate is found. Cap the initial trials at \(\lceil\log_2 n\rceil+1\) and use an \(O(n)\)-bit deterministic fallback. The expected cost is \(O(\log n)\) on every unlike pair. Averaging over the public tapes fixes a tape of that expected cost for the chosen distribution. The fallback ensures correctness on all unlike pairs.

Thus average depth and the worst-case depth \(D(f)\) can differ by a factor \(\Omega(n/\log n)\). An outer floor or a Kraft expectation and tail estimate needs an additional step extracting a worst-case inner protocol to recover the arbitrary \(D(f)\) term. These are mathematical arguments, not Lean declarations.
