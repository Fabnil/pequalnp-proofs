# Periodic backward cuts for a single Horn guard

Consider a stationary update \(F\) on \(m\) Boolean state bits. Each output is a constant or a conjunction of input bits. The actual edge from \(x\) to \(F(x)\) is present exactly when a designated old-state bit \(x_e\) is zero. The horizon is \(L\) and every state at the last layer is forbidden. The start predicate can be arbitrary. The graph of each binary AND uses three Horn clauses of width at most three. Thus updates with at most two inputs per conjunction give the partial deterministic Horn 3-CNF model with one deleting unit used in the [SAT reduction](global-schaefer-time.md).

Write \(\tau=L-i\) for the remaining time at layer \(i\), with \(h=\lceil\log_2(L+1)\rceil\) bits. On any safe instance a coherent cut, monotone in both the state and these time bits, has size
\[
O\bigl(1+h+m\min\{L,7n^2+P\}\bigr).
\]
Here \(n\le m+1\) counts the relevant vertices of the dependency graph, including a constant-zero vertex if needed, and \(P\) is the least common multiple of the cyclicities of its cyclic strongly connected components. In particular \(P\le g(n)\), Landau's maximal permutation order, so the bound is \(O(h)+\exp((1+o(1))\sqrt{m\log m})\). A compiler takes time polynomial in the explicit description and the displayed size bound. If \(P\) is polynomial in the description size, this gives a polynomial-time compiler with monotone output even for a binary horizon.

## Exact backward labels are unary walk questions

Use a dependency edge \(a\to b\) when the conjunction defining \(F_a\) uses bit \(b\). The empty conjunction gives constant one. For constant zero use a dependency edge to a new vertex whose bit stays zero by a self-loop. Take only the vertices reachable from \(e\) and denote their number by \(n\).

Let \(R_t(a)\) be the set reached from \(a\) by a directed walk of exactly \(t\) edges, including \(R_0(a)=\{a\}\). Distributing conjunction over a union of supports gives, by induction,
\[
(F^t x)_a=\bigwedge_{b\in R_t(a)}x_b.
\]
A factor from the constant-zero vertex evaluates to zero. Thus \(R_t(e)\) is also the set of possible endpoints of a unary automaton that reads \(t\) symbols from \(e\). Taking the zero bits as its accepting vertices, the root is one exactly when the automaton has no accepting walk of length \(t\). Missing lengths of unary automata are a classical source of complexity. [Stockmeyer and Meyer, Theorem 6.1](https://people.csail.mit.edu/meyer/meyer-stockmeyer-word-probs.pdf#page=8) · [To, Unary finite automata vs. arithmetic progressions](https://arxiv.org/abs/0812.1291)

A suffix of length \(\tau\) fails exactly when its hypothetical orbit has root one at some time \(t<\tau\). Hence the backward label is
\[
D(\tau,x)=\bigvee_{0\le t<\tau}\ \bigwedge_{b\in R_t(e)}x_b.
\]
It is zero at \(\tau=0\). It accepts every designated start by safety. At a present edge it satisfies \(D(\tau,x)=D(\tau-1,F(x))\) since the guard permits that first step. These facts give coherence. If another coherent cut labels \(x\) true and \(D(\tau,x)=0\), the entire remaining suffix exists and propagates that true label to a forbidden finish. Thus every coherent cut is pointwise at most \(D\).

For a fixed query, Boolean matrix powering computes \(R_t(e)\) in time polynomial in \(n+\log(t+1)\). The displayed predicate can therefore be verified in NP by supplying the clock \(t\). Its characterization as a union of positive monomials gives explicit bounds on enumerating lengths, while unrestricted polynomial-size lower bounds still concern ordinary circuit complexity. In the [previous SAT family](global-schaefer-time.md) a superpolynomial lower bound for unrestricted cut circuits would imply \(\mathsf{NP}\nsubseteq\mathsf{P/poly}\).

## Quadratic transient and Landau period

A useful arithmetic fact is that a nonempty set of positive integers at most \(K\), with gcd \(d\), generates every multiple of \(d\) at least \(K^2\) as a nonnegative sum. Divide all generators by \(d\) and let \(a\) be the smallest normalized generator. The increments by the generators reach all residues modulo \(a\), since they generate the whole finite additive group and subtraction can be expressed by repetition. A shortest residue path has at most \(a-1\) increments. Thus each residue has a nonnegative representative of size at most \((a-1)K/d\) in the normalized scale. Adding copies of \(a\) covers every larger number of that residue, and scaling back gives the stated bound.

For a cyclic strongly connected component \(C\) of size \(s\), its cyclicity \(d_C\) is the gcd of its directed cycle lengths. Fix a vertex \(a\) and paths \(a\to v\) and \(v\to a\) of lengths \(p_v,q_v\le s-1\) for every \(v\) in \(C\). Use the positive closed-walk lengths \(p_v+q_v\) and \(p_u+1+q_v\) for each internal edge \(u\to v\). All are at most \(2s-1\), and all are divisible by \(d_C\) because closed walks decompose into cycles. Conversely, a common divisor of these lengths divides \(p_u+1-p_v\) for every internal edge by subtraction. The sum of these differences around any cycle is its length. So the common gcd of the chosen lengths is exactly \(d_C\).

For an internal walk from \(u\) to \(v\), its length belongs to the residue class of \(q_u+p_v\) modulo \(d_C\). To see this, append a fixed return path from \(v\) to \(u\) to each of the walks being compared. Each resulting closed-walk length is divisible by \(d_C\). All lengths in this residue class at least \(4s^2\) occur, by inserting a nonnegative sum of the short closed walks at \(a\) into the walk \(u\to a\to v\). Indeed \((2s-1)^2+2(s-1)\le 4s^2\).

A walk in the full graph follows a path in the acyclic condensation graph. Fix such a path, the crossing edges, and the entry and exit vertices of each component. Further specify which internal walks of cyclic components have length at least \(4s^2\), and specify the exact realizable length of every shorter internal walk. An acyclic singleton has only internal length zero. The total lengths for these choices take the form
\[
\lambda+\sum_{j\in J} d_j z_j,\qquad z_j\in\mathbb Z_{\ge0}.
\]
Here \(J\) lists the long internal walks, \(d_j\) is their component's cyclicity, and \(\lambda\) includes the smallest admitted long length in each residue. This smallest length is less than \(4s^2+d_j\). Using \(\sum s\le n\), \(\sum s^2\le n^2\) and \(d_j\le s\), one gets \(\lambda\le 4n^2+2n-1\le 6n^2\) including all crossing edges. If \(J\) is empty the only total length is \(\lambda\). Otherwise the arithmetic fact gives precisely one residue class modulo \(\gcd_{j\in J}d_j\) above \(\lambda+n^2\). Taking the union over all choices shows
\[
R_{t+P}(a)=R_t(a)\qquad(t\ge 7n^2),\qquad
P=\operatorname{lcm}\{d_C:C\text{ is cyclic}\}.
\]
The empty least common multiple is one. This argument applies to every pair of vertices. The cyclicity sum is at most \(n\). The definition of Landau's function gives \(P\le g(n)\) and Landau's asymptotic gives \(\log g(n)\sim\sqrt{n\log n}\). [Deléglise, Nicolas and Zimmermann, Landau's function for one million billions](https://arxiv.org/abs/0803.2160)

The transient order is sharp already with two dependencies per vertex. On vertices \(1,\ldots,n\), \(n\ge3\), take the cycle \(1\to2\to\cdots\to n\to1\) and the extra edge \(n\to2\). A positive return length at vertex 1 has the form \(an+b(n-1)\) with \(a\ge1\) and \(b\ge0\). Length \((n-1)^2\) cannot occur because its residue modulo \(n-1\) would require \(a\ge n-1\). All sufficiently large lengths occur by the arithmetic fact, using \(n\) and \(n-1\) after the first full cycle. So any eventual period of the row at vertex 1 starts after \((n-1)^2\).

## Sharing the reverse-time comparators

Set \(T=\min\{L,7n^2+P\}\). For every \(s\ge 7n^2+P\), the same support occurs at a time \(t\) with \(7n^2\le t<7n^2+P\) and \(t<s\). If \(s<\tau\), that earlier \(t\) also qualifies. The first \(T\) terms therefore suffice on valid clocks:
\[
D(\tau,x)=\bigvee_{0\le t<T}\left(1[\tau>t]\wedge\bigwedge_{b\in R_t(e)}x_b\right).
\]
[Finite periodic truncation in Lean](GuardedPeriodicCut.lean)

This expression extends monotonically to all \(h\)-bit remaining-time inputs. It uses \(O(mT)\) gates on the state tests, term gates and output OR. If \(T=0\), a constant false label suffices.

For \(T\ge1\), let \(b=\lceil\log_2 T\rceil\) and form the OR of all time bits above the lowest \(b\) bits once. The constant \(t<T\) has zero in every high bit. Its comparison is the OR of the shared high-bit test and the comparison on the lowest \(b\) bits. For all low-bit constants \(t\), build the comparisons \(1[\tau_{\mathrm{low}}>t]\) together. In the recursion over \(j\) bits, the most significant bit \(u\) gives \(u\lor q\) when the corresponding constant bit is zero and \(u\land q\) when it is one, where \(q\) compares the remaining \(j-1\) bits. The empty comparison is false. Sharing these subcircuits uses \(\sum_{j=1}^b 2^j=O(T)\) gates. The high-bit OR plus at most one extra OR per comparison costs \(O(h+T)\). With the given layer-index encoding \(i\), the same ordinary size bound follows after computing \(L-i\) on valid indices in \(O(h)\) gates.

Strong components and their cyclicities are computable in polynomial time. For cyclicity one can use the gcd of \(p_u+1-p_v\) over internal edges of a component. This gcd equals \(d_C\) because it divides all cycle lengths by telescoping. In the other direction each difference differs by two closed-walk lengths \(p_u+1+q_v\) and \(p_v+q_v\) divisible by \(d_C\). Generate the needed supports by repeated Boolean row multiplication and then generate the gates above. For example, with at most a fixed number \(k\) of relevant cyclic components, \(P\le n^k\), so the exact reverse-time cut compiles to polynomially many monotone gates.

If every output looks at at most one input bit, a dependency walk from the guard follows a single chain into a cycle or reaches a constant. Its guard expression repeats among at most \(m+2\) literals and constants. The shared thresholds then give a compiler with \(O(1+h+m)\) gates. Two inputs per update already suffice for the [SAT family](global-schaefer-time.md) and for [the restricted-NOT lower bound](guarded-cut-near-fischer.md).

## A sharp DNF family

Choose pairwise coprime integers \(q_1,\dots,q_k\ge2\) of sum at most \(n\) and product \(P=g(n)\). One may take distinct prime powers. Splitting each part of a maximizing Landau partition into its prime-power factors does not increase the sum because \(a+b\le ab\) for \(a,b\ge2\). Removing smaller powers of an already represented prime preserves the least common multiple. Such lists are constructible in polynomial time in \(n\) by dynamic programming over primes and the available sum, comparing integer products under the sum constraint. There are \(O(\sqrt n)\) factors since they are distinct positive integers.

Give each period \(q_j\) one cycle of independent state bits \(x_{j,\ell}\). The hypothetical update rotates the cycles by one step and computes the conjunction of the current designated cycle bits through a balanced binary tree of depth \(d\ge1\). Each internal node updates to the conjunction of its two old child bits. Use duplicated leaves if needed to balance the tree. Starting with all internal bits zero, the root stays zero for \(t<d\), and for \(t\ge d\) it reads exactly one bit per cycle at positions \((t-d)\bmod q_j\). Use the root as the guard and set \(L=d+P\). The dependency width is \(m\le n+O(\sqrt n)\). The root row has exact eventual period \(P\).

At layer zero, with all internal bits pinned to zero, the cut value is forced to be
\[
\bigvee_{0\le t<P}\bigwedge_j x_{j,t\bmod q_j}
=\bigwedge_j\bigvee_{\ell<q_j} x_{j,\ell}.
\]
The equality follows from the Chinese remainder theorem. Set the starts to be exactly these pinned states satisfying the right-hand expression. They meet a deleted edge before the horizon, giving safety. At any pinned state where that expression is false, the full suffix exists, forcing rejection in every coherent cut. Thus the equality holds for every cut on this slice.

The forced predicate has exactly \(P\) minimal true supports, by taking one bit from each disjoint cycle. A DNF term cannot cover two distinct minimal true supports. Its positive literals would be satisfied by their intersection, and its negative literals would also hold there. This would make the intersection true, contrary to minimality. Therefore an indexed cut written in DNF must have at least \(P=\exp((1+o(1))\sqrt{m\log m})\) terms on this family. The same forced predicate has an \(O(m)\)-gate monotone circuit, directly by the product of disjunctions. The DNF bound measures the cost of enumerating length witnesses and leaves the unrestricted circuit lower-bound question open. [Finite bound on the number of minimal supports in Lean](GuardedPeriodicCut.lean)
