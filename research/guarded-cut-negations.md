# Fixed-slice bounds for guarded conjunctive dynamics

Consider a stationary partial transition on \(m\) Boolean state coordinates. Its hypothetical total update \(F\) has each output equal to a conjunction of input coordinates or a constant. Its only deletion is the guard \(\neg x_r\) on one old-state bit. Fix a binary horizon \(L\), take every state to be a finish, and let the start predicate make the graph safe. For layer \(i\) put \(T=L-i\). The backward cut at that layer is
\[
H_T(x)=\bigvee_{0\le t<T}(F^t(x))_r.
\]
A true value means that the unique hypothetical suffix encounters a deleted edge. A false value means that the suffix reaches the forbidden finish. This is a coherent cut because the suffix of a legal edge can be prepended by that edge. Safety forces it to contain every start. It is the largest coherent cut, since a path to a forbidden finish forces every coherent cut to reject its source. In particular, whenever every coherent cut agrees on a label under some state substitution, that label equals the same substitution into \(H_T\). [Guarded suffix and cut transfer in Lean](GuardedOrbitCut.lean)

A positive pin substitution maps each state input to a data wire or a constant. At a fixed layer and such a substitution, any indexed cut of size \(g\) with \(b\) NOT gates gives a circuit of size at most \(g+2\) with the same NOT budget for the induced label. Wires can be shared, and at most one gate per constant value is needed. A model without explicit constant gates can propagate the pinned constants through the circuit for a nonconstant output. [Circuit readout in Lean](IndexedCutReadout.lean)

## Monotone NP functions and the input-arity distinction

The dense formula encoding in the stationary Horn 3-CNF construction admits a positive projection from every fixed monotone function family \(f_n\) in NP. Let \(V(z,w)\) be its polynomial-time verifier. On data \(x\), ask whether
\[
\exists z,w\quad V(z,w)\ \land\ z\le x .
\]
This is equivalent to \(f_n(x)=1\) because \(f_n\) is monotone and a positive \(x\) can serve as \(z\). Circuitize the verifier and introduce gates' values as witness variables in its 3-CNF encoding. Add the unit \(\neg z_j\) exactly when \(x_j=0\). In the dense absence-bit encoding this unit has absence bit \(x_j\). Every other absence bit is fixed. The Horn construction pins each checkpoint input to one of those bits or a constant. Thus the composite slice is still a positive projection. [Stationary Horn 3-CNF construction](global-schaefer-time.md)

Theorem 3.2 of Kardeş gives such a monotone NP-complete family whose circuit size for a NOT budget
\[
\left\lfloor\log_2 n-2\log_2\log_2 n-(2+\varepsilon)\log_2\log_2\log_2 n-C_\varepsilon\right\rfloor
\]
is superpolynomial in \(n\), for fixed \(\varepsilon>0\) and a sufficiently large constant \(C_\varepsilon\). Therefore the resulting Horn index cuts require superpolynomial size at that budget. The construction has polynomial description length in \(n\), so a polynomial bound in its description length would give a polynomial bound in \(n\). Here \(n\) is the source data width. For the stronger conclusion that the budget is close to \(\log_2 N\), with \(N\) the total indexed cut arity, the width overhead of this particular projection has to be accounted for. [Kardeş, Theorem 3.2](https://eccc.weizmann.ac.il/report/2026/354/download/#page=7)

## Eventual residue form with a shared set of moduli

Include two fixed coordinates for the constants if needed, and write \(M\le m+2\) for the resulting state count. Build the dependency digraph with an edge \(u\to v\) when output coordinate \(u\) conjoins old input coordinate \(v\). Then
\[
(F^t(x))_r=\bigwedge_{v:\ r\leadsto v\ \mathrm{in\ exactly}\ t\ \mathrm{edges}} x_v.
\]
This follows by induction on \(t\), using idempotence of conjunction to combine repeated sources. It permits empty conjunctions.

For each cyclic strongly connected component \(C\) let \(d_C\) be the greatest common divisor of its cycle lengths. These satisfy \(1\le d_C\le |C|\) and \(\sum_C d_C\le M\). For all \(t\ge 6M^2\), there are hardwired sets \(S_{r,v,C}\subseteq\{0,\ldots,d_C-1\}\) such that
\[
r\leadsto v\ \mathrm{in\ exactly}\ t\ \mathrm{edges}
\quad\Longleftrightarrow\quad
\exists C\quad t\bmod d_C\in S_{r,v,C}.
\]
Use for \(S_{r,v,C}\) the residues of walk lengths from \(r\) to \(v\) through a vertex \(u\in C\). A witness walk of length \(t\ge 6M^2\) visits some cyclic component, which proves necessity. For sufficiency, compress its prefix to \(u\) and its suffix from \(u\) while preserving their lengths modulo \(d_C\). This can be done with length at most \(M d_C-1\) for each by removing repeated vertices in the product digraph of vertices and residues. The sum \(\ell\) is at most \(2M^2\) and has the requested residue.

At \(u\) there is a closed walk of every length at least \(4M^2\) divisible by \(d_C\). To see this, fix paths from \(u\) to each \(a\in C\) and from each \(a\) to \(u\), with lengths \(p_a,q_a\le |C|-1\). The closed walk lengths \(p_a+q_a\) and \(p_a+1+q_b\) for each arc \(a\to b\) of \(C\) are at most \(2|C|-1\). Their positive members have gcd \(d_C\). Every such length is divisible by \(d_C\), and summing the differences \((p_a+1+q_b)-(p_b+q_b)\) over a cycle shows that their gcd divides every cycle length. Divide these lengths by \(d_C\) and let \(a_0\) be the least resulting positive length. The generators have gcd one. Their residues generate all residues modulo \(a_0\), because the submonoid they generate in this finite group is a subgroup. Each residue can be reached from zero by a simple path of at most \(a_0-1\) additions. Its corresponding sum is at most \((2|C|/d_C)^2\). Every larger integer in that residue is obtained by adding copies of \(a_0\). Rescaling proves the closed walk bound. Insert the resulting closed walk of length \(t-\ell\) at \(u\) to obtain the required walk.

The component periods and all sets \(S_{r,v,C}\) are computable in polynomial time. For the periods use the gcd construction above. For the residue sets, run reachability in the product graph, keeping a flag for whether the walk has entered \(C\). Equivalently, combine the possible prefix and suffix residues at vertices in \(C\). Thus, for \(t\ge6M^2\),
\[
(F^t(x))_r=\bigwedge_C G_{C,t\bmod d_C}(x),
\quad
G_{C,b}(x)=\bigwedge_{v:\ b\in S_{r,v,C}}x_v .
\]
There are at most \(M\) conjunctions \(G_{C,b}\). No unrolling of the complete period is needed to compute them. This elementary residue form uses the cyclicities of the original dependency graph. [Boolean digraph powers and cyclicity](https://pure-oai.bham.ac.uk/ws/files/17642263/Sergeev_Generalizations_of_bounds_Discrete_Applied_Mathematics_2014.pdf)

## Full-period monotone circuits of cube-root exponential size

Let \(P=\operatorname{lcm}_C d_C\), with the empty lcm equal to one. If \(T\ge 6M^2+P\), all periodic residues occur among the offsets sampled by the slice. In this regime \(H_T\) has a monotone circuit of size
\[
2^{O((M\log(M+2))^{1/3})}.
\]
[Residue CSP and the restricted-class results](guarded-cut-saturated.md) give another formulation of this full-period problem. The same size conclusion applies to disjoint cyclic registers with a fixed pipeline latency if the slice samples every residue of their lcm after the latency. In that case one directly uses the marker tests of the individual registers and the independently proved transient, without assuming an extra \(6M^2\) steps. In both formulations the claim is about a fixed slice that covers a full period. A shorter arbitrary suffix adds a coupled upper bound on the CRT representative.

For the proof, calculate the disjunction of the transient tests explicitly, with a polynomial number of gates. On the periodic tail use the prime grouping behind the unary NFA comparison algorithm of Czerwiński et al. Put \(\lambda=(M\log(M+2))^{1/3}\). Let \(D\) include the prime factors less than \(\lambda\), and all larger primes appearing together with a distinct larger prime in any one modulus \(d_C\). There are \(O(\lambda/\log\lambda)\) small primes by the prime-counting upper bound. Any modulus containing two large primes is at least \(\lambda^2\), and no modulus contains three because \(\lambda^3>M\) for sufficiently large \(M\). The bound \(\sum_Cd_C\le M\) therefore gives \(O(M/\lambda^2)\) added primes. For each prime in \(D\) take its maximum exponent in the moduli and multiply those powers to get \(R\). Each power is at most \(M\), so \(R\le2^{O(\lambda)}\). Every modulus either divides \(R\), or divides \(R q^{e_q}\) for its unique external prime \(q\), where \(e_q=\max_Cv_q(d_C)\le2\) and \(q^{e_q}\le M\).

Group the moduli dividing \(R\) into group zero and the rest by external prime. For each \(s<R\) let \(A_{s,0}\) conjoin the tests \(G_{C,s\bmod d_C}\) in group zero. For each external \(q\) and each \(v<q^{e_q}\), let \(A_{s,q,v}\) conjoin the tests in group \(q\), using the residues for the unique CRT class modulo \(R q^{e_q}\) with residues \(s,v\). The periodic part of the slice is
\[
\bigvee_{s<R}
\left(
A_{s,0}\land
\bigwedge_q\ \bigvee_{v<q^{e_q}} A_{s,q,v}
\right).
\]
Indeed, the different external prime powers are coprime to one another and to \(R\). Fixing one residue per group and a common \(s\) therefore always gives a residue modulo \(P\), and every such residue is tested by the full-period horizon. Every displayed operation is monotone on the state bits. For each \(s\) there are polynomially many conjunctions and disjunctions. The bound holds with fan-in two and no NOT gates. The construction time is \(2^{O(\lambda)}\) times a polynomial in the explicit description and binary horizon length. [Czerwiński et al., Theorem 2 and its prime grouping](https://arxiv.org/pdf/2302.06435)

## Minterm obstruction for the recursive-majority target

For any fixed finite horizon, the expansion of \(H_T\) into conjunctions over time has at most \(6M^2+P\) distinct terms, including a possible constant term. The same count bounds the number of minimal true assignments after positive pins. One may discard contradictory terms, repeated variables and duplicates before counting. Each minimal true assignment is the support of one surviving term. The bound \(P\le\exp(O(\sqrt{M\log(M+2)}))\) follows from \(\sum_Cd_C\le M\) and Landau's lcm bound. Equivalently, take the largest power of each prime dividing any \(d_C\). Their sum is at most \(M\), as the sum of distinct prime-power factors of any one modulus is at most its product. Splitting powers at \(\sqrt{M\log(M+2)}\) bounds the sum of the logarithms of the large powers by \(O(\sqrt{M\log(M+2)})\). The number of distinct primes below the split is \(O(\sqrt{M\log(M+2)}/\log(M+2))\), giving the same bound for the small powers. Thus every forced positive pin predicate for this class has at most \(\exp(O(\sqrt{M\log(M+2)}))\) minimal true assignments. [Classical unary periodicity bound](https://doi.org/10.1016/0304-3975(86)90142-8)

For the specific recursive-majority function
\[
T_0=h,\qquad T_{j+1}(X,Y,Z)=\operatorname{Maj}(T_j(X),T_j(Y),h(Z)),
\]
fix each internal fresh seed block \(Z\) to zero. The function becomes the AND of \(2^j\) copies of \(h\) on disjoint inputs. A nonconstant monotone seed with at least two minimal true assignments gives at least \(2^{2^j}\) minimal true assignments after restriction. In the parameter choices of Kardeş's near-logarithmic lower bounds, \(2^j=\Theta(n/a_n)\) where \(a_n\) is the polylogarithmic seed width. The same restriction works for her NP-complete variant with HALF-CLIQUE at the root by fixing the root test to zero.

If one of those targets is forced on a positive-pin slice of the guarded conjunctive class, apply the internal zero restriction to the same pinned slice and compare its minterm count. This yields
\[
M\log(M+2)=\Omega\!\left(\frac{n^2}{a_n^2}\right).
\]
In particular \(M=\Omega(n^2/(a_n^2\log n))\). If \(M<n^2\), this last inequality follows by bounding \(\log(M+2)=O(\log n)\), and when \(M\ge n^2\) it holds directly. The logarithmic lower bound from this target concerns a budget near \(\log n\), while this form of embedding needs a total state arity with logarithm at least \(2\log n-O(\log\log n)\). The argument uses the recursive-majority minterms. The asymmetric recursive formula with single-branch certificates in the companion construction has a different minterm bound. [Compact matching alternative](guarded-cut-near-fischer.md) · [Compact Harnik–Raz alternative](guarded-cut-harnik-raz.md) · [Kardeş, Sections 2–3](https://eccc.weizmann.ac.il/report/2026/354/download/#page=4)
