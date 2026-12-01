# Negation budgets with forward binary clocks

Consider a stationary Boolean update on \(m\ge1\) coordinates, each given explicitly as a conjunction or a constant. The edge from \(x\) to its updated state is present when a designated old-state bit \(x_r\) is zero. The horizon \(L\) is in binary and all states at layer \(L\) are finishes. Assume that the specified starts make the graph safe. Write \(h\) for the bit width of the forward layer index \(i\), and \(N=m+h\) for the indexed cut arity.

For every fixed \(c\ge1\), assuming \(\mathsf{NP}\subseteq\mathsf{P/poly}\), there is a universal polynomial size bound for coherent cuts using at most \(\lceil\log_2 N\rceil-c\) NOT gates on sufficiently large arities. The bound already holds with \(N\) replaced by \(m\) for sufficiently large \(m\). Assuming \(\mathsf P=\mathsf{NP}\), the cuts have a uniform compiler with the corresponding size and time bounds. The basis uses binary AND and OR and unary NOT. Shared constant inputs add at most two gates when the basis charges them. The time wires are the standard forward binary bits.

The proof gives an exact tradeoff for growing deficits. The clock reduces to \(p=O(\min\{h,1+\sqrt{m\log(m+2)}\})\) monotone signals. For a block width \(D\in[1,m+1]\), let \(K=\lceil(m+1)/D\rceil\). The NOT budget is at most \(\lceil\log_2(K+p)\rceil\), with size polynomial in the description times \(\sum_{j<D}\binom mj\) under the stated inclusion. A shift-register example at the end also shows how forward time changes the minimum feasible NOT count.

## Compress the clock with one threshold

Let \(F\) be the hypothetical total update. The backward label at a forward layer \(i\le L\) is
\[
C(i,x)=H_{L-i}(x),\qquad H_\tau(x)=\bigvee_{0\le t<\tau}(F^t(x))_r .
\]
A positive label means that the hypothetical suffix encounters a deleted edge. Along a legal edge the first guard test is zero, so removing that first step preserves the label. Safety makes every designated start positive, and \(H_0=0\) excludes every finish.

In the dependency digraph, the root after \(t\) steps is the conjunction of the state coordinates reachable from \(r\) by walks of length exactly \(t\). A permanently pinned zero coordinate handles constant zero updates. The quadratic transient and cyclicity period in the [shared-modulus residue form](guarded-cut-negations.md) give a bound \(T_0=B+P\) with \(B=O(m^2)\) and \(P\) at most Landau's function on \(m+1\) vertices. Both numbers are computable in polynomial time from the dependency graph, with \(P\) held in binary. For every \(\tau\ge T_0\), the first \(T_0\) tests already capture all possible successes. Thus \(H_\tau=H_{T_0}\).

Put \(b=\lceil\log_2 T_0\rceil\) and \(Q=2^b\). Supply the positive flag
\[
\lambda=[L<i+T_0]
\]
and the low \(b\) bits \(\beta=i\bmod Q\) of \(i\). If \(T_0>L\), the flag is one. Otherwise it compares \(i\) with the constant \(L-T_0\). A constant comparison in positive binary bits has a monotone circuit with \(O(h+1)\) gates. When the fixed high bit is zero, OR the input high bit with the lower comparison. When the fixed high bit is one, AND them instead.

At a valid layer with \(\lambda=0\), use the saturated label \(H_{T_0}\). When \(\lambda=1\), the remaining time is less than \(T_0\le Q\) and congruent to \(L-\beta\) modulo \(Q\). Hence it equals \((L+Q-\beta)\bmod Q\). The reduced label, as a function of \(x,\lambda,\beta\), is monotone in \(x\) for every assignment to its parameters. This follows by using \(H_\tau\) on the decoded nonnegative \(\tau\), including for parameter combinations that do not encode a valid layer. When \(h\le b+1\), use the uncompressed \(h\) time bits with \(\tau=\max(0,L-i)\) instead. The number of effective parameter signals is therefore \(p\le\min\{h,b+1\}\).

The ordinary size of the reduced label is polynomial in the description length under \(\mathsf{NP}\subseteq\mathsf{P/poly}\). The universal guarded root-hit predicate on the explicit dependency description, \(\tau\), and \(x\), is in NP. Guess \(t<\tau\), compute its reachable set by Boolean matrix powering, and check the indicated conjunction. Specialize the ordinary circuits for this predicate to the graph and compose with the arithmetic decoder. Under \(\mathsf P=\mathsf{NP}\), unroll a polynomial-time algorithm for the same predicate. Both routes give state-monotone functions even on the enlarged parameter domain.

## State bands with arbitrary parameters

Let \(f(x,z)\) have an ordinary circuit of size \(S\), where \(x\) has \(m\) bits and \(z\) has \(p\) bits. Assume that \(f\) is monotone in \(x\) for each fixed \(z\). If both literals of each parameter are supplied, a band of consecutive state weights \([a,b]\) admits the same narrow-layer construction as for an unparameterized monotone function. Let \(\operatorname{Thr}_j\) be the predicate that the state weight is at least \(j\), and put
\[
G_{a,b}(x,z)=\operatorname{Thr}_{b+1}(x)\lor
       \bigl(\operatorname{Thr}_a(x)\land f(x,z)\bigr).
\]
Push the negations in an ordinary circuit for \(G_{a,b}\) to input literals by computing both polarities of all intermediate signals. For a state variable \(x_i\) and the remaining state word \(y\), set
\[
h_i(y,z)=G_{a,b}(0,y,z)\lor\operatorname{Thr}_b(y).
\]
State monotonicity and the threshold at \(b+1\) give
\[
G_{a,b}(0,y,z)\le h_i(y,z)\le G_{a,b}(1,y,z).
\]
Replacing the wire \(\neg x_i\) by \(h_i\) preserves the output on consistent literal assignments. If \(x_i=0\), a true output forces \(h_i=1\), and a false output cannot increase when the wire decreases. If \(x_i=1\), a false output forces \(h_i=0\), and a true output cannot decrease when the wire increases. The AND/OR circuit remains monotone in the unreplaced literal wires. This proves the substitutions one at a time, with each replacement module using positive state bits and the supplied parameter literals.

When \(a=b\), \(h_i=\operatorname{Thr}_b\). Otherwise \(h_i=G_{a,b-1}\) for the function with \(x_i\) fixed to zero. Induction yields a circuit for the band using only the positive state bits and the two parameter literals. It suffices to build one recursive module for each subset \(R\) of state coordinates already fixed to zero. Its band is \([a,b-|R|]\); different orders of fixing the same coordinates give the same module. Up to depth \(D-1=b-a\) there are at most \(\sum_{j<D}\binom mj\) modules. Restricting the original circuit costs at most \(S\) per module and threshold circuits use \(O((m+1)^2)\) gates. This gives total size \((S+\operatorname{poly}(m+p))\sum_{j<D}\binom mj\) for one band. Parameter literals are input wires throughout this construction. [Kardeş, Lemma 5.1 and Dunne's criterion](https://eccc.weizmann.ac.il/report/2026/354/download/#page=10)

Partition the \(m+1\) possible weights into \(K=\lceil(m+1)/D\rceil\) bands of at most \(D\) weights. The term \(G_{a,b}\land\neg\operatorname{Thr}_{b+1}\) implements \(f\) on its band and zero outside it. Take their disjunction. The last threshold is constant zero, so the only internal signals that require negative versions are the \(K-1\) other band boundaries and the \(p\) parameters. One Fischer inverter on these \(K+p-1\) signals uses \(\lceil\log_2(K+p)\rceil\) NOT gates and polynomial overhead. Its inputs can be any computed signals. In particular the low clock bits and the late flag are supplied without NOT gates. [Fischer's polynomial-size inverter](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-065.pdf)

## Budget as a function of the deficit

Given a target \(k\) with \(2^k>p\), take
\[
D=\left\lceil\frac{m+1}{2^k-p}\right\rceil.
\]
Then \(K+p\le 2^k\) and the construction uses at most \(k\) NOT gates. For \(k=\lceil\log_2(m+1)\rceil-c\) with \(2^c p\le(m+1)/2\), one has \(D\le 2^{c+1}\). Writing \(\mathcal L\) for the graph description length, the gate bound under \(\mathsf{NP}\subseteq\mathsf{P/poly}\) is
\[
\mathcal L^{O(1)}\,2^{O(2^c\log(m+2))}.
\]
Thus a fixed deficit permits a polynomial size bound. A deficit \(c=O(\log\log(m+2))\) permits a quasipolynomial size bound, with the exponent made explicit above. The uniform compiler under \(\mathsf P=\mathsf{NP}\) runs within the analogous bound. For each fixed \(c\), the same argument allows \(\lceil\log_2 m\rceil-c\) by using \(m/2^c\) in the estimate for \(2^k\) and increasing the constant band width if needed. For bounded \(m\), the effective clock width and the inverter budget are bounded independently of the declared input width and horizon. This handles sufficiently large \(N\) with small \(m\).

Conversely, any universal polynomial bound on these forward-clock cut circuits implies \(\mathsf{NP}\subseteq\mathsf{P/poly}\). The stationary SAT family already transfers an indexed cut to an ordinary SAT circuit after fixing the layer bits, including any chosen forward clock. A uniform polynomial-time compiler implies \(\mathsf P=\mathsf{NP}\) by the same transfer. The unconditional lower bounds for the sparse single-guard family also survive the fixed-layer restriction with forward time. They therefore apply to the same input convention. [Stationary SAT readout](global-schaefer-time.md) · [Restricted-NOT lower bound](guarded-cut-near-fischer-np.md)

## A shift register with an exact feasible budget

For \(h\ge1\) let \(L=2^h-1\) and \(m=2L\). Shift the state left at each step, supplying zero at the end, and delete edges when coordinate zero is one. Take as starts the states with a one among coordinates \(0,\ldots,L-1\). Each start hits the guard before completing the horizon. This stationary graph uses a Horn 2-CNF transition relation.

At any layer \(i\le L\), every coherent cut on a state \(y\) supported in \([0,L)\) is forced to report whether \(y\) has a one at some coordinate less than \(L-i\). A negative case reaches a finish. In a positive case the starting word consisting of \(i\) zeros followed by \(y\), with zeros filling the remaining coordinates, reaches \(y\) at layer \(i\). Its initial \(L\) coordinates contain the promised one. No guard fires in the \(i\)-step prefix. The width \(2L\) leaves space for this word at every chosen layer.

Let \(i_j=2^j-1\) and \(\tau_j=L-i_j\) for \(0\le j\le h\). For \(0\le j<h\), let \(y_j\) have ones exactly at \(\tau_1,\ldots,\tau_{j+1}\). In increasing order the points
\[
(i_0,y_0),\ (i_1,y_0),\ (i_1,y_1),\ (i_2,y_1),\ \ldots,\ (i_h,y_{h-1})
\]
form a coordinatewise monotone chain. Every cut has a \(1\)-to-\(0\) drop from \((i_j,y_j)\) to \((i_{j+1},y_j)\), since its first one is at position \(\tau_{j+1}\). A circuit with \(k\) NOT gates can have at most \(2^k-1\) such drops. Indeed, along a monotone chain, partition into consecutive intervals on which the preceding NOT gate outputs are constant. The input to the next NOT is monotone within each interval and splits it into at most two intervals. After all the NOT gates the circuit output is monotone within each of at most \(2^k\) intervals. [Markov, inversion complexity](https://doi.org/10.1145/320941.320945)

Thus any forward-clock cut requires at least \(\lceil\log_2(h+1)\rceil\) NOT gates regardless of size. Exactly that budget suffices with polynomial size. Invert the \(h\) clock inputs using Fischer's construction. For this \(L\) the complemented clock is \(\tau=L-i\). The cut is the monotone disjunction of \(y_j\land[\tau>j]\) over \(0\le j<L\). On the remaining-time inputs this disjunction needs zero NOT gates.

The Lean proof uses width \(2L+1\) and turns on the whole interval \([\tau_{j+1},L)\) in the witness state. Its first set position and the chain argument are the same. It checks graph safety, the forced low-support slice, the monotonicity of the chain of encoded inputs and each of its \(h\) drops. [Shift register and forced chain in Lean](ShiftClockInversions.lean)
