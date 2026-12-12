# A dense set of forced modular probes at fixed degree

For each fixed top modulus \(m\), use the prime \(q>m\), \(q\equiv3\pmod4\), and target of the [quadratic modular phase lower bound](quadratic-modular-phase-lower.md). Write
\[
u(x,y)=\sum_{j=1}^n x_jy_j\in\mathbb F_q,\qquad H=\frac{u^{q-1}-u^{(q-1)/2}}2.
\]
The value of \(H\) on the Boolean pin cube is one exactly on the quadratic nonresidues of \(u\). This uses Fermat's theorem and the quadratic character, and also gives zero at \(u=0\). Its polynomial degree is at most \(2(q-1)\).

There is a safe four-state word with product rank one and a jointly degree-\(2q\) decoder over \(\mathbb F_q\) whose forced probes occupy a fixed fraction of its raw layer–state addresses. The nonterminal clock address, in order from most to least significant, is \((z,x,y,\rho)\) with single bits \(z,\rho\). When \(z=0\), every slot is the constant-zero map. When \(z=1\), each pin block comprises its two consecutive phases. In numerical state order \(0,1,2,3\), use
\[
\begin{array}{c|cc}
&\rho=0&\rho=1\\\hline
H=0&(0,2,2,3)&(0,1,1,3)\\
H=1&(1,2,3,3)&(0,0,1,2).
\end{array}
\]
All four maps are nondecreasing on the full state chain. With raw state bits \((a,b)\) most significant first, put \(J=a+b-ab\). The two output rows of the entire decoder are
\[
z\big((1-\rho)J+\rho ab\big),\qquad
z\big((1-\rho)ab+\rho J+H(1-\rho-b)\big).
\]
Direct substitution gives the table, including the reset values. Multiplying by the preparation bit and the degree-one coefficient of \(H\) gives total degree at most \(2(q-1)+2=2q\), which is fourteen for \(m=6,q=7\). The explicit multilinear expansion has \(O_q(n^{q-1})\) monomials and polynomial description length for any fixed \(q\). The clock horizon is \(T=2^{2n+2}\), given in binary.

Take the allowed start to be state zero and the only taboo terminal to be state one. The setup portion synchronizes every raw initial state at zero. Each later complete pin block fixes both zero and one. Consequently the allowed start ends at zero, and every state at the initial layer has the same terminal image. At the node with \(z=1,\rho=1,(a,b)=(0,1)\), the actual trajectory has arrived at the queried state when \(H=1\), since the preceding phase maps zero to one. When \(H=0\), the next phase fixes the queried state one, and every remaining complete block fixes one, so its suffix reaches the taboo terminal. Every coherent cut therefore equals \(H(x,y)\) on this entire subcube.

The subcube has exactly \(2^{2n}\) nodes. Its mass is \(1/16\) under uniform nonterminal layer–state addresses and \(T/(16(T+1))\) under the uniform distribution on all legal nodes including the terminal layer. If the binary address includes a leading terminal indicator, encode the terminal by indicator one and all other clock bits zero. Other strings with indicator one carry no graph-label requirements. On the full raw binary address cube including that convention bit, the probe subcube has mass exactly \(1/32\). Equivalently one can assign any labels to the unused addresses when measuring the distance to an extended cut. In each case the conditional distribution on the subcube is the uniform distribution on independent \(x,y\).

It follows that every circuit in the modular phase lower bound with global error at most \(\epsilon\) times the indicated mass against a coherent cut has modular preactivation factor budget \(\Omega(n^2)\), including any fixed-modulus accepting set allowed by that result. Restrict the non-pin address bits to their probe values. The restriction keeps the preactivation factorization and does not increase the number of values of any bottom observation. It has error at most \(\epsilon\) under independent uniform pins because all mistakes on the subcube count toward global error. The same proof applies to error measured only at nodes with a forced label, with the probability normalized over the whole address space. The relevant degree here is fourteen over \(\mathbb F_7\) for the modulus-six example. The construction uses a denser distribution and a different decoder than the binary cubic graph.
