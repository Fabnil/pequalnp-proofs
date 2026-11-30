# A fixed-gate inversion prefix for two-choice weights

For $T$ coordinates with weights $1$ and $1+s_i$ where $s_i>0$, the positive affine map $x_i=(w_i-1)/s_i$ recovers each Boolean selector on its promise. Take $D\ge1$ with $T+1\le 2^D$, and start with the rank $R=\sum_i x_i$.

At a stage with integer $R\in[0,2P-1]$ and $P$ the current power of two, use the fixed clamp $Q=\min(1,\max(0,R-P+1))$. Thus $Q=\lfloor R/P\rfloor$. The NOT produces $u=1-Q$. The positive affine update $R'=R+Pu-P$ is the remainder modulo $P$. Use $P=2^{D-1},\ldots,1$. The last remainder is zero, so telescoping gives $\sum_j P_j u_j=2^D-1-\sum_i x_i$.

Let $K=2^D-1$. Read each complementary selector as $1-K+\sum_j P_j u_j+\sum_{k<i} x_k+\sum_{k>i}x_k$. One prefix scan and one suffix scan provide the last two sums. Every coefficient used by this prefix is nonnegative. The prefix has $O(T+D)$ rows and nonzero coefficients, with precisely $D$ NOTs. For the least eligible $D$ and weights in $\{1,2\}$, each coefficient and wire index has $O(\log(T+2))$ bits. The Lean file in this checkpoint verifies the quotient, remainder, and scan identities. The full circuit layout is the next formal step.

Given a Boolean circuit for a family of output bits, propagate the two polarities of every wire. An AND has minimum on positive wires and maximum on negative wires. An OR uses maximum and minimum, respectively. Boolean NOT swaps the two references. The compiled part uses fixed min and max functions and adds no real NOT gates. Output digits can be combined by a positive affine readout.

For a fixed satisfiable board with binary weights, predicates asking for a perfect cover of score at least $j$ or at most $j$ belong to NP, with a cover as witness. If $\mathrm{NP}\subseteq\mathrm{P/poly}$, fix the board data in polynomial-size Boolean threshold-query circuits and use these queries for $j=0,\ldots,2T$. Counting the appropriate threshold bits gives both exact extrema. The inverter prefix yields polynomial explicit rational descriptions with $D$ NOTs on the weight promise. The reverse direction uses the separate rational simulation and fixed-board CLIQUE reduction.

Classical Boolean inverters recover both polarities with $\lceil\log_2(T+1)\rceil$ NOTs and $O(T\log T)$ Boolean gates. The prefix above uses positive affine rows and the fixed clamp. [Beals, Nishino and Tanaka](https://doi.org/10.1137/S0097539794275136)
