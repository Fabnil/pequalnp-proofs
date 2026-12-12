# Grouped modular comparisons below logarithmic read depth

For square raw tables and \(8\le d\le\log_2 m\), put \(r=2^{\lfloor d/4\rfloor-1}\) and \(G=\lceil m/r\rceil\). There are nonuniform fixed-probe clocks of both polarities, rank at least two on every input, and predetermined \(d\)-read slots, with
\[
 \log(T+1)=O\bigl(G(\log(m+1)+d\log(2+m/d))\bigr).
\]

Partition the rows into groups of size at most \(r\). Use the [modular construction](modular-hash-clocks.md) in each group with \(h=\lceil\log_2(2r)\rceil\), \(k=\lceil\log_2(r+1)\rceil\), \(M=2^k>r\), and \(L=h+k-1\), so \(2L\le d\). The same public list of at most \(a=rm+1\) binary-linear hashes works for every group. The union bound gives a list for \(r\)-row tables, and shortest groups can be padded by repeating their first row for this argument. Partition the columns into blocks of size \(\lfloor d/(2L)\rfloor\), with a shorter last block if needed. The retained masks number \(R\le (L+1)(5\mathrm e m/d)^L\). For each group and seed the hash-zero count modulo \(M\) is an integer sum \(S\) of at most \(rR\) local residues in \([0,M-1]\), each using at most \(d/2\) reads. The pairs consisting of a public seed and a multiple \(Mv\), \(0\le v\le rR\), with \(S=Mv\) exist exactly for groups with no empty row.

A certificate chooses one such pair per group and tests the single strict integer score \(1-\sum_{g=1}^G(S_g-Mv_g)^2\). The union covers exactly the tables with no empty row. The signed expansion of each square reads at most two residues, both in the same group. There are \(O(1+G(rRM)^2)\) slots per score and at most \((a(rR+1))^G\) scores. The peak compiler with the \(m\) usual empty-row scores gives the stated length. The public hash list uses \(O(ahm)\) bits. Address digits identify the group, chosen pair and term.

For \(d\le(1/2-\epsilon)\log_2 m\) with fixed \(\epsilon>0\), take \(k_0=d+1\) in the [linear-read lower bound](linear-read-clock-bound.md). Its binomial term is zero and its discrepancy exponent is \(\Omega(m4^{-d})\), which absorbs the \(2(d+1)\) term after taking logarithms. Hence \(\log(T+1)=\Omega(m4^{-d})\). In the common range \(\log\log m\ll d\le(1/2-\epsilon)\log_2 m\), the two bounds locate \(\log_2\log_2(T+1)\) between \(\log_2 m-2d-O(1)\) and \(\log_2 m-d/4+O(\log\log m)\).
