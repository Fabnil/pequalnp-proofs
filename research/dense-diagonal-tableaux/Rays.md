# One accepting ray contains every language in E

Fix the universal diagonal $D$ used in the [main proof](README.md). Programs run on a fixed deterministic tape-machine model. They can append bits to a logger through two designated instructions. The universal simulator copies append events of the program it is running to a separate append-only bit tape, indexed from zero. The input length $n$ and the step cutoff $2^n$ are known to the simulator. When $D$ halts, extend its trace by repeating the final configuration up to time $T(n)=2^{c(n+1)}$, for a fixed $c$ large enough for the simulation and logger. The canonical table is the bit query function for this trace, including a field for the logger bit. Put the cell address first, in low-bit-first order, followed by the time and the field selector. Totalize unused addresses by returning zero. The address width $a(n)$ is $O(n)$.

Write $C_f(n)$ for the minimum fan-in-two Boolean gate count of the $n$-bit slice of a language $f$. Circuits may vary with the length. For a family of table functions indexed by $n$, use the same circuit basis and allow one input for each address bit. Say a family has arbitrarily small exponential rates on unbounded lengths when, for each integer $r\ge1$, the bound $2^{\lfloor n/r\rfloor}$ is attained for arbitrarily large $n$.

**Theorem.** There is one index $i_*$, with $D$ accepting all sufficiently long words in the cylinder $1^{i_*}0$, for which the following statements are equivalent.

1. Every language in $E=\mathsf{DTIME}(2^{O(n)})$ has arbitrarily small exponential rates on unbounded lengths.
2. The canonical table of $D$ on $1^{i_*}0^{n-i_*}$ has arbitrarily small exponential rates on unbounded lengths.
3. For every $r\ge1$ there are arbitrarily large lengths $n$ at which **every** canonical table of $D$ on an $n$-bit word has a circuit with at most $2^{\lfloor n/r\rfloor}$ gates.

In (3), each input has its own circuit and the good lengths are common to all inputs at that length. The tables include rejecting runs. All three conditions are also equivalent to requiring a subexponential canonical-table subsequence for every eventually accepted ray.

## A local interface with these canonical tables

Include in each row a summary of the state, all head positions and the symbols under the heads. The summary uses $O(n)$ bits since the machine has a fixed number of tapes and runs for at most $T(n)$ steps. It has fixed query locations given the row index. The machine accesses only cells $0,\ldots,T(n)+n$. Row summaries and tape fields fit in the same $O(n)$-bit address format and leave the logger addresses in the stated order.

A challenge at time $t$ and cell $c$ reads the two successive summaries and the symbols of all tapes at cell $c$ in those rows. It checks that each head whose recorded position is $c$ actually scans its recorded symbol. From the current summary the checker computes the deterministic transition. It checks the next state and head positions, and requires each tape symbol at $c$ to be updated exactly when that tape writes at $c$. At the first row it checks the input and the initial configuration. At the final row it checks the current summary, including consistency of the scanned symbols, and demands acceptance. Extra challenges require zero on unused addresses. Every address in a query is computed from the challenge and the input length, before receiving any answers. All binary position arithmetic and the transition test take polynomial time in $n$.

Across all challenges every recorded head position is tested at its cell. Therefore the summary and all tape fields are forced by the initial configuration and the deterministic transitions, including after a halting state freezes. The unique valid table on a yes input is the canonical one. On a no input the final test fails. The canonical bit can be computed by simulating $D$, even on no inputs, so it supplies the required $E$ bit evaluator on the intended packed input and address format.

## Construction and restriction

Fix an effective enumeration of pairs $(M_j,k_j)$, where $M_j$ is a program and $k_j\ge1$ is an integer. One can use the binary descriptions with a length field and assign a default pair to invalid descriptions. Every pair occurs and decoding each of the first $n$ entries takes time polynomial in $n$.

The program $U$ uses only its input length $n$. Fix $K$ as below and let $q=\lfloor n/K\rfloor$. It appends $2^q$ initial zeros, followed by $n$ blocks of $2^q$ bits each. In block $j$, for $0\le j<n$, let $m_j=\lfloor q/(k_j+1)\rfloor$. For each of the $2^{m_j}$ words $y$ of length $m_j$, in increasing order of their little-endian indices, simulate $M_j(y)$ for at most $2^{k_jm_j}$ steps. Append one bit stating whether $M_j$ accepted within the limit. Pad the rest of the block with zeros. After the last block, reject.

For each $j$, the simulated steps sum to at most $2^{(k_j+1)m_j}\le2^q$, and the block writes $2^q$ bits. A fixed implementation uses time $\operatorname{poly}(n)\,2^{bq}$ for a constant $b$, including bounded simulation overhead and input generation. The routine has the same polynomial overhead exponent for each value of its parameter $K$. Fix $K>2b$, so the program finishes within $2^n$ simulated steps for all sufficiently large $n$. Bounded inner simulations also cover programs that themselves simulate other programs. The logger of $D$ records only the append instructions executed by the outer $U$. Hence the index $i_*$ of $U$ in the diagonal enumeration has the advertised accepting cylinder.

For $f\in E$, choose one pair $(M_j,k_j)$ with $M_j$ deciding $f$ within $2^{k_jm}$ steps at all sufficiently large lengths $m$. The correct truth table of $f$ on $m_j=\lfloor n/(K(k_j+1))\rfloor$ bits is then present in the frozen row on the fixed ray. Its bit on $y$ is at cell

$$
(j+1)2^q+\operatorname{index}(y).
$$

The block is aligned, so the low $m_j$ bits are just $y$. Fix the remaining cell bits, the time $T(n)$, and the logger field. These constants depend on the length and the code of the machine, and the address uses no circuit for generating the truth-table bit. In the project's gate convention, fixing this suffix changes a budget $s$ to at most $\max(s,1)$. In particular the positive budgets used here are preserved. If $\lambda=K(k_j+1)$, use rate parameter $2\lambda r$ on the source and $\lfloor n/\lambda\rfloor$ as the target length. For $n\ge\lambda$, $n\le2\lambda\lfloor n/\lambda\rfloor$, so the bound on the source is at most $2^{\lfloor m_j/r\rfloor}$. As $n$ is unbounded, so is $m_j$. This proves (2) implies (1).

## One joint evaluator supplies common lengths

Choose an integer $A$ such that $a(n)+n\le An$ for $n\ge1$. A single language $G$ works at **every** encoded length $M\ge A$. Compute $n=\lfloor M/A\rfloor$, take the first $a(n)$ bits as an address and the next $n$ bits as $x$, and ignore the other bits. Simulate $D(x)$ up to the designated time and answer the canonical query. Give short inputs any fixed output. The time bound $2^{O(n)}$ puts $G$ in $E$.

Given a circuit for $G$ at $M$, fix its suffix to $x$ and the unused bits. This yields the table of $D(x)$. Starting from one such $M$, the same budget works for all $x$ of length $n=\lfloor M/A\rfloor$. Since $M\le 2An$ when $n\ge1$, an arbitrarily large good length for $G$ at rate $1/(2Ar)$ gives a good table length at rate $1/r$. This proves (1) implies (3) and uses good circuit lengths of $G$ without any promise about their divisibility by $A$. Statement (3) implies the claim for every eventually accepted ray, which includes (2).

## Consequence and scope

The negation of (1) is the existence of one $f\in E$ with $C_f(n)>2^{\delta n}$ for some $\delta>0$ and all sufficiently large lengths $n$. This is the exponential circuit-hardness hypothesis in the Impagliazzo–Wigderson derandomization theorem. The fixed-ray result identifies where this hypothesis appears in the tableau approach. Even on a known accepting ray whose program uses only the input length, compressing this canonical table at arbitrarily small exponential rates would give the same rates for every language in $E$. It suffices to inspect a single frozen row and to expose the bits of a contiguous aligned address. [Impagliazzo and Wigderson, *P = BPP if E Requires Exponential Circuits*](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf)

For applications to a sound and complete local interface, the intended table must actually expose the specified logger bit. An interface may allow different valid tables and admit much smaller witnesses. [WitnessRegions.md](WitnessRegions.md) treats that case. Related work uses succinct simulation and canonical computational histories to prove circuit lower bounds in the exponential hierarchy. The restriction here uses one fixed accepting ray, a literal suffix restriction, and a joint evaluator to transfer the rates in both directions. [Chen, Hirahara and Ren, *Symmetric Exponential Time Requires Near-Maximum Circuit Size*](https://hanlin-ren.github.io/files/pdf/stoc24_S2E_lb.pdf)

[`SuffixRates.lean`](SuffixRates.lean) formalizes both restriction arguments with the project's gate model, exact integer rates, scale factors, and common lengths. Its hypotheses state the eventual equality of the restricted oracle and the target bits. The construction of $U$, the joint evaluation algorithm for $G$, and their time bounds establish those hypotheses in the text.
