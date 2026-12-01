# Shallow sampling from bounded independence for distant codes

Let \(D\subseteq\{0,1\}^n\) be a code with minimum distance at least \(\delta n\), for \(\delta>0\), and with a depth-\(b\), size-\(s_D\) unbounded-fan-in AND/OR membership circuit. Let \(\nu\) be any distribution supported on \(D\) of min-entropy at least \(r\), meaning that each word has probability at most \(2^{-r}\). For instance, this holds for the uniform distribution on an affine subspace of dimension \(r\) contained in \(D\).

Let \(G:\{0,1\}^{\ell}\to\{0,1\}^n\) be a depth-\(d\), size-\(s\) Boolean map with arbitrary shared gates, with \(d\ge1\). Negations can be attached to inputs by including both polarities. Write \(L=2+s+s_D+n+\ell\) and \(e=d+\max(b,1)\). For \(j\ge1\), let \(B_j\) bound the total influence of any circuit of depth at most \(j\) and size at most \(2L\). Boppana gives \(B_j=O_j((\log L)^{j-1})\). Define
\[
t=1+\left\lceil4(B_d/\delta+B_e+1)\right\rceil.
\]
Suppose \(r\ge t\). If \(\mu\) is \(k\)-wise independent for \(k\ge C_e(\log L)^{O(e)}(t+2)\), there is **no** such map \(G\) with \(G_*\mu=\nu\). In fact, the same impossibility holds if their total variation distance is at most \(2^{-t-1}\). This is a statement about one map and one source, so it also rules out a single shallow map for two such sources simultaneously. In particular, for any fixed polynomial size and seed-length exponent and any fixed depth, sufficiently high polylogarithmic independence is incompatible with exact sampling of such a source of linear information dimension. [Harsha and Srinivasan](https://arxiv.org/abs/1604.08121) · [Boppana](https://doi.org/10.1016/S0020-0190(97)00131-2)

## Why good codes obstruct shallow sampling

The bounded-independence theorem transfers all the following tests from \(\mu\) to the uniform seed \(\sigma\) at error at most \(2^{-t-1}\). Test validity in \(D\) after \(G\), and test equality to any one prescribed output word. The equality test is one unbounded-fan-in AND. The extra gates take depth at most \(\max(b,1)\). The total variation allowance and fooling together therefore imply
\[
\Pr_{\sigma}[G(\sigma)\in D]\ge1-2^{-t},
\qquad
\Pr_{\sigma}[G(\sigma)=c]\le 2^{1-t}
\quad(c\in D).
\]
The second inequality holds for every \(c\) without a union bound, by applying fooling separately to each equality test.

View the seed cube as a directed graph with one move flipping each coordinate. Count directed edges divided by \(2^\ell\), so the sum of edge crossings of a Boolean test is its total influence. For a nonempty fiber \(A=G^{-1}(c)\) of uniform mass \(p\), its outgoing boundary has count at least \(p\log_2(1/p)\). A proof takes \(Y\) uniform on \(A\). The conditional entropy \(H(Y_i\mid Y_{-i})\) equals the probability, over \(Y\), that the \(i\)-flip stays in \(A\), since each such conditional fiber has size one or two. The sum of these entropies is at most \(H(Y)=\log_2|A|\) by the chain rule and conditioning. The remaining moves give the stated boundary.

Summing over valid fibers gives departure count at least \((1-2^{-t})(t-1)\). A departure either moves to another valid word, changing at least \(\delta n\) output bits, or changes the validity test \(J=[G\in D]\). Hence
\[
\delta n (1-2^{-t})(t-1)
 \le \sum_{i=1}^n \operatorname{Inf}(G_i)
      + \delta n\,\operatorname{Inf}(J).
\]
This is the finite distance-weighted counting inequality before applying circuit bounds. No seed-width factor is needed for moves into invalid words. Applying Boppana to the output bits and to \(J\) bounds the right side by \(n B_d+\delta n B_e\), contrary to the chosen \(t\). Lean verifies the distance-weighted edge counting step. [Finite inequality](SamplerDistanceInfluence.lean)

## A pair with linearly many matching coordinates

Take a good binary LDPC code \(D\) of linear dimension. It has positive relative distance, and constant-weight parity checks give an \(\mathsf{AC}^0\) membership test. By counting Hamming balls, some coset of \(D^\perp\) has distance \(\Omega(n)\) from zero. Indeed the quotient has \(2^{\dim D}\) classes and there are only \(2^{H_2(\gamma)n}\) words of weight at most \(\gamma n\) for sufficiently small constant \(\gamma>0\). Use a representative of such a class for a nonzero functional \(\chi\) on \(D\). Put \(U=\ker(\chi|_D)\) and choose \(a\in D\setminus U\).

The uniform sources on \(U\) and \(a+U\) are distinct. Their marginals agree on every set of fewer than \(\Omega(n)\) raw coordinates, by the relative dual distance. Each is supported in the same easily checked code \(D\) and has an information set of size \(\dim D-1\), so each is subject to the sampling impossibility. The choice of a far character here is existential. A deterministic family of pairs is obtained by taking the product of an explicit good LDPC code and an independent block of comparable length, then taking even or odd parity on the second block. Any proposed sampler for either product also samples the uniform good code after projecting to the first block. [Sipser and Spielman](https://doi.org/10.1109/18.556667)

Bogdanov, Dinesh, Filmus, Ishai, Kaplan and Srinivasan study this approach to distinguishers via bounded independence. Their Proposition 7.4 gives a local-coordinate sampler obstruction for good LDPC sources. The argument here replaces coordinate locality by arbitrary constant depth and polynomial size, at a sufficiently high polylogarithmic independence level depending on those bounds. It uses the ability to recognize the enclosing code shallowly, bounded-independence fooling, and low total influence. It does not give an indistinguishability lower bound for circuits reading the code coordinates directly. [Bounded Indistinguishability for Simple Sources, §7.2](https://eccc.weizmann.ac.il/report/2021/093/revision/1/download/)
