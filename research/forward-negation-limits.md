# Feasible negation counts and a limit of the first-NOT argument

The size of a circuit at a prescribed NOT budget and the existence of a circuit at that budget give distinct questions. We use the standard forward binary representation of the layer. The statements concern stationary conjunctive dynamics \(F\), one deleting negative unit on a root bit \(r\), and all states designated as finishes. A cut labels every start true and every finish false, with truth preserved by each present edge.

## Exact worst case as a function of the clock width

A safe instance with \(h\) clock bits always has a coherent cut using at most \(\lceil\log_2(h+1)\rceil\) NOT gates with arbitrary size. This count is attained by explicit stationary Horn 3-CNF graphs with at most \(O(h^3/\log(h+2))\) state bits and at most four occurrences of every transition variable. Thus the minimum NOT count can already be logarithmic in the state width without imposing any circuit size limit. The leading coefficient in the state width given by this construction is at least \(1/3\).

For the upper bound, the backward cut is
\[
 C(i,x)=\bigvee_{0\le t<L-i}(F^t(x))_r
\]
on the valid layers. Extend its values to be zero for \(i>L\). For each fixed clock, the state slice is monotone. Along any coordinatewise increasing chain of inputs, a drop of the label from one to zero must therefore change at least one clock bit from zero to one. There are at most \(h\) drops. Apply Markov's inversion theorem. [Maximal backward cut and its semantics](guarded-cut-period.md) · [Markov, On the inversion complexity of a system of functions](https://doi.org/10.1145/320941.320945)

The state-dependent upper bound improves this count when the declared clock is large. Let \(T_0=7(m+1)^2+P\) be the cutoff from the conjunctive dependency graph, including the zero sentinel if needed. Put \(b=\lceil\log_2(T_0+1)\rceil\). The saturated cut is independent of time at \(i\le L-T_0\). As in the [forward-clock compression](guarded-forward-clock.md), the label on valid time codes factors through the \(b\) low bits and two fixed-threshold comparators on the high bits. All these parameter bits are monotone functions of the original clock bits. On invalid codes extend the label using that same factorization. A drop along a chain must consume one parameter flip, since each fixed parameter slice is monotone in the state. Markov's upper bound is now \(\lceil\log_2(b+3)\rceil\). The period estimate implies \(b=O(\sqrt{m\log(m+2)})\), so the upper bound on the minimum NOT count is also \(\tfrac12\log_2 m+O(\log\log(m+2))\). This argument makes no size claim for that budget. [Period bound](guarded-cut-period.md)

### A sparse graph forcing every clock drop

Fix \(h\ge1\), put \(L=2^h-1\), and set
\[
 \tau_j=2^{h-j}-1,\qquad i_j=L-\tau_j,\qquad 0\le j\le h.
\]
The \(i_j\) increase coordinatewise in their forward binary encodings, with one clock bit changing at each step. We will create a nested list of states \(x_0\le\cdots\le x_{h-1}\) such that every cut is true at \((i_j,x_j)\) and false at \((i_{j+1},x_j)\).

Take \(s=2^{\lceil\log_2 h\rceil}\). Choose a time \(t_j\in[\tau_{j+1},\tau_j)\) for each \(j<h\), with the \(t_j\) pairwise distinct modulo \(s\). Each interval has power-of-two length. All intervals shorter than \(s\) lie below \(s\) and are disjoint, so any choice in them gives distinct residues. Each remaining interval has length at least \(s\) and contains every residue. Use additional unused residues for these intervals. The resulting times satisfy \(0\le t_{h-1}<\cdots<t_0<L\).

Choose distinct odd primes \(p_1,\ldots,p_a\) with \(Q=s\prod_\nu p_\nu>2L\) and \(\sum_\nu p_\nu=O(h^2/\log(h+2))\). For sufficiently large \(h\), use all odd primes up to \(Ah\) for an absolute constant \(A>\ln 2\). The estimates \(\sum_{p\le x}\ln p\sim x\) and \(\pi(x)=O(x/\ln x)\) imply the claimed bounds. The finitely many small \(h\) can use larger \(A\). This choice and the graph tables are constructible in polynomial time in \(h\). [Chebyshev function and explicit estimates](https://arxiv.org/abs/2002.11068)

The dynamics consist of one rotating selector track of length \(s\), one rotating track of length \(sp_\nu\) for each prime, and a binary AND tree with independently padded constant-one leaves to make it balanced. Let its depth be \(d\). Define \(e_j=(t_j-d)\bmod s\). The selector track has one designated output cell. At phase \(u\in\mathbb Z\), it samples the slot \(u\bmod s\) of an enable-bit array. The marker output for prime \(p_\nu\) is one exactly when
\[
 u\bmod s=e_j,\qquad u\bmod p_\nu=(t_j-d)\bmod p_\nu
\]
for some \(j<h\). The marker function is a table of constants of length \(sp_\nu\). It is sampled by the designated cell of that rotating track. For each \(j<h\), the enable array sets exactly the slots \(e_0,\ldots,e_j\) to one.

For each enable array, let \(c_j(u)\) be the hypothetical state at signed phase \(u\) defined as follows. Every track cell at position \(q\) contains its table value at \(u+q\). A tree node of height \(v\) contains the conjunction of its descendant leaves at phase \(u-v\). A dummy input is constantly one. Rotation and the tree updates give \(F(c_j(u))=c_j(u+1)\) for all integer \(u\), including negative phases. In particular the tree is initialized consistently with its past. By the tree delay, the root at phase \(u\) reads the conjunction of the markers and selector at phase \(u-d\). By the distinct selector residues and CRT, this root is one precisely when \(u\equiv t_\ell\pmod Q\) for some \(\ell\le j\). All these residues lie in \([0,L)\). There is no root hit in \([-L,0)\), because \(Q>2L\). The first nonnegative hit for the \(j\)-th enable array is \(t_j\).

Define \(x_j=c_j(0)\). Nesting of the enable arrays makes each track cell and each conjunction at phase zero monotone in \(j\), so \(x_j\le x_{j+1}\). Let the starts consist of the \(h\) points \(c_j(-i_j)\); this predicate is a list of \(h\) equality tests. The prefix from \(c_j(-i_j)\) to \(x_j\) is present at every step, because it samples the guard only at phases \(-i_j,\ldots,-1\). Thus the cut must be true at \((i_j,x_j)\). The same start cannot reach a finish, since its first missing edge occurs at layer \(i_j+t_j<L\). All listed starts have this property, proving safety. From \((i_{j+1},x_j)\), the remaining \(\tau_{j+1}\) edges sample phases \(0,\ldots,\tau_{j+1}-1\), which precede \(t_j\). This yields a path to a finish and forces the cut to be false there.

Hence the chain
\[
 (i_0,x_0)\le(i_1,x_0)\le(i_1,x_1)\le
 (i_2,x_1)\le\cdots\le(i_h,x_{h-1})
\]
forces \(h\) drops in every cut. This proves the lower bound \(\lceil\log_2(h+1)\rceil\) for every circuit computing any extension of a cut on the valid codes.

A rotation is encoded by two equality clauses per bit. Each AND output uses three Horn clauses and the guard uses the single negative unit on the old root. Each old track bit contributes two occurrences to rotation and at most two as a tree input. No old tree bit has multiple parents. The independent constant-one padding bits avoid sharing the same leaf variable. Thus the transition has the announced occurrence bound. State width is \(O(s+s\sum_\nu p_\nu+a)=O(h^3/\log(h+2))\). The start listing is polynomial in that width. [Finite prefix and suffix forcing in Lean](ForwardOrbitDrops.lean) · [Related stationary Horn encoding and balanced tree](global-schaefer-time.md)

## State width and the leading constant

The exact clock-width result used explicit correlated tracks. A probabilistic packing uses independent prime tracks and sharpens the extremal bound as a function of state width. It supplies a family with \(m=O(k^2(\log k)^4)\) state bits and \(k\) forced drops. Choosing \(k\) on the order of \(\sqrt m/(\log m)^2\) and padding with unused state bits if necessary proves that the worst-case minimum number of NOT gates, with arbitrary circuit size and clock width, is \(\tfrac12\log_2 m+O(\log\log(m+2))\). The previous construction is deterministic uniform and attains the exact clock-width bound. The sharper state-width construction is a randomized generator of safe graphs, with the forced-drop guarantee holding with high probability.

Take an integer \(k\) sufficiently large, \(a=\log_2 k\), \(b=\log_2 a\), and
\[
 B=\lceil 4ka/b\rceil,\qquad H=B+k,\qquad
 L=2^H-1,\qquad \tau_j=2^{H-j}-1,\qquad i_j=L-\tau_j\quad(0\le j\le k).
\]
Independently choose \(t_j\) uniformly in \([\tau_{j+1},\tau_j)\) for \(0\le j<k\). Its interval length \(D_j=2^{H-j-1}\) is at least \(2^B\). Use \(r=\lceil 2H/b\rceil\) distinct primes \(p_\nu\) in \([Q,2Q]\), where \(Q=\lceil k a^3\rceil\), and let \(P=\prod_\nu p_\nu\). The prime number theorem ensures enough primes there, since \(r=O(k a/b^2)\) and the interval contains \(\Theta(k a^2)\) primes. The primes are constructible by trial division in time polynomial in \(k\). [Prime-counting estimates](https://arxiv.org/abs/2002.11068)

Call a sample good if every integer \(t\in[-L,L]\) with
\[
  t\bmod p_\nu\in\{t_j\bmod p_\nu:0\le j<k\}\qquad(1\le\nu\le r)
\]
is one of the sampled \(t_j\). To bound the probability of a false hit, fix \(t\in[-L,L]\) and an assignment of each prime to an index \(j\) claiming that residue. Let \(P_j\) be the product of primes assigned to \(j\). A nonempty group requires \(t_j\equiv t\bmod P_j\) and \(t_j\ne t\). If \(P_j>2L\) this is impossible, since \(t_j\in[0,L)\). If \(P_j\le D_j\), there are at most \(2D_j/P_j\) possible values. If \(D_j<P_j\le 2L\), the interval has at most one possible value and
\[
 \frac{1}{D_j}\le \frac{2^{k+1}}{P_j}.
\]
Every group in the latter case contributes more than \(B\) to \(\log_2 P\), so there are at most \(\log_2 P/B\) of them. The \(t_j\) are independent. A product bound and union over \(2L+1\) times and \(k^r\) assignments give
\[
 \Pr(\text{sample is bad})
 \le (2L+1)(2k)^r P^{-1+(k+1)/B}.
\]
For sufficiently large \(k\), \((1-(k+1)/B)\log_2 Q\ge a+2b\). Since \(P\ge Q^r\), the logarithm of the bound is at most \(H+1-r(2b-1)\le 2-H\). In particular a good tuple exists.

Use one rotating track of length \(p_\nu\) per prime and the same balanced AND tree. For the \(j\)-th enable state, the designated cell of track \(\nu\) at phase \(u\) tests whether \(u\bmod p_\nu\) is one of \((t_\ell-d)\bmod p_\nu\) for \(0\le\ell\le j\), with \(d\) the tree depth. Prepare the hypothetical state \(c_j(u)\) at every signed phase by the same rotation and past-buffer rule as above. The root at phase \(u\) now tests \(u\bmod p_\nu\in \{t_\ell\bmod p_\nu:\ell\le j\}\) at every prime. By goodness, its hits in \([-L,L]\) include \(t_0,\ldots,t_j\) and belong to the full sampled list. A sampled \(t_\ell\) with \(\ell>j\) might also satisfy the restricted test if its residues were already covered. This possibility must be excluded, since it could give an earlier hit than \(t_j\).

For this additional exclusion, strengthen goodness to require that for each chosen \(t_\ell\), at least one prime has \(t_\ell\bmod p_\nu\) different from every \(t_j\bmod p_\nu\) with \(j\ne\ell\). The same union bound ensures this property as well. Condition on \(t_\ell\), and assign each prime to an index other than \(\ell\). The remaining samples are still independent, and \(t_j\ne t_\ell\) holds automatically for \(j\ne\ell\) by disjointness of their intervals. The same product bound applies to this fixed \(t_\ell\). Union over \(\ell\) adds at most \(k(2k)^r P^{-1+(k+1)/B}\), smaller than the earlier bound. Hence the overall success probability is at least \(1-2^{3-H}\).

Now each enable state has exactly the indicated hits in \([-L,L]\). The remaining proof uses the same starts \(c_j(-i_j)\) and test states \(x_j=c_j(0)\). Nesting, presence of the prefix, and validity of the suffix from \((i_{j+1},x_j)\) follow as before. Every sampled graph is safe even if it fails goodness, since each start still has a missing edge at or before \(i_j+t_j<L\). The update has the same four-occurrence bound. There are \(O(rQ)\) state bits, which is at most \(O(k^2(\log k)^4)\), and polynomial-time construction given the samples. The construction proves a bound on the minimum number of NOT gates, with no limitation on the size of the circuit.

## Capacity limit of black-box first-NOT elimination

Consider a first-NOT restriction argument that replaces an \(N\)-variable target by a smaller target \(H\) depending essentially on \(r\) variables. The seed \(h(z)\) is exposed at base points \(u(z)\in\{0,1\}^N\). The proof only uses that the first NOT's input \(g\) is monotone and has size below a seed threshold. After a mismatch \(h(z)=0,\ g(u(z))=1\), it keeps the NOT's input constant on an upper face of \(u(z)\) and embeds \(H\) there by pins and aliases. After the opposite mismatch it uses a lower face. The argument relies on monotonicity to justify either freezing operation. These are the two directions in the [asymmetric recursion argument](guarded-cut-near-fischer.md). [Kardeş, Lemma 2.1 and Remark 2.2](https://eccc.weizmann.ac.il/report/2026/354/)

An upper embedding of an \(r\)-essential-variable function needs at least \(r\) zero coordinates available in \(u\), because positive pins and aliases can only vary among those coordinates. A lower embedding needs at least \(r\) one coordinates. In particular upper capacity implies \(|u|\le N-r\), and lower capacity implies \(|u|\ge r\). These bounds hold even if the two candidate embeddings share variables or depend on the seed assignment.

If \(N<2r\), take the specific monotone, \(O(N^2)\)-gate function
\[
 g(x)=1[|x|\ge r].
\]
It agrees with \(h(z)\) at **every point eligible for the proof's corresponding disagreement**. Indeed, when \(h(z)=0\) and an upper embedding has enough capacity, \(|u(z)|\le N-r<r\), so \(g(u(z))=0\). When \(h(z)=1\) and a lower embedding has enough capacity, \(|u(z)|\ge r\), so \(g(u(z))=1\). The seed can still disagree with \(g\) elsewhere, but no such disagreement satisfies the capacity test. Thus the abstract black-box claim that *every* small monotone \(g\) provides a usable mismatch fails at \(N<2r\) when a quadratic-size threshold is below the seed threshold. The scope here is the black-box proof. Full-circuit constraints and substitutions beyond pins and aliases can give further information. [Face-capacity inequality in Lean](FirstNotCapacity.lean)

For an iteration of this black-box strategy, let \(n_a\) be the arity at level \(a\), with every retained target essential on its \(n_{a-1}\) variables. The doubling test at each step requires \(n_a\ge2n_{a-1}\), giving \(N=n_d\ge2^d n_0\). This is a limitation of the elimination argument even if the two branches are presented by overlapping raw variable sets. If the final lower bound is inherited from the seed's monotone circuit size, the elementary monotone DNF upper \(O((n_0+1)2^{n_0})\) bounds the possible size threshold. A superpolynomial lower bound in \(N\) therefore needs \(n_0/\log_2 N\longrightarrow\infty\). Hence
\[
 d\le \log_2 N-\log_2\log_2 N-\omega(1)
\]
in this proof regime. Extra clock and state coordinates only increase the total indexed arity. This obstruction leaves open other lower-bound methods and size-dependent arguments at budgets with smaller deficits.
