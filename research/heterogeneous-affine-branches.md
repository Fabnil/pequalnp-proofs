# Inner product against heterogeneous affine branches

Let \(N=2n\), let \(X\) be uniform on \(\mathbb F_2^N\), and put \(h(X)=(-1)^{q(X)}\), where \(q(x,y)=x\cdot y\). Consider a branch with acceptance function
\[
 H=G F_1 F_2.
\]
Here \(G\) is a conjunction of any number of affine clauses. A clause fails on an affine flat, with empty failure sets allowed. Every nonempty failure flat has codimension at most \(k\), where \(k\ge1\). Each \(F_i\) is a Boolean AND/OR circuit of depth at most \(d\) on affine probes. The normal vectors of the probes in each factor form a matroid in a fixed proper minor-closed class of binary matroids. These classes, probe lists and changes of coordinates can differ between factors. Either factor may be absent. The probe matroids of \(G\) and of the union are arbitrary, and a clause of \(G\) can mix probes from different parts.

For fixed \(d\ge1\), let \(S\) bound the gates and \(M\) the distinct probes in the two factors, and let \(L=\log(2+S+M)\). The proof yields
\[
 \left|\mathbb E[hH]\right|
 \le e^{-cN/2^k}+2^{-cN}
      +\sum_{i=1}^2 A_d e^{A_d L}
        \exp\left[-\frac{c_d N}{w_i L^{d-1}}\right],
 \tag{1}
\]
where absent factors contribute zero, \(w_i=O(\sqrt N)\) for each fixed proper minor-closed class, and \(w_i=O(\log(2+N))\) for a regular factor. The constant in each width bound can depend on the class. The estimate holds uniformly over the number of clauses of \(G\).

Suppose an OR of \(T\) such branches computes \([q=b]\) exactly, has \(S\) gates including the top branch conjunctions, and allows sharing. Each branch is contained in the target fiber, so some branch has \(|\mathbb E[hH]|\ge1/(4T)\), and \(T\le S\). Duplicated probes can be merged within each factor for the bound on \(M\). The growth rate theorem gives \(M=O((1+N)^2)\) distinct normals per branch for fixed classes, and each has at most two offsets. It follows from (1) that, for sufficiently large \(N\),
\[
 \log(2S) \ge c\min\{N/2^k,\ N^{1/(2d)}\}.
 \tag{2}
\]
For two regular factors the second term improves to \((N/\log(2+N))^{1/d}\). Indeed, if \(\log(2S)\) is smaller than a sufficiently small constant times both terms, the first error in (1) is smaller than \(1/(16S)\), and \(L^d\) is smaller than a sufficiently small constant times \(N/w_i\). The latter makes both approximation errors smaller than \(1/(16S)\) each. The remaining error is exponentially small in \(N\). The \(O(\log(2+N))\) contribution to \(L\) is negligible for this second threshold. In particular \(k\le(1-\epsilon)\log_2N\) for fixed \(\epsilon>0\) gives a stretched-exponential size lower bound. If there are no shallow factors, the bound uses just \(N/2^k\).

## A full basis for one probe matroid

Write the normal matrix in standard form \([I_r\mid D]\) on its span of rank \(r\). The \(r\) rows form a ground set. The coefficient support of each column is a range. For any \(u\) chosen ranges, first consider their columns \(J\) in \(D\). The restricted row patterns on \(J\) are columns of a dual matroid minor, obtained by contracting the basis columns outside \(J\) in \([D^\mathsf T\mid I]\). Its rank is at most \(u\). The dual class is again a proper minor-closed binary class, so the simplification of this minor has \(O(u^2)\) elements by the growth rate theorem. These are the distinct nonzero column patterns. The zero pattern adds one, and selected identity columns in the original matrix distinguish at most \(u\) additional rows. Thus the dual shatter function is \(O(u^2)\), and the number \(m\) of distinct ranges is \(O((1+r)^2)\). [Geelen, Kung and Whittle, Theorem 1.1](https://www.math.uwaterloo.ca/~jfgeelen/Publications/kung.pdf)

Apply the low-crossing matching theorem to the rows, leaving one row alone if the number is odd. At each matched pair add an edge and keep one of its endpoints as a representative. Repeat on the representatives until only one remains. At a stage with \(r'\) representatives, each range splits \(O(\sqrt{r'}+\log(2+m))\) pairs, because restricting the ground set preserves the shatter bound. The edges of all stages form a tree. Each joins two previously disjoint components, and the final component is connected. The sum of the stage bounds is \(O(\sqrt r+\log^2(2+r))=O(\sqrt r)\) for \(r\ge1\). [Csikós and Mustafa, Lemma 11](https://doi.org/10.4230/LIPIcs.SoCG.2021.28)

Use the sum of the two coordinate directions at each tree edge as a new direction. These \(r-1\) directions are independent by leaf elimination and span the even-weight subspace of the original \(r\) coordinates. Adjoin the last representative direction and an ambient basis of the common probe kernel. This is a basis of the full input space. Each probe changes on at most \(O(\max(1,\sqrt r))\) basis directions, since it changes on a tree edge exactly when its range splits that edge. The rank-zero case uses only kernel directions. For a regular probe matroid, use a logarithmic-congestion cycle basis of its dual, whose cycle space is the row space of the probe matrix. Lift the independent rows to input directions and adjoin kernel directions. This gives a full basis of width \(O(\log(2+r))\). Each change of basis is for analysis. [Knauer, Theorem 1.5](https://arxiv.org/abs/2609.02080)

## Fourier tail with local probes

On an independent uniform cube, suppose a depth-\(d\) circuit has arbitrary local predicates of width at most \(w\ge1\) at its inputs. Let \(s\) bound its size after unfolding, flattening successive equal gates and padding to alternating layers. The unfolding uses at most \((2+S+M)^{O_d(1)}\) positions for fixed \(d\). Let \(\ell=\lceil\log_2(2s+2)\rceil\). Its degree-\(D\) Fourier projection \(P\) satisfies
\[
 \|F-P\|_2\le A_d\sqrt{s}\,\exp\left[-\frac{c_d D}{w\ell^{d-1}}\right].
 \tag{3}
\]
First express each bottom predicate in width-\(w\) CNF or DNF whose top gate matches its parent and merge those gates. There is one such width-\(w\) formula per original first-layer gate. Their numbers of clauses do not enter the switching bounds.

Apply \(d\) successive product random restrictions to the currently free coordinates, with retention \(1/(C_dw)\) in the first round and \(1/(C_d\ell)\) at every subsequent round. Each nonretained variable is fixed to a fair bit. For the first \(d-1\) rounds, use Håstad's multi-switching lemma to obtain a common \(\ell\)-partial decision tree of depth at most \(u\) for the current bottom formulas. The failure probability on a fixed earlier leaf is at most \(s(24/C_d)^u\). At each new leaf write the depth-\(\ell\) trees in the opposite normal form and merge their top gates into the next circuit layer. The number of remaining gates and bottom formulas is still at most \(s\) per leaf. At the last round use ordinary switching for the output formula at each leaf, including when \(d=1\). Its failure probability is at most \((5/C_d)^u\). Conditional on the preceding rounds, there are at most \(2^{(d-1)u}\) earlier leaves, and on each leaf the next restriction on its unqueried free variables is still a product restriction. The restriction can be sampled globally and imposed on all leaves. Leaves incompatible with its settings are discarded. Choosing \(C_d\) large enough and taking a union bound shows that the final restricted output has a decision tree of depth at most \(du\), except with probability \(A_d s e^{-c_du}\). The final restriction has product retention \(p=C_d^{-d}/(w\ell^{d-1})\). [Håstad, Lemmas 3.3 and 3.8](https://www.csc.kth.se/~johanh/paritycorr.pdf)

For a random product restriction with retention \(p\), each original squared coefficient at degree \(v\) contributes the fraction \(\Pr[\operatorname{Bin}(v,p)>du]\) to the expected restricted squared Fourier tail above degree \(du\). Fix the free set and average over the fixed coordinate values to cancel cross terms. Then average over the free set. A decision tree of depth \(du\) has Fourier degree at most \(du\), and the Boolean output has squared norm at most one on every restriction. Thus the expected restricted tail is at most \(A_d s e^{-c_du}\). Take \(u=\lfloor pD/(4d)\rfloor\) when \(pD\ge8d\). For every \(v>D\) the binomial probability is bounded below by a positive absolute constant. The case of smaller \(pD\) is covered by enlarging \(A_d\). Taking square roots proves (3).

## Pruning the affine clauses and combining the estimates

Let \(a=a_k\) be the solution in \((1/2,1]\) of \(\sum_{j=1}^k a^j=1\). On the current affine flat, discard already satisfied clauses and terminate if all clauses pass or one fails everywhere. For any remaining clause its failure flat has relative codimension \(r\) with \(1\le r\le k\). Write its failure as \(r\) independent affine bits all zero on this flat. The complement splits disjointly by the index of the first one. These \(r\) child flats have relative codimensions \(1,\ldots,r\). Continue on the passing children. The weight \(a^c\) of a flat of ambient codimension \(c\) is at least the sum of its passing children's weights. Hence the sum of these weights on every terminal frontier is at most one. This is the first-satisfied-literal branching step for clauses, with weights determined by affine codimension.

Stop whenever the codimension reaches \(t=\lfloor N/8\rfloor\). The total measure of the stopped flats is at most \((2a)^{-t}\), since \(2^{-c}\le(2a)^{-t}a^c\) for \(c\ge t\). Let \(A\) be the union of the completed accepting leaves of codimension below \(t\). The indicators \(G\) and \(1_A\) differ on a set of measure at most \((2a)^{-t}\). An affine flat has Fourier coefficient sum in absolute value one, with all nonzero coefficients of magnitude equal to its measure. There are at most \(2^t\) disjoint accepting leaves of codimension below \(t\), so \(\|\widehat{1_A}\|_1\le2^t\). The identity \(2a=1+a^{k+1}\) gives \(\log(2a)\ge c2^{-k}\), including \(k=1\). Increasing constants handles small \(N\).

The same tree without early stopping gives \(|\mathbb E[hG]|\le(2a)^{-N/2}\). Each leaf of codimension \(c\) contributes at most \(\min(2^{-c},2^{-N/2})\), since the signed mass of any affine flat is at most \(2^{-N/2}\) by the flat Walsh spectrum of \(h\). The ratio of this bound to \(a^c\) is maximized at \(c=N/2\). The earlier density-increment argument in the one-sided case gives the stronger \((1-2^{-k})^{N/2}\) density bound. The frontier estimate here applies to either sign and allows the additional factors. [One-sided density argument](two-affine-limits.md)

Choose the full basis for each factor and project at degree \(D=\lfloor N/64\rfloor\) in those coordinates to obtain \(P_i\). The full basis change preserves the uniform distribution, so (3) holds globally after pullback. Each \(\|P_i\|_2\le1\). Cauchy–Schwarz gives
\[
 \|F_1F_2-P_1P_2\|_1\le\|F_1-P_1\|_2+\|F_2-P_2\|_2.
\]
Each \(\|\widehat P_i\|_1\le(\sum_{j\le D}\binom Nj)^{1/2}\le2^{N/16}\) by Parseval and the entropy bound. Summing over \(y\) gives \(\widehat h(a,b)=2^{-n}(-1)^{a\cdot b}\). Since pointwise multiplication induces convolution of Walsh coefficients,
\[
 |\mathbb E[h1_A P_1P_2]|\le2^{-N/2}\|\widehat{1_A}\|_1\|\widehat P_1\|_1\|\widehat P_2\|_1\le 2^{-N/4}.
\]
Replacing the factors next to \(1_A\) costs their global product error, since \(1_A\) is bounded by one. Adding the discarded mass and (3) proves (1).

## Comparison and application

The two factors generalize separate affine bases to dependent dictionaries of fixed excluded-minor classes and allow deeper upper circuits. The low-rank conjunction is a third component with arbitrary dictionary, arbitrary clause count, and potentially mixed clauses. The common-limit argument assumes low port deficiency in each factor, while here the matroid hypothesis gives coordinates in which probe supports are small. The ITCS 2026 model with one full-rank affine map per branch and its Problem 20 motivate the separate-factor case. [Two affine maps](two-affine-limits.md) · [Riazanov, Sofronova and Sokolov, Section 3 and Problem 20](https://doi.org/10.4230/LIPIcs.ITCS.2026.112)

Separate regularity does not imply common sparse directions. Take a dictionary consisting of two full bases \([I_N\mid D]\), where \(D\) is uniform in \(\operatorname{GL}(N,2)\). For each nonzero \(u\), the vector \(D^\mathsf Tu\) is uniform on the nonzero vectors. A union bound over pairs of total weight at most \(N/8\) is at most \(2^{2N H_2(1/16)}/(2^N-1)=\exp(-\Omega(N))\). Thus there are two bases with \(\operatorname{wt}(u)+\operatorname{wt}(D^\mathsf Tu)>N/8\) for every nonzero \(u\). For any list of \(j\) independent directions, the average probe width on their union is greater than \(j/16\). Each basis separately is regular. The separate-factor proof still applies to these bases. [Common sparse directions](sparse-directions-probe-minors.md)

The pinned width-three inner-product verifier has a unique witness whose last prefix bit is \(q\). That bit is the flag of a specified sparse-cover triple. With the bit most significant in the free witness order, one fixed clear layer of the second cut pass also reads it. For either representation, (2) applies when the output at the specified flag or cut address has the branch form above on the pins. At a cut address, first specialize the state and address, then check the factors' matroids and the failure ranks on the projected pin probes. The branch decomposition may differ between fixed outputs. The theorem concerns exact computation of this readout. [Verifier and fixed readouts](sparse-directions-probe-minors.md)

Lean checks the finite Kraft inequalities for clipped signed contributions, discarded mass and the number of retained leaves. The affine partition, changes of basis, Fourier tail and circuit lower bound are established in the text. [Lean](AffineKraft.lean)
