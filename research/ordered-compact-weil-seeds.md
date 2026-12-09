# Compact priority selection with arbitrary row weights

For a fixed polynomial-column parameter family, selecting a good seed is reducible to ordinary range avoidance even for arbitrary membership circuits \(R(u,z)\). This removes the weight promise from the [affine cover for listed rows](ordered-compact-seed-avoidance.md). Here \(u\) has \(p\) bits and \(z\) has \(q\) bits. For these parameters the reverse long-stretch reduction still applies, so the problem again has a deterministic \(\mathsf{FP}^{\mathsf{NP}}\) algorithm exactly when ordinary Avoid does. The affine-fiber step is checked in Lean. The argument limiting overflowing buckets uses Weil's bound.

## Parameters and a subset of the original seeds

Let \(q\) be the smallest power of two at least 16 such that, with \(B=2^q\) and \(j_0=\lceil\log_2(q+1)\rceil\),
\[
\sqrt B\ \ge 2^{18}(q+1)^2(p+1+j_0).
\tag{1}
\]
Such a choice is \(O(\log(p+2))\). For example the left-hand side eventually dominates the right with \(q\) an appropriate constant multiple of \(\log_2(p+2)\), and rounding up to a power of two increases the scale by less than two. Thus enumerating all columns is polynomial in the compact input lengths. Take \(k\) to be the largest even integer with \(64k^2\le B/[4(q+1)]\) and set \(c=64k^2\). We have
\[
\frac{B}{16(q+1)}\le c\le\frac{B}{4(q+1)},\qquad B>(q+1)(c+1).
\tag{2}
\]
The first inequality follows from rounding \(\sqrt{B}/(16\sqrt{q+1})\) down to an even integer, retaining at least half its value by (1). The strict inequality follows directly from the upper bound on \(c\) and (1).

The original seed specifies a polynomial of degree less than \(k\) over the binary field \(F=\mathbb F_{2^q}\). Since \(q\) is a power of two, the original parameter \(Q\) equals \(q\), and the column keys use the whole field. Restrict the seed search to polynomials
\[
P_s(X)=X^d+\sum_{i<d}s_i X^i,
\]
where \(d\) is the largest odd integer at most \(c/(4\sqrt B)\). Then \(d\ge c/(8\sqrt B)\) by (1), and \(d<k\) because \(c/(4\sqrt B)=16k^2/\sqrt B\le k/\sqrt{q+1}\). The \(m=dq\) freely varying coefficient bits give an ordinary original seed by setting the degree-\(d\) coefficient to one and all higher coefficients to zero. Evaluations at any \(d\) distinct columns vary affinely and bijectively over \(F^d\) by interpolation.

## Bounds on the first bucket

For an affine subspace of binary priority words prescribed by \(b\) independent bit equations, its inverse image under \(P_s\) has size at most
\[
 B/2^b+(d-1)\sqrt B.
\tag{3}
\]
Expand its indicator as the average of the \(2^b\) additive characters of the prescribed bits, with signs depending on the target word. The trivial character contributes \(B/2^b\). Each other term is a trace character \(x\mapsto(-1)^{\operatorname{Tr}(\beta x)}\) with \(\beta\ne0\), since the \(b\) coordinate forms are independent and the trace pairing is nondegenerate. Its sum on the priorities is the absolute trace sum for \(\beta P_s\), still of odd degree \(d\). The coprime-degree form of Weil's bound gives magnitude at most \((d-1)\sqrt B\). This counts columns with multiplicity when they have equal priority values. [Weil bound for polynomial trace sums, Section 2.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.68/LIPIcs.ICALP.2026.68.html)

The zero bucket has inverse image size at most \(1+c/4<c+1\), so it cannot overflow in this subset of the original seeds. Consider a nonzero first occupied bucket \([2^{j-1},2^j)\) with more than \(c\) marks. It fixes \(b=q-j+1\) high priority bits. Equations (3) and \((d-1)\sqrt B\le c/4\) imply \(B/2^b>c/2\), and hence \(2^b<2B/c\le32(q+1)\). Because no marked column lies before this bucket, every marked column has a nonzero high prefix of length \(b\). This property holds even for marks in later buckets.

## Encoding every bad seed in the restricted coefficient space

For each row \(u\), find its first \(d\) distinct marked columns in column order by testing all \(B\) possible columns. If the row is too short, it cannot witness overflow. For a candidate \(b\ge1\) with \(2^b\le32(q+1)\), map the free coefficients of \(P_s\) to the \(d\) high prefixes at those columns. This affine map onto \(\mathbb F_2^{bd}\) is surjective by interpolation and coordinate projection. Given any prefix vector, Gaussian elimination parametrizes its fiber by \(m-bd\) free bits.

Enumerate the \((2^b-1)^d\) vectors whose individual \(b\)-bit prefixes are all nonzero using \(H_b=\lceil\log_2((2^b-1)^d)\rceil\) bits. Use base-\((2^b-1)\) digits and add one to each digit. When \(b=1\) the only vector consists of ones and needs no bits. Codes beyond the list return a fixed default. The resulting total length for one vector and its fiber parameters saves at least
\[
bd-H_b\ge d[-\log_2(1-2^{-b})]-1\ge d2^{-b}-1
  \ge \frac{\sqrt B}{4096(q+1)^2}-1
  > p+j_0
\]
bits of the free coefficient string, by (1) and (2). All comparisons and integer code operations can be built uniformly with polynomially many gates. Use a single input length of \(m-\min_b(bd-H_b)\) bits plus \(p+j_0\) bits naming the row and the value of \(b\). Pad shorter encodings and invalid selectors. The resulting circuit has fewer than \(m\) inputs and \(m\) outputs, and its image covers every bad free coefficient string by naming its overflowing row and prefix length. An avoided output yields a good original seed after padding the coefficients. The same affine-fiber lemma applies to the linear part of the affine map after subtracting the fixed leading term's evaluations. [Finite Lean lemma](OrderedSeedCover.lean#L30)

## Reverse comparison

Apply the [known reverse construction](ordered-seed-selection.md#compact-seed-selection-contains-range-avoidance) to any circuit of stretch \(p\to kq\). For every row address \(u\), regard the circuit value as a *full* original seed, find any bucket of its partition with at least \(c+2\) columns, and mark \(c+2\) of them. The pigeonhole bound in (2) guarantees such a bucket even for degeneracies of the full seed's evaluation map. All \(B\) column priorities can be computed in polynomial time. No good seed is a circuit output. Polynomial-time reductions thus go from this long-stretch Avoid problem to the arbitrary-weight compact seed problem and from that seed problem to general Avoid. Stretch amplification with NP inversion gives the equivalence for \(\mathsf{FP}^{\mathsf{NP}}\) and transfers the Jeřábek–Korten circuit-size criterion. [Korten](https://arxiv.org/abs/2106.00875)

The parameters use a polynomial number of columns, so each row can be enumerated even though there are exponentially many rows. This does not provide an affine cover for the setting with exponentially many columns and an arbitrary succinct membership circuit. In the listed-row result, polynomial compilation uses the supplied list even when there are exponentially many possible columns. The two reductions handle different resource conditions.
