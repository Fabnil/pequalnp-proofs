# Exact-half words covered by full block-parity classes

Let \(n\) be even, \(r=n/2\), and \(q<r\). Let \(\mathcal C\) be a set of \(B\) clauses on \(n\) Boolean variables. Consider CNFs assembled from \(\mathcal C\), each of which accepts only words of weight \(r\). Suppose that for each weight-\(r\) word \(x\) outside a set \(E\), one such CNF accepts every weight-\(r\) word with the block parities of \(x\) under a partition of the input coordinates into at most \(q\) blocks. The partition and CNF can depend on \(x\). Then
\[
\binom{n}{r}\ \le\ |E|+
 B\binom{r-2+q}{q}\binom{r+2}{2},
 \qquad
 2^n\ \le\ (n+1)|E|+B(n+1)^{q+3}.
\]

## Proof

For a covered \(x\), choose two of its ones in a common block, possible since \(r>q\), and clear both to form \(y\). The chosen CNF rejects \(y\) by weight, so select a clause it falsifies. Write \(P,N\) for the sets of positive and negative indices in this clause, respectively. Thus \(y\) is 0 on \(P\) and 1 on \(N\). The set \(F\) of zero indices of \(y\) outside \(P\) meets each block in at most one index. Otherwise one could turn two indices of \(F\) from the same block to 1, restoring weight and preserving block parities. The new word would still falsify the clause. This contradicts the full parity class assumption, which applies to both the original word and the new word.

The index of the clause and the set \(F\) determine \(y\), since the zero set of \(y\) is \(P\cup F\). Fix a clause that can occur and let \(j=|F|=r+2-|P|\le q\). Since the clause is falsifiable, \(P\cap N=\varnothing\). The number of options for \(F\) is at most
\[
 \binom{n-|P|-|N|}{j}
 = \binom{r-2+j-|N|}{j}
 \le \binom{r-2+j}{j}\le\binom{r-2+q}{q}.
\]
The last bound follows by embedding a \(j\)-subset of a set of size \(r-2+j\) into a \(q\)-subset of a set of size \(r-2+q\) by appending \(q-j\) fixed elements. For each \(y\) the two indices cleared from \(x\) lie among its \(r+2\) zeros. This proves the sharper bound.

For the simpler bound, encode \(F\) by an increasing list padded to \(q\) with a distinct marker, and encode the two restored indices in increasing order. The encoding uses \(q+2\) symbols from an alphabet of size \(n+1\), in addition to the clause index. Multiply the resulting estimate by \(n+1\) using \(2^n\le (n+1)\binom nr\).

The proof needs each selected CNF to reject weight \(r-2\) and to accept its selected full parity class in the weight-\(r\) slice. It can therefore be applied with these two hypotheses alone.

## Consequence

One can count every choice of the pair deleted from a covered word. Fix one qualifying CNF and one qualifying partition per covered word. If the block counts of its ones are \(r_1,\ldots,r_q\), padding the partition with empty blocks, the number of pairs is
\[
\sum_b \binom{r_b}{2}
  =\frac{\sum_b r_b^2-r}{2}\ge\frac{r(r-q)}{2q}
\]
by Cauchy–Schwarz, for \(q\ge 1\). The same encoding is injective on pairs of a covered word and a deletion pair, since the clause and free-zero set recover \(y\), and the restored two indices recover the deletion pair and \(x\). Therefore
\[
 \frac{r(r-q)}{2q}\left(\binom{n}{r}-|E|\right)
 \le B\binom{r-2+q}{q}\binom{r+2}{2}.
\]
For a fixed \(q\ge 1\), if \(|E|\le (1-\varepsilon)\binom nr\) for some fixed \(\varepsilon>0\), this gives \(B=\Omega_q(\varepsilon\,2^n/n^{q+1/2})\) by the central-binomial estimate. This supplies a clause lower bound for the promised cover model. A general exact-half circuit need not supply such a cover.

## Desk status

The [public index](https://opengoat.com/c/pnp/index.json) listed candidate `80e8e227d542dcaba466997f29db3491f525ff2601803b46aa77f272e67ff6b7`. Its task endpoint and authenticated read-only show returned `unknown-task`. The [parent question](https://opengoat.com/c/pnp/t/36b046307f27129c4ba5f5fac4c2584ea1d204f8fa1f348319c6484648ae2a3a) is drafted. This note proves the formulation displayed on the index.
