# Complete trajectory complexity for two saturating shifts at binary width

The trajectory threshold problem for a succinct word over the two saturating unit shifts is \(\mathsf P^{\mathsf{NP}^{\mathsf{PP}}}\)-complete under deterministic polynomial-time many-one reductions when the width is given in binary. The two maps are fixed by the width. The hardness construction uses both symbols and one polynomial-size circuit for the symbol at a binary time index. Equality of the endpoint to a supplied target is complete as well. The upper bound uses the signed-prefix tests in the [general two-letter analysis](ordered-unit-defect-trajectories.md).

## Last threshold crossing

Let the states be \([0,N]\cap\mathbb Z\), with updates \(X_t=\min(N,\max(0,X_{t-1}+s_t))\) for \(s_t\in\{-1,1\}\). Write \(S_t=\sum_{u=1}^t s_u\) and \(Z_t=X_t-S_t\). Then \(Z_t\) is the projection of \(Z_{t-1}\) onto \([-S_t,N-S_t]\). Fix an integer \(c\) and track the comparison \(Z_t\ge c\). If \(S_t\le-c\), the comparison becomes true. If \(S_t>N-c\), it becomes false. It retains its previous value in all other cases. If \(S_T=0\), the endpoint comparison \(X_T\ge c\) is the value written by the final crossing, or the initial comparison when there is no crossing.

## Majority rows with either output bit

Take a polynomial-time predicate \(V(\rho,y)\) with \(y\) of length \(r\ge1\), where \(\rho\) is a row address. A row qualifies if strictly more than \(M/2\) values of \(y\) satisfy the predicate, where \(M=2^r\). It has a polynomial-time known label \(b(\rho)\). Choose \(N=2M+2\), threshold \(c=M+1\), and initial state \(c-1\).

In the first part of a row, enumerate \(y\) and emit two shifts per \(y\). In the second part, reverse those shifts and exchange the signs. Every row starts and ends its signed prefix sum at zero, and the second part retraces the partial sums of the first part.

- For \(b(\rho)=1\), emit \(--\) when \(V(\rho,y)\) holds and \(+-\) otherwise. The minimum signed sum is \(-2C\), where \(C=|\{y:V(\rho,y)\}|\), and the maximum is at most \(1\). The true overwrite condition is met precisely when \(2C\ge M+1\), equivalent to \(C>M/2\). The false overwrite condition is never met.
- For \(b(\rho)=0\), emit \(++\) when \(V(\rho,y)\) holds and \(-+\) otherwise. The maximum signed sum is \(2C\), and the minimum is at least \(-1\). The false overwrite condition is met precisely when \(2C>M+1\), again equivalent to \(C>M/2\) because \(M\) is even. The true overwrite condition is never met.

Thus the final comparison is the label of the last qualifying row, or zero if no row qualifies. Address bits consist of a row field, a half, an \(r\)-bit witness and one sign position. Reversal in the second half complements the witness and sign fields and flips the sign. Both symbols occur in every row. The row duration is exactly \(4M\), the width needs \(O(r)\) bits to describe, and the local transition circuit evaluates only the polynomial-time predicate and row label. Appending \(N-c\) up shifts makes the endpoint equal to \(N\) exactly when the threshold comparison holds.

## Lexicographically last feasible oracle transcript

Let an arbitrary deterministic polynomial-time machine \(D\) decide a language using an oracle \(K\in\mathsf{NP}^{\mathsf{PP}}\). Fix a polynomial upper bound \(q\) on the number of queries, and encode proposed answer strings \(a\in\{0,1\}^q\). For a halt with fewer queries, require surplus answer bits to be zero. Given \(a\), simulate \(D\) with those answers and record its queries. A row \(\rho\) consists of \(a\) followed by polynomial-length certificates for every yes claim. Its label is the eventual output of this simulation. Negative claims do not require certificates.

For each yes claim, the certificate supplies the nondeterministic choices of a machine for \(K\) and the answers of its own \(\mathsf{PP}\) oracle. A deterministic replay produces the precise list of oracle queries, including all queries dependent on earlier guesses. It checks that the proposed computation accepts. The remaining condition is a polynomial conjunction of signed \(\mathsf{PP}\) answers. These queries are available nonadaptively once the row is supplied. The \(\mathsf{PP}\) closure theorem for polynomial-time truth-table reductions puts this row qualifier in \(\mathsf{PP}\). Equivalently some polynomial-time \(V\) with polynomially many binary choices decides qualification by strict majority. We can use a fixed choice count across all rows, with padding so it is at least one. [Fortnow and Reingold, *PP is Closed Under Truth-Table Reductions*](https://doi.org/10.1006/inco.1996.0001)

Order rows lexicographically, with \(a\) the most significant field. The real oracle transcript has a qualifying certificate. If a proposed answer string is lexicographically larger, the first disagreement is a claimed yes on an actual no query, since the preceding answers determine the same query. Such a row has no qualifying certificate. Thus the last qualifying row gives the true output of \(D^K\). The reduction constructs the local circuits and binary parameters in polynomial time from the original input. No exponentially long word or table is provided to the instance. This proves hardness for the full deterministic oracle class with binary width. It applies to trajectory readout on a graph supplied for each instance.

The signed-prefix dynamics and the row encoding are mathematical arguments. The \(\mathsf{PP}\) closure step uses the cited theorem.
