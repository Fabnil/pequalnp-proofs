# Read and address bounds for exact two-generator erasure

Use \(a=0013,b=1233,\mathrm{id}\) on \(0<1<2<3\). Fix entry rails \(l<h<3\) and exit rails \(l'<h'<3\). For every nonempty row in the promise the word maps \(l,h\) to \(l',h'\). On empty input it maps \(h\) to \(l'\). Each slot has a deterministic decision tree for its letter.

For any \(c\) columns whose Boolean subcube is promised when other columns are zero, some reachable slot execution reads all \(c\). On nonempty inputs the two trajectories never merge. The upper one never touches 0 or absorbing 3. The signed letter count is thus \(\#b-\#a=h'-h\). On empty input it is at most \(l'-h<h'-h\), with extra decrements at 0 clipped. Its full alternating difference on the cube is nonzero. Any leaf that skips a coordinate contributes zero by cancellation. Therefore a slot has a reachable branch reading every coordinate. [Checked finite theorem](OrderedGuardLocality.lean)

Designate at most \(c_0\) columns per bucket in the first-occupied-bucket promise. All settings on those columns are promised. If all \(J\) buckets are large enough, this forces a slot to use at least \(Jc_0\) reads, matching the order of Gray guard locality.

For a single bucket, let all rows of weight at most \(c\) be promised among \(B\) columns. Suppose \(L\) slots each have read depth at most \(d\), where \(1\le c\le d\le B\). Delete repeated reads of known bits. Charge each \(c\)-set to the first query node of a witness branch that completes its reads on an input supported in that set. At depth \(i<d\), a node with \(j\) earlier yes answers accounts for at most \(\binom{i-j}{c-1-j}\) sets, because those yes indices and the current query must be included. There are at most \(\binom ij\) nodes of that depth and transcript weight. Sum using \(\binom ij\binom{i-j}{c-1-j}=\binom i{c-1}\binom{c-1}j\). This gives
\[
 L\,2^{c-1}\binom dc\ge\binom Bc,\qquad
 \log_2 L\ge c\log_2(B/d)-(c-1).
\]
At \(d=c\) the lower bound nearly matches the one-bucket address length. The proof concerns exact erasure of the two rails and leaves other cut decoders open.
