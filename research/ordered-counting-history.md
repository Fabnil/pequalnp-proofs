# Counting replies in shared preparation

Use the [empty-row oracle model](ordered-adaptive-unrestricted.md) with \(M=2^n\) independently addressed blocks. A deterministic common setup may now interleave relative \(\Sigma_2\) queries, raw reads and relative \(C_{=}\mathsf P\) queries. The decoder still has relative \(C_{=}\mathsf P\) access. Assume polynomial bounds on the original setup time and on the individual verifier resources in \(n\).

For all sufficiently large \(n\), every correct setup has at least \(2^{n-O(\log n)}\) distinct feasible counting-reply transcripts over all raw tables. In particular it must make at least \(n-O(\log n)\) shared counting queries on some table. This bound permits arbitrary interleaving.

## Simulating a small family of counting transcripts

Let \(H\) be the set of counting-reply strings obtained over all tables. Pad them to a fixed polynomial length, and let \(L=|H|\). This family can be listed by computation independent of the actual input table, using unrestricted time. The lower bound for \(\Sigma_2\)-only setup measures raw reads and oracle calls and allows that computation.

Simulate the setup once per \(z\in H\). Answer counting queries from the next bit of \(z\). Execute its actual raw reads and \(\Sigma_2\) queries on the raw table. Put the resulting advice and the counting-query descriptions in a prefix dictionary. Two simulations with the same counting-reply prefix coincide up to the next counting query, by determinism and the fact that both see the same table for all the other replies. Thus at each visited prefix there is only one next query to store. If a simulation ends, store its terminal advice there.

The new common setup has only \(\Sigma_2\) calls and raw reads. If the original setup makes at most \(T\) such calls per simulation, the new count is at most \(LT\). Polynomial bounds can be enforced by truncating hypothetical runs that exceed the original time bound. Such truncation leaves every actual run intact. The decoder uses random access to this dictionary and recovers the actual counting branch by evaluating each next query. Then it runs the original decoder at that branch's terminal advice. The dictionary indices, query descriptions, per-branch advice and number of queries along the true branch have polynomial bounds in \(n\). The fixed-advice decoder still has polynomial sign degree by the same counting-query simulation.

## Explicit query budget

The [two-tree repair proof](ordered-adaptive-unrestricted.md) gives a polynomially precise version of the near-linear exponent. Let \(r\) be the raw read bound, \(\tau\) the logarithmic bound on the number of candidate witness conjunctions and \(d\) the fixed-advice sign-degree bound. All but \(\tau\) are polynomial in \(n\), and \(W\) is a polynomial with \(W\ge64(d+1)^2+16(n+1)\). The proof excludes a successful setup whenever, for all sufficiently large \(n\),
\[
 \tau+5n \ \le\ \frac{M}{2^{23}r^4W^2n}.
\tag{1}
\]
To check this, its number of variable blocks is \(K=\lfloor M/(32rW)\rfloor\), its variable row count is \(KM\), its live probability is \(1/(4r)\) and its row-loss allowance is \(H_0=\lfloor KM/(64r)\rfloor\). Thus \(H_0/[r(2r+1)]\ge M^2/(24576r^4W)\) for large \(n\). Its changed-block budget \(D\) is at most \(3\tau+18n\), from the two depth choices and \(J\le4M^4\). Union over specialized assignments of at most \(D\) blocks costs a base-two logarithm at most
\[
 \tau+\log_2(D+1)+D\bigl(\log_2 K+\lceil2MW\rceil\log_2(4M^3+1)\bigr)
 \ \le\ 100(\tau+5n)MWn .
\]
Condition (1) makes this less than half the row exponent and also gives \(D\le K/(64r)\), so the simultaneous row restriction and the hard block both survive.

With existential witness length \(s\), a setup of \(T'\) queries has \(\tau\le(s+1)T'+\lceil\log_2(T'+1)\rceil\). In the flattened simulation \(T'=LT\), with \(T,s,r,W\) polynomial in \(n\). If \(L\le M/n^c\) for a sufficiently large fixed \(c\), condition (1) holds. Hence \(L>2^{n-O(\log n)}\). If at most \(b\) shared counting replies are ever used, the number of their unpadded strings is less than \(2^{b+1}\), giving the stated \(b\ge n-O(\log n)\).

The bound concerns shared counting information. Counting queries after common preparation may be adaptive and depend on the requested block. The proof uses the finite path bounds checked in the unrestricted result. The speculation and query-budget calculations are written proofs.
