# Deterministic selection under structure of the row family

A seed partitions columns into polynomially many ordered buckets. It is good if the first occupied bucket of every nonempty row has at most \(c\) marks. Use the priority family with its guarantee of a simultaneous good seed. The two promises below give a deterministic \(\mathsf{FP}^{\Sigma_2}\) seed selector while evaluating every raw table bit locally. Threshold packing exports the common seed through one shared graph over \(0002,1233\). A second shared graph over \(0013,1233\) uses the seed in the guarded replay. Each transition address has polynomially many bits, and its evaluator uses only the clock fields and local raw reads. Cap the seed search at the promised polynomial bounds and use a default seed if the search fails. Both graphs stay safe on every table. Correctness of the decoder uses the stated promise.

## Low rank of the failure matrix

Write \(B_{u,s}=1\) if seed \(s\) fails on row \(u\), with all data and witness fields included in \(u\). A fixed entry is computable in \(\mathsf P^{NP}\) relative to the raw table. Check whether a bucket is the first occupied one and contains \(c+1\) distinct marks. This uses ordinary relative NP queries for presence and the count threshold, with the allowed Boolean operations in deterministic postprocessing.

Suppose the matrix has polynomial rank \(r\) over \(\mathbb F_2\). Start with no chosen rows. Given \(d\) independent rows, the rank increases precisely if there exist another row and \(d+1\) seed columns at which the square minor of the resulting row list is nonsingular. A fixed candidate minor is testable in \(\mathsf P^{NP}\), including its determinant. Thus the existential test is in \(\Sigma_2\). Find a witnessing row by prefix search and append it. A negative answer certifies that the chosen rows span all rows. At most \(r\) successful searches are needed.

Any seed column zero on the basis is zero on every row. Conversely a good seed is zero on the basis. Testing all basis entries takes \(\mathsf P^{NP}\), so prefix search with existential tests in \(\Sigma_2\) finds a good seed. This is a search based on local membership of individual entries and a rank bound, without a supplied row basis or a supplied selector.

The rank promise can be strong for arbitrary raw tables. Across the matrix of all possible rows against all priority seeds, every seed has some bad row. If its rank were at most \(M\), a basis of at most \(M\) rows would have a common zero seed by the simultaneous sampling guarantee for \(M\) rows. This would also zero the whole matrix, a contradiction. Hence there are \(M\) independent rows, and some \(M\)-row table attains full rank.

## Hamming clusters of dense rows

Suppose rows of weight greater than \(c\) are covered by \(r=\operatorname{poly}\) Hamming balls of radius \(\tau=\operatorname{poly}\). Their centers need not be given. Greedily choose actual dense representative rows at pairwise distances greater than \(2\tau\). The extension query names a row, \(c+1\) marked columns, and \(2\tau+1\) differing columns against each earlier representative. Its verifier reads only those cells. There can be at most \(r\) chosen rows, since two such representatives cannot be in the same ball. When the search stops, every dense row lies within \(t=2\tau\) of some representative.

Choose even \(k\) with \(k^2>t\), large enough for the probability bound below, and set \(c=64k^2\) as in the priority family. Find a seed for which each representative has a dyadic priority prefix with a mark count in \([t+1,c-t]\). For a fixed seed and representative this predicate is in \(\mathsf P^{NP}\): there are polynomially many prefixes, and compare each prefix count with two polynomial thresholds by ordinary NP queries naming distinct marks. Thus prefix search for a seed uses \(\Sigma_2\) queries.

To see existence, for each representative of weight \(w>c\) choose the first dyadic prefix with mean \(\mu\ge16k^2\). Its mean is less than \(32k^2\). The centered-moment estimate under \(k\)-wise independence gives
\[
\Pr[\,|N-\mu|\ge\mu/2\,]\le k(4k^2/\mu)^{k/2}\le k2^{-k}.
\]
On success its count \(N\) lies in the required range, since \(N>8k^2\) and \(N<48k^2\). Choose \(k\) so that the union bound over the representatives is less than one. Changing at most \(t\) raw bits leaves at least one and at most \(c\) marks in the same prefix. The first occupied bucket lies within it and has size at most \(c\). All rows of weight at most \(c\) already satisfy the condition.

For instance, a family of dense rows formed by adding at most \(\tau\) marks to any of \(r\) common dense supports satisfies the promise and can have exponentially many distinct supports. The decoder reads the shared search result from the first graph and uses that seed in the guarded cut queries to the second.
