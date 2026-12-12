# Full cuts from succinct rank-loss advice

Let \(0,\ldots,N\) be a chain with a binary horizon \(T\), polynomial-time evaluators of nondecreasing nonexpansive letters \(f_j\) and of start membership, and a supplied full-product defect bound \(H\). Suppose \(N\ge2H\), and suppose \(H\) is polynomial in the succinct description length. Every safe graph then has a canonical reachable cut with an exact \(0/1\) GapP evaluator given \(O(H(\log(N+1)+\log(T+1)))\) bits of graph advice. The advice itself is computable in \(\mathsf{FP}^{\mathsf C_{=}\mathsf P}\) on the promise. The statement concerns every indexed vertex, including boundary states and vertices whose labels are not forced. The related [sparse expansion](interior-polynomial-loss-spp.md) needs no advice for its interior probe or terminal-threshold promises.

## What to record

Put \(P_t=f_t\circ\cdots\circ f_1\). An interval image of a nonexpansive map \(P\) is compressed by \(P(0)\) and the list of indices \(v\) at which \(P(v+1)=P(v)\). Its value at \(x\) is \(P(0)+x\) minus the number of listed indices below \(x\). Once a prefix loses an edge, no later prefix restores it. Thus the advice can record each of its at most \(H\) lost edges just once with the time of its first loss. At each time \(u\) when the rank changes, record \(P_u(0)\) as well. This recovers the entire prefix map at the last loss up to any query time \(t\).

Fix \(z\in[H,N-H]\). Every subword has defect at most \(H\), and every prefix image contains this core. On a rank-stable interval after the last loss time \(u\), each letter acts by translation on the current image, with displacement \(c_j=f_j(z)-z\). Thus \(P_t(x)=P_u(x)+S\) where \(S=\sum_{u<j\le t}c_j\). For **every** contiguous interval, even if it includes losses, \(|S|\le H\). Indeed follow the range endpoints of that subword from the full chain. Since \(f_j(v)-v\) is nonincreasing and \(z\) lies between both endpoints, their successive displacements bound \(c_j\) above and below. Telescoping places their sum between the final upper endpoint minus \(N\), and the final lower endpoint.

## Exact cut evaluation

The signed interval sum \(S\) is GapP. For its bounded integer range, the [binomial delta calculation](interior-polynomial-loss-spp.md#exact-bounded-gap-tests) gives exact GapP indicators for every value \(s\in[-H,H]\), using a polynomial bound on \(H\). For any fixed \(s\), determine if the output vertex \(y\) has an allowed start preimage under \(P_u+s\). There are at most \(2H+1\) possible starts to check, namely \(x\in[y-H,y+H]\) on the chain. On the promised value \(s=S\), this list is sufficient since the actual prefix displaces every state by at most \(H\). The membership computation given a proposed \(s\), query and advice is deterministic polynomial time. Multiply its 0/1 answer by the exact indicator for \(S=s\) and sum over the possible \(s\). On the promise the resulting gap is exactly the reachable label, which is a coherent cut by safety.

This is an exact gap representation on the promised graph and valid advice. There is no assertion that the same gap is Boolean on malformed descriptions or incorrect advice.

## Recovering the advice

Maintain the compressed prefix map at the last rank loss time \(u\) and its image \([a,b]\). For each candidate next index \(j>u\), use the signed anchor sum \(S_j=\sum_{u<k<j}c_k\) to test a drop in the hypothetical image:
\[
 f_j(b+S_j)-f_j(a+S_j)<b-a.
\]
If the hypothetical endpoints fall outside the chain, set the test to zero. The first actual subsequent loss, if there is one, is exactly the first index passing this test. Until then all intervening letters translate the image, so the hypothetical endpoints agree with the true endpoints, including just before that first loss. If there is no further loss then all tests are zero.

At a fixed candidate this passing bit has an exact GapP representation by the bounded-sum delta test. Sum over the binary addresses of an interval to count its passing tests, and ask the \(\mathsf C_{=}\mathsf P\) zero question. Binary search finds the first hit or proves there is none. Once a hit \(j\) is found, recover \(S_j\) by polynomially many exact equality tests. The next prefix map can be evaluated as \(x\mapsto f_j(P_u(x)+S_j)\). Its displacement is integer and nonincreasing. Binary search for the first occurrence at or below each level between the two endpoint displacements lists every drop by one and hence every flat edge. Compare with the old list to obtain the newly lost edges, and record the new value at zero. There are at most \(H\) batches and \(H\) levels in any search. This constructs the advice with polynomially many zero-test queries and polynomial additional work. [Fenner, Fortnow and Kurtz, Closure Properties 3–6](https://www.cse.sc.edu/~fenner/papers/gaps.pdf)
