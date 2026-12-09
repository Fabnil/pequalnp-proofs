# Constant-depth cuts at bounded rank defect, with growing width

Let a word of length \(T\) consist of total nondecreasing maps on the \(m\)-element chain, given by table bits \(E_{i,a,b}=[f_i(a)=b]\). If the whole product has rank at least \(m-d\), for \(0\le d<m\), its trajectory is computable by a circuit of depth \(O(d+1)\) and size polynomial in \(T,m,d+1\) with an absolute exponent. It uses unbounded fan-in AND and OR, NOT, and constants. A polynomial-time compiler given \((m,T,d)\) builds this circuit on the explicit table, even when width and alphabet size grow.

Compute each letter's identity bit by conjoining all diagonal entries. For each nonidentity letter choose its least absent output \(b\) by computing the absent-output mask. An order-preserving bijection of a finite chain is the identity, so an absent output exists. The increasing embedding \(e_b\) of the \((m-1)\)-chain omitting \(b\) is a constant table for each candidate \(b\). First, last and preceding nonidentity indices are selected by conjunctions testing the endpoints and the identities in the intervening interval.

Place identities at the old identity positions and the first nonidentity position. At every other nonidentity position \(i\), with nonidentity predecessor \(j\), the reduced letter is \(e_{b_i}^{-1}f_i e_{b_j}\). Each reduced entry \((x,y)\) is the OR over \(j<i\) and candidate omitted states \(b,c\) of the predecessor and omitted-state indicators conjoined with \(E_{i,e_b(x),e_c(y)}\). Include the identity case when \(x=y\). This is a constant-depth polynomial-size circuit producing the smaller table, and the inverse embeddings are used only in their domains.

Apply the first original nonidentity letter to the initial state and encode its output using the associated omitted state. The reduced word tracks each original state using the embedding of the most recent nonidentity letter. Decode using the last such letter. Both conversions are ORs of conjunctions over the table and candidate first/last indices. If there is no nonidentity letter, return the original input state. In the nonidentity case the reduced product image contains an encoding of the full original product image, so its rank is at least \(m-d\). In the all-identity case the reduced product is itself an identity. This is the finite state-removal map used for the succinct oracle bounds. [Rank reduction](ordered-rank-upper.md#removing-one-state)

Recursing \(d\) times decreases the defect by one per step. The final product has full rank and all its letters are identities. Share each reduced table and compose the conversions. Each step adds constant depth and polynomial size, for example \(O((T+1)^3(m+1)^5)\) wires by direct enumeration. Both one-hot and binary state codes can be handled in constant depth with polynomial resources.

## A raw modular separation for coherent cuts

Every suffix product \(F_{i,T}\) has rank at least the full product rank. For a safe graph with allowed starts and forbidden terminal mask \(B\), use the canonical coherent label \([F_{i,T}(a)\notin B]\) at state \(a\), layer \(i\). It accepts the starts by safety, rejects the taboo, and propagates because a transition preserves the terminal value. If \(B\) is an up-set these labels are down-sets. Evaluate all \(T+1\) suffixes in parallel and multiplex by the binary layer address. This preserves the depth bound and polynomial size.

Suppose now that the graph varies with arbitrary \(N\) independent raw input bits and is safe with defect at most a fixed \(d\) on every raw input. Fix the endpoint masks. Each table bit may be specified by an arbitrary depth-\(a\) decision tree in the raw input. Substitute accepting-leaf formulas of size \(O((a+1)2^a)\), giving a depth-\(O(d+1)\) circuit of size \(\operatorname{poly}(T,m,d+1) O((a+1)2^a)\) in the raw bits. The trees may be nonuniform and independently chosen.

Fix a prime \(p\). If a predetermined probe of every coherent cut reports the nonzero modular weight modulo \(p\), the canonical cut reports it too. The fixed-depth lower bound for \(\mathrm{MOD}_p\) implies that at fixed \(d,p\) there are positive constants \(c,\eta\) such that

\[
\log(T+2)+\log(m+2)+a\ge cN^\eta.
\]

One can use the lower bound with any fixed prime-modulus gate different from \(p\), since the cut circuit constructed here has no such gates. The bound also holds for the complement of the probe. In particular polynomial horizon and width do not suffice with logarithmic local locality and bounded defect, even for arbitrary order-preserving letters. [Smolensky](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf)

With \(p\) cyclic states, apply a rotation by one at each positive flag and follow by the inverse-reverse word. This uses \(T=2N\), full rank and one raw read per letter. Start at zero and forbid the nonzero states. At the midpoint every cut accepts exactly the reached residue, as the suffix from every other state ends at a forbidden state. The complement of its zero-state label is the nonzero modular predicate. For \(N=2^q\) there are \(q+O(1)\) address bits. The ordered lower bound concerns this raw model on independent flags. In the two- or three-affine promise, the flags need not be independent, so the argument does not furnish that promised lower bound.
