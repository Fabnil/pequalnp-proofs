# Sharp product rank for slices of one modular channel


Take \(t=2^a\), \(a\ge2\), prefix values \(u\in\{0,1\}^a\) selecting \(t\) disjoint blocks of \(\ell\) bit pairs. Let \(T_i\) be the parity inner-product sign on block \(i\), and define the single ternary preactivation
\[
 Q(u,x'',y)=\sum_{i=1}^{t}[u=i](1+T_i(x'',y)).
\]
The ternary equality sign \((-1)^{[Q=0]}\) at prefix \(i\) is \(T_i\). Over \(\mathbb F_3\) the prefix indicators use at most \(t\) Walsh characters each, and each block sign uses at most \(4^\ell\) characters. Expanding \(Q\) therefore uses \(O(t^2 4^\ell)\) parity bottom gates, including a constant. All factors come from a single genuine MOD₆ channel.

Each \(T_i\) has rank \(2^\ell\) over \(\mathbb F_3\) since its Walsh matrix on block \(i\) is invertible and the other variables duplicate rows and columns. The product over all prefixes is the full Walsh sign on \(t\ell\) pairs and has rank \(2^{t\ell}\), exactly the bound from multiplying the ranks. For example \(t\) of order \(n/\log n\) and \(\ell\) of order \(\log n\) give polynomial gate count and product rank exponential in \(n\). A binary channel consisting of parity of all raw bits also cancels over those \(t\) prefixes, and admits order-three normals spanning every raw coordinate. This construction evaluates a parity-based function. It bounds attempts to strengthen the product-rank step using only shared modular implementability of the factors and cancellation of the binary channel.
