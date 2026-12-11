# Order-free products for quadratic decoders over F₃

Let \(T_t\) be a word of maps on the full \(d\)-bit state cube. The binary time \(t\) ranges over a contiguous interval. The decoder gives each output coordinate as an explicit polynomial of joint degree at most two over \(\mathbb F_3\) in the raw state and address bits, with Boolean values on legal inputs. Write \(W=2^d\), let \(n\) be the address bit count, and let \(N\) be the total bit length of the decoder and query. The full interval product table and its rank are deterministically computable in \(3^{8d}W\operatorname{poly}(N,n,d)\) bit time. Hence a polynomial physical width gives polynomial-time exact products without numerical monotonicity. The bound also applies to evaluation at a single raw start and to exact suffix-safe cuts with polynomial-time terminal taboo tests, whenever the graph is safe.

## Each output is determined by a bounded number of additive clock observations

Restrict first to a dyadic subcube of legal addresses, and cross it with the full state cube. Change raw and clock coordinates from bits to signs and change an output bit \(f\) into the sign \(P=1-2f\). The result is a quadratic unit. The [quadratic-unit dichotomy, Lemma 11](https://arxiv.org/html/2611.02385v1#S6.Thmlemma11) says that \(P\) depends on at most eight coordinates or has form \(\varepsilon(1+L^2)\) on the sign cube, with \(L\) affine and \(\varepsilon\) a sign.

These descriptions are computable from the explicit polynomial. Reduce squares using \(y_i^2=1\) and read the essential coordinates from the unique square-free coefficients. With at most eight, use the relevant clock coordinates directly. Otherwise in the classified form write \(L=\ell_0+\sum_i\ell_i y_i\) and let \(a_{ij}\) be the mixed coefficient in \(P\). The nonzero mixed-coefficient graph is complete on the support of \(L\). Choose any triangle \(i,j,k\) within it. Then
\[
a_{ij}a_{ik}a_{jk}=(2\varepsilon)^3\ell_i^2\ell_j^2\ell_k^2=-\varepsilon
\]
in \(\mathbb F_3\). Fix \(\ell_i=1\) by the irrelevant global sign of \(L\), then recover every other \(\ell_j\) from \(a_{ij}/(2\varepsilon)\). The singleton coefficient at \(i\) gives \(\ell_0\) by the same denominator. This is polynomial-time algebra on the explicit input.

For a modular affine form, split \(L\) into its affine clock part and its linear state part. The clock contribution is one \(\mathbb F_3\) observation. For a junta, at most eight observed raw clock signs suffice. Therefore the complete map at a clock address is determined by a vector of at most \(8d\) affine clock observations. In raw binary address coordinates it has form
\[
A(t)=a_0+\sum_{j=0}^{n-1} t_jv_j\in\mathbb F_3^k,\qquad k\le8d.
\]
For any observation vector evaluate the corresponding letter on all \(W\) raw states, by the coordinate descriptions. A vector giving a nonbinary value for a clock coordinate in a junta is unrealized, and can be assigned an arbitrary Boolean letter.

## Product in numerical clock order

For each \(a\in\mathbb F_3^k\), let \(M_0(a)\) be the table for the letter with observation \(a\). For \(j\ge0\), define \(M_j(a)\) as the product table over all values of the lower \(j\) raw clock bits, in numerical order, with high-bit contribution \(a\). Then
\[
M_{j+1}(a)=M_j(a+v_j)\circ M_j(a).
\]
The half with bit \(j\) zero comes first, and the other half adds exactly \(v_j\). This induction gives the exact product over the subcube at \(M_j(a_0)\). Compose the products for a dyadic decomposition of the interval in increasing address order. The tables cost \(O(W)\) time per composition, and there are at most \(n3^{8d}\) compositions per subcube. Each table entry at the endpoint is the actual image of its raw start, so deduplication gives the exact rank.

The literature supplies the local quadratic-unit dichotomy. Recovering the representation and compiling the ordered list of addresses into a product table use the explicit coefficient and address model above. This argument is independent of the [unbounded-width ordered result](ordered-odd-field-quadratic.md).
