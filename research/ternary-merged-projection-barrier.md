# Dense parity sums resist merged-block freezing

For every large enough \(n\) there are independent parity forms \(\lambda_1,\ldots,\lambda_n\) on \(\mathbb F_2^n\) with the following property. Let \(Q(x)=\sum_j\lambda_j(x)\bmod3\), where the Boolean values of the forms are treated as zero or one. Under every projection of the old bits to constants, new bits, or complements of new bits, with all \(d\ge C\log(n+2)\) new bits used, every test \([Q=a]\) has multilinear degree greater than \(d/4\) over \(\mathbb F_3\). The same lower bound holds for \(Q\). Here \(C\) is an absolute constant. Each equality test still has only \(O(n^2)\) sign characters before the projection. In particular the criterion from the [low-degree component theorem](arbitrary-residue-cut-lower.md) cannot in general be reached by making this residue, or its equality with the residue at an anchor, low degree on a large signed merged subcube.

## Random parity forms and short relations

Draw the \(n\) rows of a binary matrix independently and uniformly. Fix one permitted projection to \(d\) new bits. The linear part of the projection is injective because every new bit is used and the blocks of old coordinates are disjoint. Thus the \(n\) restricted frequency vectors \(v_1,\ldots,v_n\in\mathbb F_2^d\) are independent and uniform. Constants in the restricted parity forms affect only their signs, not the frequency vectors.

Call a relation short if it is a nonzero coefficient vector of weight at most four giving a zero sum of the \(v_j\). Put \(r=\lfloor n/16\rfloor\). The probability that the span of the short relations has dimension at least \(r\) is at most
\[
(n+1)^{4r} 2^{-dr}.
\]
Indeed such a span contains \(r\) independent short relations. There are at most \((n+1)^4\) candidates per relation and every fixed independent list holds with probability \(2^{-dr}\). For the latter claim, each coordinate of the rows is an independent uniform binary vector on \(n\) entries, and the \(r\) equations on it are independent. Outside this event choose a basis of the short-relation span consisting of short relations. The union of the supports of this basis has fewer than \(4r\) indices. At least \(3n/4\) indices therefore belong to the support of no short relation.

The probability that a Hamming ball of radius at most \(d/4\) contains at least \(n/2\) of the rows is at most
\[
2^{d+n}2^{-dn(1-H_2(1/4))/2},
\]
where \(H_2\) is binary entropy. This follows by counting subsets of at least \(n/2\) row indices and using the binomial bound for the size of each ball. On the complement of the two bad events, there exist two indices \(i,j\) in no short relation with \(|v_i+v_j|>d/4\). Also some index in no short relation has weight above \(d/4\), by using the ball around zero.

The bad probabilities for one projection sum to \(2^{-\Omega(nd)}\) if \(d\ge C\log(n+2)\) for a sufficiently large fixed \(C\). There are at most \((2(d+1))^n\) possible signed projections at that dimension. Sum over all \(d\) in the stated range and enlarge \(C\) if necessary. With probability tending to one the conclusions for row frequencies hold for all these projections. The original random binary matrix is invertible with probability greater than one quarter: its invertibility probability is \(\prod_{i=1}^n(1-2^{-i})\), and the product from \(i=2\) onward is at least \(1-\sum_{i=2}^n 2^{-i}>1/2\). Thus one choice satisfies both requirements.

## Reading degree from the Fourier coefficients

Write \(\chi_v(z)=(-1)^{v\cdot z}\) over \(\mathbb F_3\). On a projection the sum \(Q\) is a constant plus \(\sum_j \beta_j\chi_{v_j}\), where each \(\beta_j=\pm1/2\) is nonzero. An index in no short relation has a nonzero frequency distinct from all other rows, so a high-weight such row gives the claim for \(Q\). Choose the two distant indices \(i,j\) above. Since they do not belong to any short relation, \(v_i+v_j\) is neither zero, a single row frequency, nor the sum of any other unordered pair of distinct rows. The coefficient of this character in \((Q-a)^2\) is exactly \(2\beta_i\beta_j\ne0\), for every \(a\). The equality indicator is \(1-(Q-a)^2\). This proves the nonzero high-weight coefficient. The span of characters of weight at most \(D\) is exactly the space of multilinear polynomials of degree at most \(D\), by expanding \(\chi_v(z)=\prod_{i:v_i=1}(1-2z_i)\) and using the nonzero leading coefficients. Hence the claimed degree follows. The argument is about this projection method and does not prohibit other methods for lower bounds.
