# Sharp budget for one exact comparison with mixed adaptive reads

For an m by m Boolean table, a single integer comparison

    C + sum_{j=1}^T t_j(X) > 0

must hold exactly when every row of X is nonzero. Each t_j has values in {-1,0,1} and is a deterministic decision tree with at most d raw bit queries, potentially adaptive and spread over arbitrary rows. There are absolute constants A,c>0 such that for all sufficiently large m,

    A sqrt(m log m) <= d <= m  ==>  log T >= c (m/d) log m.

The upper bound of this order follows already from row-local terms in erasure-sampling-clocks.md. The theorem concerns one exact sign comparison. It makes no assumption about coefficient sparsity beyond the term list, about the indexing of the terms, or about the computation allowed between queries. It leaves covers by sound comparisons open.

## Analytic witness and exact hypergeometric channel

Write B=m, p=d/B, and L=log m. We first treat p<=1/256. Let

    s=p/16,  a=1-s,  h=sqrt(1-a²),  eta=L/(mp),  beta=eta/h,
    G(v)=exp(log(beta) (1+v)/(1-v)),  F(u)=h G(a u),
    K=ceil(64 L/p²).

For all sufficiently large m the assumed lower bound on d gives 0<beta<1 and log(1/beta)>=L/5. Indeed, h>=sqrt(p)/4 and eta/h<=4L/(mp^(3/2)); the last bound is O((L/m)^(1/4)). Also K<=B if A is large enough. Write G(v)=sum_{w>=0} b_w v^w and let mu_w=h a^w b_w for w<=K, zero otherwise. The coefficients are real, mu_0=eta, and sum_w |mu_w|<=1. For the last fact, Re((1+v)/(1-v))>0 in the unit disk, so |G|<=1 there. Parseval on radii increasing to one gives sum_w |b_w|²<=1, and the Cauchy–Schwarz inequality with sum_w a^(2w)=1/(1-a²) completes the bound.

When a row has w ones and a d-subset of its coordinates is sampled uniformly, let J be the number of ones seen. Let H(z)=sum_w mu_w E[z^J|w]. Its coefficients describe the signed observed-count law exactly:

    H(z) = [t^d] (1+t)^B F_K((1+tz)/(1+t)) / binom(B,d),

where F_K is the degree-K truncation of F. This holds by taking the t^d coefficient in (1+tz)^w(1+t)^(B-w) for each w. We show that

    eps := sum_j |[z^j]H| <= C_0 exp(-L/(15p))                (1)

for an absolute C_0. Use |z|<=R=1+1/128 and t=t0 exp(i theta), with t0=p/(1-p); the coefficient extraction is valid because K<=B. Write q(theta)=t/(1+t) and u(theta)=1+q(theta)(z-1). Cauchy's formula bounds |H(z)| by the average over theta in [-pi,pi] of

    A_B * |(1+t)/(1+t0)|^B * |F_K(u(theta))|,

where A_B=(1+t0)^B/(t0^d binom(B,d)). By Stirling's bounds, A_B=1/Pr[Bin(B,p)=d]<=C_1 sqrt(d). Throughout the circle,

    |(1+t)/(1+t0)|^B
      = (1-4p(1-p) sin²(theta/2))^(B/2)
      <= exp(-d theta²/pi²),

using sin(|theta|/2)>=|theta|/pi.

On the central arc |theta|<=1/512, we have |q(theta)-p|<=1.5p |theta| from the identity for q(theta)-p and the lower bound |1+t|>= (1-2p)/(1-p). Thus |u(theta)-u(0)|<=4p |theta|<=p/128. The point v=a u(theta) lies in the disk with real center a(1-p) and radius a p R + p/128, whose left endpoint is >=1-3p and whose right endpoint is <=1-p/32. Its center is positive. The image disk under (1+v)/(1-v) has real center and left endpoint at the image of the old left endpoint. Therefore its real part is >=1/(3p), and |F(u(theta))|<=exp(-L/(15p)). By the same coefficient H² bound as above, the omitted tail satisfies

    |F(u(theta))-F_K(u(theta))|
      <= h |v|^(K+1)/sqrt(1-|v|²)
      <= 2 exp(-p(K+1)/32)
      <= 2 exp(-2L/p).

Consequently the bound on the central arc is at most 3 exp(-L/(15p)) times the Gaussian factor.

Off the central arc, |u(theta)|<=1+5p follows from |q(theta)|<=p/(1-2p). Hence |F_K(u(theta))|<=exp(5pK) by sum_w |mu_w|<=1. Splitting the Gaussian gives an upper bound by exp(-d theta²/(2 pi²)) times exp(5pK-c_2 d) for c_2=(1/512)²/(2 pi²). Choose A sufficiently large so 5pK-c_2 d<=-L/p, using d>=A² L/p. The integral of each Gaussian over its arc is at most C_2/sqrt(d), cancelling the prefactor A_B. Thus max_{|z|<=R}|H(z)|<=C_3 exp(-L/(15p)). Cauchy's coefficient estimate followed by the geometric series with constant R/(R-1) proves (1).

## From a signed witness to two product laws

Let M_+ and M_- be the positive and negative masses of the weight measure mu. We have M_+>=eta, |M_+-M_-|=|H(1)|<=eps, and eps<eta for large m, so both masses are positive. Form a row law Q by normalizing the positive part and a row law P by normalizing the negative part, in both cases choosing a uniform word conditionally on its weight. P gives no mass to the zero row. Q gives mass eta/M_+>=eta to the zero row. The total absolute difference of their observed-count laws is at most

    (eps+|M_+-M_-|)/M_+ <= 2 eps/eta.

For any deterministic depth-d row query tree this also bounds its difference of expectations when the output has magnitude <=1. Prune repeated queries and pad to d distinct coordinates. Conditional on the past answers, the next unseen bit has the distribution of the next draw without replacement from the row population. Conditional on the final count J of successes, the whole padded string is uniform over binary strings with count J under both laws. Thus the term expectation is a common bounded function of J averaged under each law.

The same difference bound applies when the tree makes queries across multiple rows but all rows except one are fixed. To compare a mixed term under P^m and Q^m, replace the row laws one at a time and condition on the other rows for each replacement. The expectation gap is at most 2m eps/eta for each such term, by a telescoping sum.

## Contradiction for a small exact score

Round the public constant C up to an integer if necessary. Since rounding a real number up gives a positive integer precisely when the original number is positive, the strict comparison with an integer sum is preserved. Under P^m, all rows are nonempty, so the score is at least one. Existence of a table rejected by the comparison implies C<=T. On every Q^m table with an empty row the score is nonpositive, and on the rest it is at most 2T. Therefore

    1 <= E_{P^m}[score]
      <= E_{Q^m}[score] + 2 m T eps/eta
      <= 2T exp(-m eta) + 2 m T eps/eta.

If log T <= L/(120p), the right-hand side tends to zero uniformly in the prescribed range: m eta=L/p, 1/eta<=m, p<=1/256, and (1) suppresses the second term. This proves the bound for small p.

For p>=1/256, evaluating all the decision trees sequentially gives a deterministic decision algorithm with at most Td reads. The no-empty-row predicate has deterministic query complexity m². An adversary answers zero on each row until it reads the last distinct cell of that row, and answers one there. Until all rows are completed, the transcript has both an extension with no empty row and an extension with an empty row. So Td>=m² and T>=m. This implies the claimed lower bound in the remaining range.

## Threshold-degree floor and separation from covers

An exact comparison requires d>=floor(sqrt(m)/2) regardless of the term budget. This is the Minsky–Papert threshold-degree argument on a restriction to k=floor(sqrt(m)/2) rows and width 4k², fixing all remaining rows nonempty and other columns in the free rows to zero. Expanding an adaptive read tree into leaf indicators gives a multilinear polynomial of degree at most d. Move the integer score by -1/2 so its signs are strict. Average it over each free row at a fixed weight w_i; a monomial's average is a product of falling-factorial ratios, so the resulting polynomial Q(w_1,...,w_k) has total degree at most d. Substitute w_i=(t-2(i-1))². For integer t=0,...,2k-1 all weights are legal, a row is empty exactly at even t, and the univariate polynomial alternates strictly in sign. It has at least 2k-1 distinct roots between these integers and degree at most 2d, proving the bound. [Bun and Thaler, Theorem 5.6](https://par.nsf.gov/servlets/purl/10417632#page=45)

The companion [modular hash cover](modular-hash-clocks.md) works with d=O(log m), where a single comparison is impossible by this floor. At d=m^beta for fixed 1/2<beta<1, a single exact comparison requires log T=Omega(m^(1-beta) log m), while the modular cover and the clock it compiles into have log horizon O(log² m). For fixed small read fraction d/m=delta, the one-comparison exponent is Omega(1/delta), while the modular cover obtains O(log(1/delta)). The two bounds concern the same raw input and read cap.

## Literature and scope

The function G is the population-recovery witness of Polyanskiy, Suresh and Wu, *Sample Complexity of Population Recovery*, COLT 2017, Proposition 9. The square-summable normalization keeps its atom at weight zero large relative to the damping parameter. This is needed to make the product law's exceptional all-nonempty event small enough uniformly at d close to sqrt(m log m). Their application uses independent erasure. The exact hypergeometric transform here matches fixed read count, and the hybrid transfers it to adaptive terms that read across different rows. https://proceedings.mlr.press/v65/polyanskiy17a/polyanskiy17a.pdf

This result is proved in text. Exactness is used to assert score>=1 everywhere under P^m. For a sound partial comparison the acceptance probability can be high even if its average score is negative, so the product-law argument does not bound sound covers.
