# Quadratic binary clocks avoiding consecutive zeroes

Let \(t\) be an \(m\)-bit binary clock, with index zero the least significant bit. Fix a homogeneous multilinear quadratic \(Q(t)\) over \(\mathbb F_2\). Among all polynomials \(Q(t)+\sum_j b_jt_j+c\), at most four produce a word with no consecutive \(00\) on the full cube in numerical order. They can be listed in deterministic polynomial time. If the polar matrix of \(Q\) has rank greater than two, none do.

More generally, given \(f(w,t)\) of degree at most two jointly in a candidate \(w\) and the clock \(t\), count exactly the \(w\)'s whose word has no adjacent \(00\) in a supplied binary interval of addresses. This takes deterministic polynomial time, even when the interval has exponential length. Complementing the output gives the same results for \(11\).

## The first mixed bit

Assume \(Q\ne0\), and let \(i\) be the least index appearing in a mixed monomial. For a carry at \(j<i\), the adjacent addresses are \((h,0,1^j)\) and \((h,1,0^j)\), with free high word \(h\). Their difference in output values is the constant \(\sum_{\ell\le j}b_\ell\). The lower value is nonconstant in \(h\), since the mixed part survives on free bits. Thus that difference must be one for every \(j<i\), which fixes the coefficients below \(i\).

At carry \(i\), write \(Q=t_i d(h)+Q_U(h)\) with \(d\ne0\) linear. Put \(p=\sum_{\ell\le i}b_\ell\) and \(B=\sum_{\ell<i}b_\ell\). The difference is \(d(h)+p\), so avoiding \(00\) requires
\[
 Q_U(h)+b_U\cdot h+c+B=1
 \qquad\text{whenever }d(h)=p.
\]
Each choice of \(p\) fixes \(b_i\). On its hyperplane, the quadratic part must restrict to an affine function. When it does, the linear part of the correction \(b_U\cdot h\) is determined modulo the span of \(d\). Thus there are at most two choices of \(b_U\), each determining \(c\), and four choices in total. Parametrizing the hyperplane by solving one coordinate makes both the test and the enumeration polynomial-time.

The polar form \(B_U\) of \(Q_U\) vanishes on pairs of vectors in \(\ker d\). For any \(v\) with \(d(v)=1\), put \(e(h)=B_U(v,h)\) and decompose \(h\) into its kernel part and its multiple of \(v\). This gives
\[
 B_U(h,h')=d(h)e(h')+d(h')e(h).
\]
For the full polar form of \(Q\), replace \(e\) by the functional \(t_i+e\). Its image is contained in the span of two covectors, so its rank is at most two.


There is a sharper classification if \(i>0\). In each block of \(2^i\) addresses the first condition makes the low part alternate, so the word is \(t_0+g(h')\), where \(h'\) is the word from bit \(i\) upwards. At a block boundary, \(00\) occurs exactly when \(g\) decreases. Thus \(g\) is numerically nondecreasing. A monotone Boolean quadratic depends only on the top two bits, by the breakpoint argument below. As \(Q\ne0\), this forces \(Q=t_{m-2}t_{m-1}\). The two admissible choices of \(g\) are then AND and OR of those two high bits.

Check the at most four possibilities on all carry classes. In each class the output difference is affine in the high word, and the lower value must be identically one on the affine solution set where that difference vanishes. Gaussian elimination and coefficient extraction handle this test in polynomial time.

For \(Q=0\) and \(b\ne0\), let \(h\) be the highest active bit. At every carry \(j<h\), the lower value is nonconstant, so again the sums through \(j\) must be one. If \(h=0\), either constant gives an alternating word. For \(h>0\), the lower coefficients are \(b_0=1,b_1=\cdots=b_{h-1}=0\). At carry \(h\) both endpoints have value \(c+1\), so \(c=0\). If \(h<m-1\), carry \(h+1\) then gives \(00\). The only remaining possibility with \(h>0\) uses \(h=m-1\). The sole constant word for \(m\ge1\) is all ones. For \(m=0\) both constants work.

## Count on a binary interval

Write \(f(w,t)=Q(t)+\sum_j b_j(w)t_j+c(w)\). The coefficients \(b_j\) are affine in \(w\) and \(c\) is quadratic. Intervals of length zero or one accept every candidate. For length \(N\ge2\), put \(\ell=\lceil\log_2 N\rceil\). The interval touches at most two blocks aligned at size \(2^\ell\), and it contains an aligned subblock of size \(2^r\) for some \(r\ge\max(0,\ell-2)\). For \(\ell\ge2\) the latter follows because the interval has length greater than twice \(2^{\ell-2}\). Fix such a subblock independently of \(w\).

On the subblock the homogeneous quadratic in the \(r\) low bits is fixed. The full-cube bound lists at most four vectors of affine coefficients on that subblock. Restricting the higher bits to constants adds a known offset to the low coefficients, so this gives at most four possibilities for \(b_0(w),\ldots,b_{r-1}(w)\). There are at most two more coefficient bits among the lowest \(\ell\) bits. Thus at most sixteen vectors of low coefficients need be tested.

Inside each touched \(2^\ell\)-block, its fixed high prefix contributes a known linear correction in the low bits and an offset \(c_{\mathrm{block}}(w)\) of degree at most two. For a given low coefficient vector there are at most four combinations of these offsets. Each combination determines the entire interval word. Test it by the carry test on a disjoint aligned cover within each touched block, followed by evaluating the adjacent pair crossing each cover boundary. The number of such blocks is polynomial in the clock length, and the carry check does not enumerate any block.

Each surviving combination requires an affine system in \(w\) for the low coefficients and at most two quadratic equations for the offsets. Count its solutions with Gaussian elimination and quadratic character sums. Distinct combinations give disjoint candidate sets, so their exact counts add. [Quadratic character-sum elimination](quadratic-block-elimination.md)


## Any fixed constraint on adjacent binary pairs

The same interval algorithm counts candidates subject to an arbitrary allowed set of adjacent binary pairs. If \(00\) or \(11\) is forbidden, apply the corresponding bound to the contained subblock. If neither is forbidden but either \(01\) or \(10\) is forbidden, the subblock word must be numerically nonincreasing or nondecreasing. A monotone Boolean word of degree at most two depends only on the top two bits. Indeed a nonzero input-bit difference has support at least \(2^{m-2}\), while the sole possible output breakpoint crosses at most \(2^j\) pairs differing in bit \(j\). Thus \(j\ge m-2\). This leaves at most five monotone words (or fewer on a shorter clock) for each fixed direction. If no pair is forbidden all candidates qualify.

For each enumerated word on the containing blocks, an individual forbidden pair \((a,b)\) is detected by restricting a carry class to output difference \(a+b\) and asking whether its first value can equal \(a\). The first restriction is affine and the second is a single quadratic. Carry checks plus explicit boundary pairs verify every adjacency. This gives the same polynomial-time counting conclusion with at most twenty low-coefficient vectors and four offset choices.

Lean proves that affine agreements on a hyperplane determine coefficients modulo its defining form and that the polar form decomposes as above. The carry and interval algorithms are proved in text. The result classifies this particular binary pattern test. It leaves general ordered products and multicolor correlated pattern tests open. [Lean](QuadraticCarryHyperplane.lean) · [Axiom audit](quadratic-carry-hyperplane-audit.log)

A finite replay exhausts all homogeneous quadratic parts and affine perturbations through four clock bits. [Replay](check-quadratic-clocks.py) · [Output](quadratic-clock-replay.log)
