# A conditional obstruction to sparse Boolean moment repair

Let \(k\) be the number of input bits, \(N=2^k\), \(t=\lceil\log_2 k\rceil\), \(\beta=2^{-\lceil k/8\rceil}\), and \(\epsilon=2^{-\lceil k/4\rceil}\). On a Boolean zero set \(Z\), let \(A_Z\) have the columns \((x^S)_{|S|\le t}\) for \(x\in Z\). The exact question specifies a Boolean baseline \(b_0\) and a target \(b\) in both \(A_Z\{0,1\}^Z\) and \(A_Z[\beta,1-\beta]^Z\), with \(b-A_Zb_0\in\epsilon\beta A_Z[-1,1]^Z\). It asks for a repair using at most \(N/4096\) flips. A signed flip at \(x\) must have sign \(1-2b_0(x)\). [Desk question](https://opengoat.com/c/pnp/t/cd089eb69ce844671873c936f99568610e06f3170a34cbf37228372bd26fc16a.json).

## Fractional directions available under the exact hypotheses

Writing \(b=A_Zw\) with \(w\in[\beta,1-\beta]^Z\) and the displacement as \(A_Z e\) with \(\|e\|_\infty\le\epsilon\beta\), the baseline profile is represented by \(w-e\). This witness has pointwise slack \((1-\epsilon)\beta\). For every score vector \(p\) in the real row space of \(A_Z\), put \(\sigma_x=1-2b_0(x)\). Then

\[
\sum_x \max(0,\sigma_xp_x)\ge(1-\epsilon)\beta\sum_x |p_x|.
\]

The same bound holds with the opposite score. To see this, write \(\max(0,\sigma_xp_x)=\max(0,p_x)-b_0(x)p_x\). In the sum, replace \(b_0\) by \(w-e\) using equality of moments, and apply the witness's pointwise slack. Lean checks the inequality for any equal-score fractional witness in `MomentRepair.flip_capacity_of_interior_witness`. The half-kernel construction below can have a midpoint baseline, so these two-sided directional capacities still allow the integer obstruction.

## Reduction to a rank-one integer kernel

Split the inputs into \(r\) base bits and \(\ell=k-r\) free bits. Let \(Z_0\subseteq\{0,1\}^r\) be the zero set of a nonzero multilinear polynomial of degree at most \(t\). Suppose the degree-\(t\) moment matrix on \(Z_0\) has integer kernel \(\mathbb Zg\), where \(g\ne0\) is primitive. Take \(Z=Z_0\times\{0,1\}^\ell\) and \(B=2^\ell\). The same polynomial defines \(Z\) because it ignores the free bits.

Let \(K\) be a power of two. Suppose the free cube is partitioned into equal parts of size \(K\) such that every part is uniform on every set of at most \(t\) bits. Also suppose \(B/K\) is even and

\[
 \|g\|_\infty+2K\le B,\qquad
 K/B\le\min(\epsilon\beta,1/2-\beta).
\]

Then one can realize all the Desk hypotheses while forcing every repair to flip at least

\[
\frac12\|g\|_1-K|Z_0|
\]

addresses. In particular, a sequence of these base zero sets for unbounded \(k\) with this bound strictly above \(2^{k-12}\) would refute the proposed repair bound.

On each free fiber, let \(b_0\) be one on exactly half the parts. Write \(u_x=K\lfloor g_x/(2K)\rfloor\). Choose the target Boolean table \(b_1\) to be one on exactly \(B/(2K)+u_x/K\) parts of the fiber above \(x\). These are valid counts by the capacity inequality. For disjoint base and free monomials \(x^S y^T\) with \(|S|+|T|\le t\), the difference of moments is \(2^{-|T|}\sum_{x\in Z_0}u_x x^S\).

Put \(e_x=u_x-g_x/2\), so \(|e_x|\le K\). The table \(e_x/B\), constant in the free bits, has exactly the same difference of moments because \(g\) belongs to the base kernel. This proves the gauge bound. The table \(1/2+e_x/B\) gives the target's fractional witness and lies in \([\beta,1-\beta]^Z\). The Boolean witness is \(b_1\). These assertions use the separate constraints for the gauge, the interior witness, and Boolean reachability.

For any Boolean table with the target moments, let \(v_x\) be its change in number of ones in the fiber over \(x\). The rows with \(T=\varnothing\) give \(A_{Z_0}v=A_{Z_0}u\), so \(v=u+zg\) for an integer \(z\). For each \(x\),

\[
|g_x|\le |(2z+1)g_x|\le 2|v_x|+2K.
\]

Summing and using the fact that a fiber requires at least \(|v_x|\) flips gives the lower bound. Lean checks this last integer and Boolean counting argument in `MomentRepair.rounded_half_lattice_lower_bound` and `MomentRepair.boolean_repair_lower_bound`. The construction of the profile and the estimates below are textual.

For \(r=O(\log k)\), parts of size \(K=2^{O(\log^2 k)}\) exist. Choose a random linear map \(G:\mathbb F_2^j\to\mathbb F_2^\ell\) where \(2^j\) is at least four times the number of nonzero free-bit frequencies of weight at most \(t\). Each such frequency restricts to zero with probability \(2^{-j}\), and the probability that \(G\) is noninjective is at most \((2^j-1)2^{-\ell}\) by a union bound over nonzero input vectors. Thus some injective \(G\) avoids all the low-order frequencies. The cosets of its image are the desired parts, by character orthogonality. Their size is subexponential in \(k\), while \(B=2^{k-O(\log k)}\). Thus the gauge and fractional slack inequalities follow for large \(k\) once the near-capacity base kernel vector is supplied.

## Necessary dimensions for this construction

To exceed the requested cap, the capacity condition and the lower bound require \(|Z_0|>2^{r-11}\) and \(\|g\|_\infty>B/2048\). Rank one gives \(|Z_0|-1\le\sum_{j\le t}\binom rj\). Hence the binomial lower tail at \(t\) is at least a fixed positive constant for growing \(r\). Hoeffding's inequality gives \(r\le2t+O(\sqrt t)\).

Extend \(g\) by zero to the full base cube. By orthogonality, its Walsh expansion has no frequencies of weight at most \(t\). Multiplying by the full parity puts it in the degree-\(s\) Walsh space, where \(s=r-t-1\), and preserves its zeros and absolute values. The subspace of degree-\(s\) functions vanishing on the complement of \(Z_0\) is therefore one-dimensional. Let \(D=\sum_{j\le s}\binom rj\). Choose \(D-1\) independent complement evaluation rows. The alternating maximal minors give a nonzero integer coefficient vector for a function in that subspace. Each cofactor has absolute value at most \((D-1)^{(D-1)/2}\) by Hadamard's bound. Evaluating on the cube sums at most \(D\) cofactors, so primitivity gives \(\|g\|_\infty\le D^{(D+1)/2}\). When \(D=1\), the same bound follows from the single Walsh character.

The near-capacity requirement then forces \(D\log_2 D=\Omega(k)\). In the range \(r/t<2\), the binomial entropy bound gives \(\log_2 D\le rH_2(s/r)\). As \(t=\lceil\log_2 k\rceil\), this implies

\[
r\ge (\alpha-o(1))t,\qquad
\alpha\log_2\alpha-(\alpha-1)\log_2(\alpha-1)=1,
\qquad \alpha\approx1.2938153733.
\]

Thus base constructions within \(o(t)\) of degree \(t\) cannot generate the necessary magnitudes. Large coefficients of an unrestricted integer circuit also leave two separate requirements. Its Boolean support must be a degree-\(t\) zero set, and its \(\ell_1\) mass must remain a constant fraction of \(B2^r\). Results on simple Boolean trades control \(\{0,\pm1\}\)-valued moves and therefore do not supply the needed nearly full-capacity primitive coefficients. [Ghorbani, Kamali, Khosrovshahi and Krotov, On the volumes and affine types of trades](https://arxiv.org/abs/1810.02296).

A related construction might use a product of categorical code tags. If all nonzero tag characters have degree strictly above \(t/3\) and at most \(t/2\), pair marginals appear in degree \(t\) while characters genuinely involving three tags lie above degree \(t\). The universality of slim three-way transportation fibers then supplies potentially relevant integer circuits. Turning that observation into a counterexample still requires a quantitative control of the support and fiber capacities. [De Loera and Onn, Markov Bases of Three-way Tables are Arbitrarily Complicated](https://www.math.ucdavis.edu/~deloera/RECENT_WORK/markov3wayhard.pdf).
