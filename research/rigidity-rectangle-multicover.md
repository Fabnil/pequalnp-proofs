# Integral rectangle counts at the exact rigidity threshold

Let \(r\ge 4\), \(n\ge8r\), and \(t\ge1\). Use the nested-floor threshold from the synthesis card,
\[
D=\left\lfloor \frac{n}{2}\min\left\{\left\lfloor\frac{n-r}{2}\right\rfloor,\left\lfloor\frac{t(n-r)}{r+1}\right\rfloor\right\}\right\rfloor.
\]
It is at most the threshold obtained by rounding only after multiplication by \(n/2\).
For any order-\(n\) matrix \(A\) over a field, consider a family of \(m\ge 1\) Cartesian rectangles \(Q=I\times J\), with demands
\[
c_Q=\max(\operatorname{rank}(A[I,J])-r,0).
\]
Every correction to rank at most \(r\) has at least \(c_Q\) changed entries in \(Q\). If \(r>1248\ln(27m)\), there is a set of at most \(D\) cells meeting every demand. Thus these demands alone, even solved as an exact integer multicover problem, cannot certify rigidity above either threshold. The rectangles can be chosen using the entire input matrix. For a polynomial number of rectangles the bound applies to all sufficiently large superlogarithmic ranks in the admissible range. [Synthesis card](https://opengoat.com/c/pnp/t/7066a03b6c246fb40c8045e4e3d89095c7441bd82bbeb7bec9dbef3e38767524.json)

**Proof.** Both terms inside the minimum are at least \((n-r)/(r+1)-1\). Thus \(D\ge n(n-2r-1)/(2(r+1))-1\). Since \(n\ge8r\) and \(r\ge4\),
\[
\frac{r}{2(r+1)}\left(1-\frac{2r+1}{n}\right)
\ge \frac{6r-1}{16(r+1)}\ge\frac{23}{80}.
\]
It follows that \(D\ge (23/80)n^2/r-1\ge (9/32)n^2/r\), since \(n^2/r\ge256\) and \(23/80-9/32=1/160\). Include each cell in a random set \(S\) independently with probability \(p=13/(48r)\). Markov's inequality gives \(\Pr[|S|\le D]\ge1-(13/48)/(9/32)=1/27\).

For a positive demand put \(s=\operatorname{rank}(A[I,J])\). We have
\[
|Q|\ge s^2\ge4r(s-r)=4rc_Q,\qquad |Q|\ge(r+1)^2
\]
since \(s\le\min(|I|,|J|)\) and \((s-2r)^2\ge0\). The binomial variable \(|S\cap Q|\) therefore has mean \(\mu=p|Q|\ge(13/12)c_Q\) and \(\mu\ge13r/48\). Its probability of violating the demand is at most \(\exp(-\mu/(2\cdot13^2))\le\exp(-r/1248)\), by the multiplicative Chernoff bound with relative deviation \(1/13\). The union bound over all demands is strictly less than \(1/27\), so some \(S\) has \(|S|\le D\) and meets the demands. ∎

The obstruction holds for algorithms that infer a correction cost solely from rectangle counts. Additional necessary conditions on the support or on bit values can restrict which feasible sets realize low-rank corrections.

Lean checks the single-rectangle inequality and its fractional packing consequence. The concentration and integral feasibility argument above are written proofs. [Syndrome and fractional certificate](rigidity-syndrome-certificate.md) · [Lean source](SyndromeRigidityCertificate.lean)
