# Adaptive weak-to-strong majority for finite promise sets

Let \(X\) be a nonempty finite set of points with fixed Boolean labels. Suppose that for each probability distribution on \(X\) a hypothesis in \(H\) has expected signed agreement at least \(\gamma>0\). The signs are \(+1\) for agreement and \(-1\) otherwise. For any integer \(m\) satisfying

\[
|X|\exp(-m\gamma^2/2)<1,
\]

there is a list of \(m\) hypotheses with strict majority agreement at every point. Lean checks this statement in `FiniteBoosting.strict_majority_of_weak_margin` for arbitrary \(H\). The proof uses the fixed-rate exponential weighting underlying boosting. [Freund and Schapire, 1997](https://cseweb.ucsd.edu/~yfreund/papers/adaboost.pdf).

Maintain the sum of weights \(Z_j=\sum_{x\in X}e^{-\gamma S_j(x)}\), where \(S_j(x)\) is the signed vote sum after \(j\) choices. Apply the weak condition to the normalized weights at step \(j\). The new hypothesis then has weighted signed mean \(\mu_j\ge\gamma\). Its multiplicative effect on total weight is

\[
\cosh\gamma-\mu_j\sinh\gamma
\le\cosh\gamma-\gamma\sinh\gamma
\le e^{-\gamma^2/2}.
\]

The second inequality follows by differentiating \(\cosh t-t\sinh t+t^2/2\). This function equals one at zero and has derivative \(t(1-\cosh t)\le0\) for \(t\ge0\). Applying \(1+x\le e^x\) completes the step. Consequently \(Z_m\le|X|e^{-m\gamma^2/2}\). A tied or losing row contributes at least one, so \(Z_m<1\) establishes strict majority. The same potential bound gives \(S_m(x)\ge m\gamma/2-\log|X|/\gamma\) at each row. This logarithmic form follows algebraically from the checked potential bound.

For the [Desk circuit problem](https://opengoat.com/c/pnp/t/6e702b6d35f43f5b63a755ea45f0e0fc417f73daba4a03f5ae8da5174a421509.json), \(|X|\le2^k\) and \(\gamma=1/h\). The choice \(m=2(k+1)h^2\) suffices since \(2^k e^{-(k+1)}<1\). This halves the stated sufficient number of votes. The Boolean compilation and its gate budget are separate from the Lean theorem here. An efficient uniform construction would require a weak learner for the exponentially weighted distributions induced by the preceding circuits. The existence hypothesis used here supplies each vote individually.

## Natural weights and a linear-size counter

On a fixed finite \(X\), the signed evaluation vectors of the
weak hypotheses form a finite set. The distributions on which
one such vector achieves margin at least \(\gamma\) form a
closed halfspace in the simplex. If every natural weighting
admits a weak vote, the finitely many halfspaces cover the
rational probability distributions. Their union is closed,
so it covers every real probability distribution as well.
Thus the adaptive bound applies to the natural-weight condition.

For \(m\ge1\) votes, put \(b=\lceil\log_2(m+1)\rceil\).
There is a bounded-fan-in binary counter and strict-
majority comparison using at most \(5m+6b+3\) gates beyond
the supplied vote circuits, allowing the constants as
explicit gates. Start with \(m\) wires of weight one.
Whenever three wires have the same weight, replace them
by their sum bit of that weight and their carry bit at
twice the weight. With inputs \(a,b,c\), use
\(u=a\mathbin{\oplus}b\), sum \(u\mathbin{\oplus}c\),
and carry \((a\land b)\lor(u\land c)\). This uses five
binary gates and preserves the weighted count. Each
replacement reduces the number of live wires by one.
The sum of assigned wire weights stays equal to \(m\),
so no position of weight greater than \(m\) is produced.

After at most \(m\) replacements there are at most two
wires per position. Form two \(b\)-bit integers, padding
with a shared zero. A ripple adder sums these with at most
\(5b\) more gates and has at most \(b+1\) output bits.
To test whether this sum is at least \(\lfloor m/2\rfloor+1\),
scan its bits from low to high. Start with true. At a
zero bit of the fixed threshold, OR the prior comparison
with the current input bit. At a one bit, AND them.
This adds at most \(b+1\) gates. The two shared constants
account for the remaining allowance. Lean checks the
[weighted carry and comparison identities](CarrySaveArithmetic.lean).
The wire accounting is in the construction above.

With vote size budget \(B\), this gives a combined circuit
of size \(mB+5m+6b+3\). For a nonempty promise set one may
take \(m=\lfloor2h^2\log |X|\rfloor+1\), where \(\log\) is
natural. The explicit integer choice \(2(k+1)h^2\) still
works uniformly over \(|X|\le2^k\). An empty promise set
can use a constant Boolean predictor.

When composing vote circuits in the
[full binary model](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Defs/BinaryCircuit.lean),
keep input indices fixed and shift existing internal wire indices.
Redirect any read that had no value at the corresponding step
of its original vote to the shared false constant. Handle an
out-of-range output the same way. This preserves the model's
default value for missing wires without extra gates per vote.
