# Density of a sound threshold with signed row interactions

Let a table have $m$ rows in $\{0,1\}^B$. A real score $p$ is sound if $p(X)\le 0$ whenever some row is zero. A strict certificate accepts when $p(X)>0$. The following bound applies to a complete interaction graph and permits arbitrary signs. It uses controls on how much the interaction contributes when one row of a particular accepting input is erased, and on its upper tail under the input distribution.

## An accepting input gives independent local deficits

Write $p(X)=a(X)+g(X)$ with $a(X)=a_0+\sum_i a_i(X_i)$. Fix an accepting table $X^*$, let $C=p(X^*)>0$, and put

$$
M_i=\max_x a_i(x),\qquad A=a_0+\sum_i M_i-a(X^*)\ge 0,\qquad
\delta_i=g(X^*)-g(X^{*i\gets0}).
$$

For each $i$ with $w_i=C-\delta_i>0$, put $D_i(x)=(M_i-a_i(x))/w_i$. Then $D_i\ge 0$ and $D_i(0)\ge 1$. Soundness on $X^{*i\gets0}$ gives

$$
a_i(X_i^*)-a_i(0)\ \ge\ C-\delta_i=w_i.
$$

Let $\mu=\bigotimes_i\mu_i$ and $\beta_i=\mathbb E_{\mu_i}\min(D_i,1)$. For any $I\subseteq\{i:w_i>0\}$ and $\lambda>0$,

$$
\Pr_\mu[p>0]
\le e^{\lambda(C+A)}
  \bigl(\mathbb E_\mu e^{2\lambda(g-g(X^*))}\bigr)^{1/2}
  \prod_{i\in I}\left(1-(1-e^{-2\lambda w_i})\beta_i\right)^{1/2}.
$$

On an accepting input the exponent in

$$
e^{\lambda(C+A)}e^{\lambda(g(X)-g(X^*))}
\prod_{i\in I}e^{-\lambda w_i\min(D_i(X_i),1)}
$$

is positive. This follows from $p(X)=C+A+g(X)-g(X^*)-\sum_i(M_i-a_i(X_i))$. Its expectation therefore bounds the acceptance probability. Apply Cauchy–Schwarz to the interaction and deficit factors. The deficit factor then separates over the rows. For $v\in[0,1]$ and $t>0$, convexity gives $e^{-tv}\le 1-(1-e^{-t})v$, proving the bound.

A tail version avoids the moment-generating function. Let $w>0$ and $I\subseteq\{i:w_i\ge w\}$. For $K\in\mathbb R$,

$$
\Pr_\mu[p>0]\le
\Pr_\mu[g-g(X^*)>K]+
\exp\!\left(\frac{C+A+K}{w}-(1-e^{-1})\sum_{i\in I}\beta_i\right).
$$

On the complement of the first event, acceptance implies $w\sum_{i\in I}\min(D_i(X_i),1)<C+A+K$. Apply Markov's inequality to the exponential of the negative sum, followed by the same chord estimate and independence. When $C+A+K\le0$ the complement has no accepting inputs and the bound still holds.

If each $a_i$ has Boolean degree below $B$, then the parity sums of $D_i$ agree. The sum on the even rows is at least $D_i(0)\ge1$. Truncating the nonnegative terms on the odd rows at one leaves a sum at least one. This gives $\beta_i\ge 2^{-(B-1)}$ for the uniform odd-row law and $\beta_i\ge(2^B-1)^{-1}$ for the uniform nonzero-row law. Stronger one-row estimates for a different product distribution can be used in either bound.

## A quadratic interaction whose range does not control the bound

Take $B\ge3$ and choose an odd row $u$ whose first bit is zero. Let $z(x)=\mathbf1[x=0]+\mathbf1[x=u]$. Its Boolean degree is at most $B-1$ because its top parity coefficient vanishes. Define

$$
a(X)=1-\tfrac12\sum_i z(X_i),\qquad
g(X)=-\tfrac12\left(\sum_i(1-X_{i,1})\right)^2.
$$

With an empty row the two subtracted terms each contribute at least $1/2$, so $p=a+g$ is sound. The additive score alone would accept a table with one empty row and every other first bit one. The interaction has all $\binom m2$ mixed pairs and global range $m^2/2$. At a table with all first bits one, $C=1$, $A=0$, and $\delta_i=1/2$ for every row. Here $g-g(X^*)\le0$ everywhere, so the tail bound at $K=0,w=1/2$ gives

$$
\Pr_\mu[p>0]\le \exp\bigl(2-(1-e^{-1})m2^{-(B-1)}\bigr)
$$

under the uniform odd-row law. The example accepts all tables with first bits one and those with exactly one first bit zero whose row differs from $u$. Its exact density is $2^{-m}[1+m(1-2/2^{B-1})]$. The bound obtains an exponential estimate despite the dense interaction and its quadratic range. Multiplying $p$ by two gives an integer score of degree at most $B-1$.

## The canonical single-row decomposition can fail

At any maximizer $X^*$ of a sound score with $C=p(X^*)>0$, the canonical decomposition

$$
a(X)= C+\sum_i[p(X^{*i\gets X_i})-C],\qquad g(X)=p(X)-a(X)
$$

always gives $A=0$, $g(X^*)=0$ and $\delta_i=0$. These identities alone give no upper-tail bound on $g$.

For a counterexample take $B\ge3$, $u=(0,0,1,0,\ldots,0)$, $z$ as before, $y_i(X_i)=X_{i,1}-X_{i,2}$, and any integer $M\ge1$. Let

$$
p(X)=1-\sum_i z(X_i)-M\left(\sum_i y_i(X_i)\right)^2.
$$

This is a sound integer score of degree at most $B-1$. A table with every row $(1,1,1,0,\ldots,0)$ achieves the maximum $1$. Every maximizing table $X^*$ must satisfy $\sum_i y_i(X_i^*)=0$. Set $\Delta_i=y_i(X_i)-y_i(X_i^*)$. In the canonical decomposition the residual is exactly

$$
g(X)=M\left(\sum_i\Delta_i^2-\left(\sum_i\Delta_i\right)^2\right).
$$

Under independent uniform odd rows, the first two bits in each row are uniform, so $\mathbb E\Delta_i^2=1/2+y_i(X_i^*)^2\ge1/2$ and $0\le\Delta_i^2\le4$. Hoeffding's inequality gives $\Pr[\sum_i\Delta_i^2<m/4]\le e^{-m/128}$. Also $S=\sum_i\Delta_i=\sum_i y_i(X_i)$ is the difference of two independent binomial variables with parameters $(m,1/2)$. Its mass function is symmetric and unimodal, and $\operatorname{Var}S=m/2$. Hence the centered interval $[-\sqrt{m},\sqrt{m}]$ has mass at least $1/2$. For $m\ge64$, at least a quarter of the integer points of that interval lie in $[-\sqrt{m/8},\sqrt{m/8}]$. Unimodality gives this smaller interval mass at least $1/8$. It follows for $m\ge512$ that

$$
\Pr_\mu[g\ge Mm/8]\ \ge\ 1/8-e^{-m/128}\ \ge\ 1/16
$$

for every maximizer. The bad tail is a consequence of making the additive part agree with every single-row section across the full row alphabet. For this particular score the original decomposition, with only $\sum z(X_i)$ counted in the additive part, has $g\le0$ and at the displayed maximizer has all $\delta_i=0$. The general problem is to find a useful decomposition or to bound the scores whose soundness is paid for by the interactions.
