# A dense cubic latch that keeps the work value fixed

Let $p\ge4$ be a power of two, $k=p-1$, $m=2^k$, and $N=8m^2$. The compact code for work $w$ and a surviving flag $v$ is $X=2m+2w+v$, where $2w+1<m$. Append a lowest raw scratch bit, so the full input is $2X+b$. A full $2p$-letter block sends this code to $2m+2w+vb$. Its letters have joint Boolean degree at most three and are nondecreasing on the entire full binary chain. In particular, arbitrary sequences of scratch challenges leave $w$ fixed and clear $v$ at the first failed challenge.

Use the left letter $L_b(X)=\min(2X+b,N-1)$ and the ordinary fused right carry letter $F$ from the [dense increment packet](./cubic-live-transport.md). Write any work input as $X=2mV+mB+T$, with $A=V\bmod2$ and $0\le T<m$. Let $h$ be the highest bit of $X$, which is one exactly when $V\ge2m$.

## Preliminary right step

Replace the preliminary step of the increment packet on $h=1$ by

\[
V'=V-m-A,\qquad B'=AB,\qquad
T'=\tfrac m2 A+(1-B)\lfloor T/2\rfloor+B(\tfrac m2-1).
\]

The formula for the upper word is affine on that half. First translate by $-m$ using the highest pair and then clear its lowest bit $A$. The carry row has the same homogeneous quadratic term $AB$ as $F$. Its tail high row is $A$, and each lower tail row is $(1+B)x_{i+1}+B$ over $\mathbb F_2$. Thus the entire difference $D_{\land}+F$ is affine in the state. The full right map $H_{\land}=F+h(D_{\land}+F)$ is spatially quadratic. One phase bit chooses the left or right letter.

To check order in the upper half, fix the input prefix strictly above $A$. Both values of $A$ go to the same new word. In increasing input pair order $AB=00,01,10,11$, the remaining output pairs $(B',T')$ are

\[
(0,\lfloor T/2\rfloor),\quad
(0,m/2-1),\quad
(0,m/2+\lfloor T/2\rfloor),\quad
(1,m-1).
\]

Each row is nondecreasing and the ranges are ordered, including shared boundary values. Different upper input prefixes give increasing new words. Across $h=0$ and $h=1$ the new words lie below $m$ and at least $m$, respectively. On $h=0$ the right letter is the ordinary ordered $F$.

The first $p$ left letters form the expanded word $V=2m+2w+v$, $B=b$ and an arbitrary tail. The first right letter applies $D_{\land}$ and writes word $m+2w$, carry $vb$, and an irrelevant tail. The word is now below $2m$. The remaining $k$ ordinary right letters use the same overflow invariant as the increment packet and give $X=2m+2w+vb$. The entering scratch bit $b$ supplies the first appended bit of the left sweep. The other appended bits and the scratch values during the right sweep cannot affect this output. The physical width with the scratch field is $2^{2p+2}$, polynomial in the largest represented work value with the usual choice of $p$.

## A state-dependent challenge at joint degree three

Fix a linear Boolean form $\ell(w)$ in the work bits. Choose coefficients $\lambda_j$ for $2\le j<k$ so that the corresponding code bits satisfy $\ell(w)=\sum_j\lambda_j X_{j-1}$. Reserve one high zero bit in the work code by choosing $2w+1<m/2$ if every address bit needs an available tap. Write the same scratch output in every phase,

\[
b'=1+Q(t)+\tau(t)+(1+h)(1+B)\sum_{j=2}^{k-1}\lambda_j x_j,
\]

where $Q$ is a state-independent clock polynomial of degree at most three and $\tau$ is an affine target bit of the clock. This scratch row has joint degree at most three. There is no phase selector in the scratch row.

This scratch output is constant on each fibre of the work output, so it preserves raw order. In the left phase the work output is injective on the raw lower half, and it is constant on the upper half. At the only shared work value across the halves, the last lower input has $B=1$, so the state-dependent summand vanishes there too. In the right phase the work output separates the two input halves. In the upper half the summand vanishes. In the lower half each $(1+B)x_j$ is exactly work output bit $j-1$ of $F$. Thus the scratch is constant on every fibre even when $Q$ changes its polarity.

At the last right slot, the raw input is in the lower half, and these work bits read the unchanged $w$ from the compact output. The *next* block consumes $b'=1+Q+\tau+\ell(w)$ as its first appended bit. For a full challenge scan with $Q=0$ at both endpoints, the initial scratch can be one, and the one-block delay skips only the final duplicate of the endpoint test. If $Q$ is a trace challenge that vanishes at every index exactly for a valid trace, then a scan from $v=1$ ends with $v=1$ exactly when the trace is valid and $\ell(w)=\tau$. The endpoint challenge with $Q=0$ tests the latter condition directly. Here $\tau$ stays fixed during the scan.

This handles a state-independent trace check together with one fixed linear form of the work state. Making its coefficients fresh challenge bits would raise the degree.

## Execution and reset in the same decoder

Add one raw clock bit $\mu$. The preliminary step writes $V'=V-m-A+\mu$ and retains the carry and tail formulas for $D_{\land}$. Its upper-half order proof is identical because the constant $\mu$ translates every output word equally. The lower-half map remains $F$. Across the two halves the new words are below $m$ on the lower half and at least $m$ on the upper half. Relative to the latch's decoder, this changes only the lowest bit of the preliminary output word, adding $s\mu h$ to raw work row $k+1$ over $\mathbb F_2$. The joint degree therefore remains at most three.

With $2w+\mu+vb<m$, the full block now writes exactly

\[
2m+2w+\mu+vb.
\]

For $\mu=0$ this is the latch. For $\mu=1,b=1$ it increases $w$ by one exactly when $v=1$. For $\mu=1,b=0$ it sets the flag to one while preserving the current work value. An execute block followed by a reset block therefore sends $2m+2w+v$ to $2m+2(w+v)+1$. The execution mode needs only the constant one in the preliminary word. The ordinary carry sweep adds the guard bit to that one.

For one candidate and a state-independent cubic $Q$, use the raw fields $(\mu,r,s,\text{slot})$ and scratch output $1+Q+\mu$. Suppose $r$ has at least one bit and $Q=0$ at both endpoints of its full cube. Start with scratch one and flag one. Use all challenge blocks in the $\mu=0$ half, then the first two blocks in the $\mu=1$ half, at $r=0,1$. The first execution block consumes the last neutral scratch from validation. Its own $Q$ is zero, so it leaves scratch zero for the reset block. The total horizon is $(2^{|r|}+2)2p$, and the polynomial decoder is ordered on its entire address cube. The state-dependent parity test above can be used through the first execution block by stopping there. A dense clock for repeated candidates must still control the extra blocks of the execution half after a local reset, and the state-dependent test may need fresh scratch handling at reset.

Lean checks the preliminary step's order, the global order of the right letter in both modes, the exact full-block action under arbitrary intermediate scratch bits, and the execute-then-reset identity. The polynomial degree, raw fibre argument for the scratch test, and one-candidate clock are proved above. [Lean](./CubicStatefulLatch.lean) · [Axiom audit](./cubic-stateful-latch-audit.log) · [Replay](./check-cubic-stateful-latch.py) · [Replay output](./cubic-stateful-latch-replay.log)
