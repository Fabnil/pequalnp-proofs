# Predecessor bounds under affine phase promises

Let $I$ be finite and let $S\subseteq\{0,1\}^I$ be a state domain closed under coordinatewise majority. A raw 2-CNF has state bits, a designated output bit, $n$ disjoint phase pairs, and arbitrary private variables. The phase vector $p\in\mathbb F_2^n$ records the XORs of those pairs. Fix a nonempty affine promise $Q=\{p:Hp=c\}$ of codimension $r$, with $H$ of rank $r$. For every $(s,p)\in S\times Q$ a raw model exists, and all such models have the same output $f(s,p)$. The formula may have any behavior at phases outside $Q$.

At each promised phase, $f(\cdot,p)$ is constant or a state-coordinate function up to negation. A **predecessor class** is a nonconstant state-coordinate function on $S$ modulo negation. Let $K$ count the predecessor classes used by the chosen output, and let $\delta$ be the fraction of promised phases at which the output is constant in the state. Write $d=n-r$.

**Bounds.** Under the hypotheses above,

$$
K\le \sum_{j=0}^{\min(r,d)}\binom{d}{j}.
$$

If $\delta=0$, then $K\le2^r$. For $\delta<2^{-r}$, the bound becomes $K(2^{-r}-\delta)\le1-\delta$. More generally, when $K\ge 2^r$,

$$
\delta\ge \frac{2(K2^{-r}-1)^2}{(K+1)K2^{-r}}.
$$

Consequently, if $\delta\le 2^{1-r}-\epsilon$ for $\epsilon>0$, then either $K<2^r$ or $K+1\le (4+2^{1-r})/\epsilon$. For codimension one there is a stronger bound $1-\delta\le K/2^{K-1}$ for $K\ge1$.

## Construction of affine neighborhoods

Intersect the raw model relation with the state promise and project away private variables. The resulting relation is closed under majority. Fixing the phase adds binary equality or disequality constraints on individual pairs, which preserve majority closure. The graph of $f(\cdot,p)$ therefore preserves majority, so the signed coordinate classification applies. The classical result is that finite Boolean majority-closed relations are precisely the bijunctive relations. The project supplies the signed-copy conclusion for a Boolean-valued majority homomorphism. [Gopalan, Kolaitis, Maneva and Papadimitriou, Section 2](https://arxiv.org/pdf/cs/0609072#page=3) · [Lean median-copy theorem](MedianCopy.lean)

For each used predecessor class $i$, choose a phase $p_i$ using it. Among all pairs of states whose $i$ coordinate differs, take one with smallest Hamming distance. This pair differs only on coordinates in signed class $i$. Indeed, suppose it also differs on a coordinate of a distinct class $j$. The joint signature on $(i,j)$ has at least three values, since two signatures with both coordinates nonconstant would force equality or negation. Take a third state with the first state's $i$ value and the second state's $j$ value, or the symmetric choice. The majority of the three states agrees with the original pair on every coordinate where they agree, and now agrees with one endpoint at $j$ while differing from it at $i$. This contradicts the minimum distance.

Lift these two states to $U_i,V_i$ at phase $p_i$ and let $D_i$ consist of the pairs where they differ. On a pair, equal phases imply the lifts either agree on both rails or differ on both. Their outputs differ because the phase uses class $i$. For any lift $W$ at phase $q$, the majority of $U_i,V_i,W$ has the output of $W$, fixes the state coordinates outside class $i$, and has phase

$$
\tau_i(q)=p_i+\pi_{D_i}(q-p_i),
$$

where $\pi_{D_i}$ is coordinate projection with zeros on the complement. The phase is independent of the choice of $W$. Thus the affine neighborhood

$$
N_i=\{q\in Q:H\pi_{D_i}(q-p_i)=0\}
$$

contains $p_i$ and has relative codimension at most $r$ in $Q$. At any $q\in N_i$ the output is either constant or uses class $i$. Otherwise, with distinct class $j$ used at $q$, there would be two states agreeing on class $i$ and differing on class $j$, by the same joint-signature argument. Their lifts at $q$ have different outputs. Taking the respective majorities with $U_i,V_i$ gives the same state and phase $\tau_i(q)\in Q$ and different outputs. This contradicts uniqueness. [Lean majority retraction](AffineCodim.lean)

The neighborhoods thus satisfy two properties. The representative $p_i$ lies in $N_i$ and in no other $N_j$. Every point belonging to two neighborhoods is a state-constant phase.

## Counting predecessor classes

Choose free affine coordinates on $Q\cong\mathbb F_2^d$. Each neighborhood is cut out by at most $r$ affine equations, so its indicator over $\mathbb F_2$ is a product of at most $r$ degree-one factors. On Boolean inputs, each positive power of a variable equals that variable. Hence every indicator is in the span of squarefree monomials of degree at most $r$. Evaluating at the representative phases gives the identity matrix, so these $K$ indicators are linearly independent. The number of available monomials is $\sum_{j=0}^{\min(r,d)}\binom{d}{j}$. [Lean separating-feature rank bound](AffineCodim.lean)

Every $N_i$ has relative mass at least $2^{-r}$. Outside the constant phases they are disjoint, so $K(2^{-r}-\delta)\le 1-\delta$. To improve the estimate, let $Z=\sum_i 1_{N_i}$ for a uniform $q\in Q$ and let $\mu=\mathbb E Z$. Each pairwise intersection is a proper affine subspace of both neighborhoods, because each has its own representative. Its mass is at most $(\Pr(N_i)+\Pr(N_j))/4$. Summing gives $\mathbb E Z^2\le (K+1)\mu/2$. Since $\{Z\ge2\}$ is contained among the constant phases, Cauchy–Schwarz gives

$$
\mu-1\le \mathbb E\bigl[Z1_{\{Z\ge2\}}\bigr]
\le \sqrt{\delta\,\mathbb E Z^2}.
$$

For $K\ge 2^r$, substitute $\mu\ge K2^{-r}\ge1$ into $2(\mu-1)^2/((K+1)\mu)$, which is increasing for $\mu\ge1$. Writing the resulting lower bound as $2^{1-r}-(4+2^{1-r}-2/(K2^{-r}))/(K+1)$ gives the stated codimension-only bound away from the threshold.

When $r=1$, every neighborhood indicator $g_i$ is an affine form. The affine map $G=(g_1,\ldots,g_K)$ has all $K$ unit vectors in its image, so its image is either the odd-weight hyperplane or the full cube. The uniform distribution on $Q$ maps to the uniform distribution on this image. A state-dependent phase has $G(q)$ of Hamming weight at most one. The respective masses are $K/2^{K-1}$ and $(K+1)/2^K$, giving $1-\delta\le K/2^{K-1}$.

For $0<\epsilon<1$ this gives a codimension-one approximation using $O(\log(2/\epsilon))$ fixed state coordinates and all phase inputs. Choose $k\ge2$ with $k/2^{k-1}\le\epsilon$. If $K<k$, use the exact output on its fixed set of predecessor coordinates. If $K\ge k$, freeze the state to any one reference state, which agrees at every constant phase. For every state, the resulting phase-only approximation has error at most $\epsilon$ under uniform promised phase. The conclusion bounds the number of state coordinates used.

## Examples and scope

For any $r\ge1$, concatenate $r$ two-input promised multiplexers, each choosing the previous accumulator or one new input bit. Use a distinct pair of phase pairs per multiplexer and require complementary phases there. The raw formulas concatenate with the intermediate output bits private. The joint affine promise has codimension $r$ in $2r$ phase bits, and the output is a signed copy of one of $r+1$ input bits at every promised phase. Choose the final switch selecting the desired input, or retain the initial accumulator at every step. Thus $K=r+1$ is attainable with $\delta=0$, and the bound $2^r$ is sharp at $r=1$. [Exact promised multiplexer](PhasePromise.lean)

For an $m$-state ordered chain in unary threshold encoding with $m\ge2$, let $F_j(s)$ be $0$ for $s<j$ and $m-1$ for $s\ge j$, for $1\le j<m$. Each $F_j$ is order-preserving. The first output threshold is then the $j$-th input threshold. A total deterministic raw stage realizing this family, in which the first output threshold depends on the state at every promised phase, needs $r\ge\lceil\log_2(m-1)\rceil$. The argument allows any number of pairs and private variables. It also applies to concatenated stages when their combined raw relation has the same majority closure, totality, and uniqueness on the global promise.

The general density threshold $2^{1-r}$ is tight for affine neighborhoods alone. In free coordinates $(a,b)\in\mathbb F_2^{r-1}\times\mathbb F_2^K$, take $N_i=\{a=0,b_i=1\}$ and representative $(0,e_i)$. The area with at least two memberships is $2^{1-r}(1-(K+1)/2^K)$. Whether raw stages can realize this behavior for large $K$ remains open, including a bound by codimension alone when constant phases account for the necessary mass.

## Lean verification

[AffineCodim.lean](AffineCodim.lean) checks the phase retraction identity, that the output at a nearby promised phase depends only on the state coordinates changed by the chosen source lifts, and the abstract rank bound for functions with an identity evaluation matrix. The minimum-distance argument, the specialization to squarefree polynomial features, the density bounds, and the ordered-family application are given above.

For sparse affine equations and mutually compatible predecessor predicates, the [phase pair budget](PhasePairBudget.md) gives a linear bound in the number of constrained phase coordinates.
