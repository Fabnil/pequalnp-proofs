# Exponential witness budgets with linear addresses

The [polynomial-budget characterization](WitnessRegions.md) excludes small fallback tables by forcing parity on a block with one coordinate per charged gate. Here the budget is exponential but the addresses are linear. Write $E=\mathsf{DTIME}(2^{O(n)})$, $NE=\mathsf{NTIME}(2^{O(n)})$, and $C_f(m)$ for the minimum circuit size of the $m$-bit slice of $f$. Circuits use AND, OR and NOT of fan-in at most two.

## Model and theorem

On an $n$-bit input $x$, a verifier uses an effectively computable width $a(n)=O(n+1)$ for challenges and addresses. Given $x$ and a challenge, it computes a query list in polynomial time and tests the returned bits in polynomial time. Queries are independent of the answers. A table is valid if it passes every challenge. Soundness requires $x\in L$ whenever a valid table exists. A single deterministic bit evaluator in $E$, on a packed pair $(x,u)$ of length $O(n+1)$, supplies a valid table for each $x\in L$. This already implies $L\in E$, by running the tests on the supplied table for all challenges.

At an integer rate $c\ge1$ define

$
R_{V,c}=\{x:\text{some valid table on }x\text{ has a circuit of size at most }2^{c(n+1)}\}.
$

The circuit may depend on $x$. The bit evaluator is required to supply a valid table, which may differ from a minimum-size one.

**Theorem.**

1. Every $R_{V,c}$ is an $NE$ subset of $L$.
2. Fix $L\in E$ and $c\ge1$, and let $B_L=\{n:L\cap\{0,1\}^n\ne\varnothing\}$. There exists such a verifier with $R_{V,c}=\varnothing$ if and only if there are $f\in E$ and an integer $A\ge1$ such that $C_f(A(n+1))>2^{c(n+1)}$ for every $n\in B_L$. The sufficient direction allows a unique valid table on each yes input.
3. Suppose there is $K\ge1$ such that every sufficiently large $N$ has $n\in B_L$ in $[N/K,N]$. Then the following are equivalent.
   - Some $f\in E$ satisfies $C_f(m)>2^{\delta m}$ for a constant $\delta>0$ at all sufficiently large $m$.
   - For each $NE$ subset $R\subseteq L$, some verifier and some rate $c\ge1$ satisfy $R=R_{V,c}$.
   - Some verifier at some positive integer rate has an empty region.

The implication from the first condition to the second holds for every $L\in E$. The reverse implication uses only one hard table supplied by a bit evaluator at some yes input per length in a set with bounded multiplicative gaps. For example, $L=\{0,1\}^*$ and the earlier diagonal $L(D)$ both have this length property. The latter has an accepting cylinder from the [fixed printer](Rays.md).

## Local certificates

Guess a normalized gate list of length at most $s=2^{c(n+1)}$. One wire index uses $O(\log(s+a(n)+1))$ bits. Invalid references can be normalized to the same constant value. The circuit can be guessed, syntax checked and evaluated on any address in time $2^{O(n+1)}$. There are $2^{a(n)}=2^{O(n+1)}$ challenges and polynomially many queries per challenge. The product of these time bounds is still $2^{O(n+1)}$, proving (1).

A machine running in time $2^{d(n+1)}$, for fixed $d$, has a local tableau monitor of width $O(n+1)$. Each row records the state, head positions and scanned symbols, and for a nondeterministic computation one choice of transition. From a time and cell the verifier fetches that row's summary, choice and tape fields, and the relevant fields in its successor. It checks the initial row, the legality of the transition, each head's scanned symbol at its cell, and every cell update. All cells at one time read the same choice bit field. Thus the accepting tables describe accepting runs with their row data. A deterministic monitor can require the final reported bit to equal a separately queried bit even when the machine rejects. Determinism forces that bit. Direct challenges can require zero at unused addresses. The layout follows the [canonical-table construction](Rays.md).

## Certifying a hard guard

Fix $f\in E$ and guard input arity $m=A(n+1)$. Make separate address tags for a mode bit, a cheap tableau for $R$, a fallback tableau for $L$, the raw guard bit at $y\in\{0,1\}^m$, and the deterministic trace for $f(y)$. The raw guard address is $(y,\sigma)$ for a fixed suffix $\sigma$. The trace queries have fields for $y$ and the local trace address. Set the total bit width large enough for each tag and its fields. It is $O(n+1)$ since all trace times have fixed linear exponents. A challenge contains the old challenges, an arbitrary $y$, and the challenge within its trace. The verifier reads the mode and all candidate queries before inspecting the answers.

In mode zero check an accepting run for $R$. The cheap addresses use the first $w(n)=O(n+1)$ bits of the payload and their tag. From any accepting run, the run's table on the $w(n)$ bits has a circuit with at most $5\cdot2^{w(n)}$ gates by Shannon expansion. A constant-size tag mask sets the mode bit to zero. Thus there is an integer $c$ for which this table fits $2^{c(n+1)}$ on every $x\in R$. The guard fields have no gate cost in this construction. At a prescribed rate the same reasoning applies whenever the chosen cheap monitor and tag mask fit its budget.

In mode one check membership in $L$. For every $y$, the trace slice indexed by $y$ must pass all local deterministic checks and report the raw guard bit at $y$. One candidate table supplies the whole trace slice across its challenges. Consequently the fallback table restricts to $f_m$ when its suffix is fixed. If $C_f(m)>2^{c(n+1)}$, a small fallback circuit would give a forbidden circuit for $f_m$. Hardwiring preserves this positive budget by the project's restriction lemma.

The $E$ bit evaluator always uses mode one. Given an address it computes the needed bit of the deterministic $L$ history or the deterministic history for the specified $f(y)$. This costs $2^{O(n+1)}$ time independently of the number of trace slices. It uses the same branch on inputs in $R$. Soundness of mode zero follows from $R\subseteq L$, and soundness of mode one follows from the old test.

To prove the first implication in (3), choose $c$ for the cheap monitor and then $A$ with $A\delta>c$, also large enough to pass the finite exceptions to the lower bound. This makes the region exactly $R$. For sufficiency in (2) use only the fallback constraints with the given $c,A,f$. They force every bit of the valid table by determinism and zero padding, and the prescribed lower bound excludes every yes input from the small region. More generally, for the two-mode construction at a fixed rate the guard need only be hard on $B_{L\setminus R}$.

## Recovering hardness from one evaluator

An empty region at rate $c$ means the completeness evaluator supplies a table of size greater than $2^{c(n+1)}$ on each yes input. Choose $A$ with $a(n)+n\le A(n+1)$. At total length $m=A(n+1)$, a single language $f$ uses the first $a(n)$ bits as the address and the next $n$ as $x$, and ignores filler. It returns zero on other lengths. This is in $E$. Fixing $x$ and padding as a suffix gives its table and preserves the circuit budget. Hence $C_f(A(n+1))>2^{c(n+1)}$ for $n\in B_L$, proving (2). The same argument applies to $B_{L\setminus R}$ for any exact region $R$.

For (3), pack all shorter lengths into one evaluator $G$ at every total length $M$. Reserve $\ell=\lceil\log_2(M+1)\rceil$ suffix bits to specify $n$. Put $N=\lfloor(M-\ell)/A\rfloor-1$. If $0\le n\le N$, use the first $a(n)$ bits as the address, the next $n$ as $x$, and ignore filler. Otherwise return zero. This takes $2^{O(M)}$ time. At each sufficiently large $M$, choose $n\in[N/K,N]$ with a hard table on a yes input. Fix the selector, that input, and the filler. Since $N\ge M/(2A)$ eventually, the restriction gives

$
C_G(M)>2^{c(n+1)}\ge 2^{cM/(2AK)}.
$

The hard input may be chosen nonuniformly. The program for $G$ never searches for it. This proves the last implication in (3). If $E$ has no almost-everywhere exponential lower bound, the same $G$ gives a compression consequence. For any fixed $K\ge1$ and rate $\varepsilon>0$, there are arbitrarily large $N$ where every completeness table on every $x$ with $N/K\le |x|\le N$ has size at most $2^{\lfloor\varepsilon(|x|+1)\rfloor}$. Use arbitrarily large source lengths at rate $\varepsilon/(2AK)$, then restrict the same circuit to all such $n,x$.

## Scope

The lower bound in (3) is the hypothesis of the Impagliazzo–Wigderson full derandomization theorem. Even an empty cheap region for one verifier of the trivial language implies that hypothesis. The theorem describes the freedom to choose the verifier. Easy-witness lemmas ask when a given verifier admits small witnesses. [Impagliazzo and Wigderson](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf) · [Impagliazzo, Kabanets and Wigderson](https://www.cs.sfu.ca/~kabanets/papers/exp_journal.pdf)

The known almost-everywhere near-maximum lower bound in $\Sigma_2^E\cap\Pi_2^E$ has a different certification cost. Suppose a uniform instance derived from $y$ has size $O(|y|+1)$, some valid table exists for every $y$, and every valid table has the bit $f(y)$ at a designated address. Even without an efficient completeness evaluator, $f\in NE\cap coNE$. For either possible answer $b$, guess the full table of length $2^{O(|y|+1)}$, exhaust the challenges and read the designated address. Conversely, if $f\in NE\cap coNE$, a common bit and an accepting nondeterministic tableau for the indicated sign give such a certificate. A deterministic $E$ evaluator for the witness is a further requirement. The alternating lower bound alone leaves these certification requirements open. [Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform*](https://arxiv.org/abs/2310.17762)

The [diagonal criterion](README.md) uses arbitrarily small exponential rates in one fixed interface on subsequences of every eventually accepted ray. The single rate in this characterization leaves that premise open. If the almost-everywhere $E$ hardness assumption fails, common compression windows supply the premise for the diagonal's deterministic bit evaluator. In the hardness case the characterization explains how a fallback can carry unrelated hard output while recognizing exactly the same language.

## Lean verification

[`DenseHardSuffixes.lean`](DenseHardSuffixes.lean) checks the restriction, the transfer from a potentially different hard suffix at each sufficiently large length, and the integer rate. [`CertifiedGuardRegions.lean`](CertifiedGuardRegions.lean) checks the cheap gate count, the exclusion of a small fallback when the guard is hard, recovery of each guard output from its locally certified deterministic run, and the fixed fallback completeness constructor. The construction of the machine encodings, locality, time bounds and class containments are proved in the text.
