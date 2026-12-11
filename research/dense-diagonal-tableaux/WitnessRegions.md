# Small accepting tables for a fixed language

Let $L\in\mathsf{EXP}$ have the [local-table interface](README.md). Challenges and addresses have length $a(n)$ at input length $n$. The query list and test are polynomial-time uniform. Soundness applies to any address function that passes every challenge. Completeness uses a single bit language in $\mathsf{EXP}$ evaluating an accepting table on packed input and address. A table circuit has bounded fan-in two, one input per address bit and one output. The interface may change while $L$ is fixed.

## Exact regions for polynomial gate budgets

The sets that can occur as
$$
\{x:\exists C,\ |C|\le s(|x|),\ C\text{ passes every challenge for }x\}
$$
for a sound complete interface and a fixed polynomial $s$ are exactly the $\Sigma_2^{\mathsf P}$ subsets of $L$. In the construction below the polynomial $s$ is chosen to fit the existential witness length.

For necessity, normalize wire indices and guess a gate list. A size-$s$ circuit on $a(n)$ inputs has a description of length polynomial in $n$ for a fixed polynomial $s$. A universal challenge is polynomial in $n$, and direct evaluation supplies the bits for the local test. Soundness places the resulting language inside $L$.

For sufficiency, write $R\subseteq L$ as
$$
x\in R\quad\Longleftrightarrow\quad
\exists y\in\{0,1\}^{w(n)}\ \forall z\in\{0,1\}^{q(n)}\ V(x,y,z),
$$
with $V$ polynomial time. Padding permits exact witness and challenge lengths. Let $s(n)=w(n)+1$ and $d(n)=s(n)+2$. Use the same layout for new address and challenge words, starting with the $d(n)$-bit guard field $G$, followed by a two-bit tag and fields $A,Z,Y$ of lengths $a(n),q(n),w(n)$. The following embedded addresses have unused fields zero.

- $m$ is the all-zero address.
- $Y_j$ has tag $01$ and a one in position $j$ of the $Y$ field.
- $O(v)$ has tag $10$ and $v$ in field $A$.
- $B(g)$ has tag $11$ and $g$ in field $G$.

On a challenge $u$, query $m$, all $Y_j$, the old query list at challenge $u.A$ with addresses embedded as $O(v)$, and $B(u.G)$. When the answer at $m$ is zero, check $V(x,y,u.Z)$ with $y_j$ read from answer $Y_j$. When the answer at $m$ is one, check the old local test at $u.A$ and require the answer at $B(u.G)$ to be the parity of $u.G$. Both operations are polynomial time. The self-delimiting input prefix identifies $x$, so the new test can re-form the old packed challenge.

A valid mode-zero table fixes one witness $y$ across all challenges. Every $z$ occurs as $u.Z$, so $x\in R$. For $x\in R$ and any witnessing $y$, the function that ORs just the address coordinates $Y[j]$ with $y_j=1$ gives the desired mode and witness bits. The empty OR returns false. It uses at most $w(n)+1$ gates, independent of $d(n)$ and of the remaining address width. All the guard bits are unused inputs of this circuit.

In mode one, every old challenge occurs, so old soundness gives $x\in L$. Every guard field occurs as well. Fixing the address to the guard bank leaves the $d(n)$ guard bits free and the output is their parity. A fan-in-two circuit of $g$ gates depends on at most $g+1$ inputs. In fact, if the output cone contains $h$ gates and $v$ variable sources, it has at most $2h$ edges and at least $h+v-1$, by connectivity. Fixing inputs can only reduce dependence. Every valid mode-one table therefore needs at least $d(n)-1=s(n)+1$ gates. [The project's support bound](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/MetaComplexity/L011.lean)

For the completeness bit, decide $R$ and find its first witnessing $y$ by exhaustive search if it exists. This costs exponential time in a polynomial in $n$. On $R$ use that witness's OR circuit. Outside $R$ use mode one, the old completeness bit on old addresses, and parity on the guard bank. Every yes input then gets a valid table. The raw packed word has length at least $n$, so the new bit language is still in $\mathsf{EXP}$.

For a fixed constant gate budget the necessary complexity drops to coNP. There are polynomially many normalized circuits, since the number of gates is fixed. To refute all of them, an NP witness supplies one failed challenge for each candidate. At unrestricted subexponential budgets only the unary-budget language has the general $\Sigma_2^{\mathsf P}$ bound in its full encoded length. The guard above uses $s(n)+2$ address bits and therefore applies to polynomial budgets.

For $D$, the existence of an interface with one fixed polynomial budget that succeeds infinitely often on every eventually accepted ray is equivalent to the existence of a $\Sigma_2^{\mathsf P}$ subset of $L(D)$ meeting every such ray infinitely often. This equivalence quantifies over one polynomial shared by all rays. Every polynomial-time subset $R\subseteq L(D)$ misses at least one entire accepting ray tail. Run the decider for $R$ as a simulated program, with index $i$. On its own cylinder at large lengths $D(x)=\neg R(x)$. Together with $R\subseteq L(D)$, this forces $D(x)=1$ and $R(x)=0$ throughout that cylinder at these lengths.

## Exceptions and the arithmetical index sets

Each polynomial-time recognizable subset $S\subseteq L$ can have the zero table as its unique valid address function. On $S$, query just the challenge address and require zero. On the complement retain the old interface. The new completeness bit returns zero on $S$ and the old bit elsewhere. Uniqueness concerns words of the prescribed address length. Finite unions of accepting ray or cylinder tails with known thresholds are regular, so this applies to any such finite collection.

In particular take the accepting cylinder containing the [universal printer](Rays.md) after a fixed threshold. Its canonical trace needs $\Omega(n)$ gates for all sufficiently large $n$ by restriction to the block for parity, which depends on $\Theta(n)$ free bits. The same words have a constant-size unique table in the modified interface. This example uses the same $D$ and the same accepted inputs.

The exact regions where the all-zero function passes are the coNP subsets of $L$. The universal test of the zero function proves necessity. For sufficiency, if $\neg R$ has an NP verification predicate $W(x,w)$, use a common mode bit. In mode zero require the current challenge's table bit to be zero and check $\neg W(x,z)$ for the challenge's candidate $z$. In mode one require a fixed $w$ satisfying $W(x,w)$ and run the old tests. Hence mode zero passes precisely on $R$ and forces every address to zero there. The completeness bit chooses the mode in $\mathsf{EXP}$, including a first NP witness of the complement when it uses the old branch. A parity guard also gives exactness for any desired fixed nonnegative gate budget under a convention allowing the constant-zero circuit within that budget.

For the fixed $D$, let the two index sets ask whether $1^i0^{n-i}$ is eventually always accepted, or whether every word in $1^i0\{0,1\}^{n-i-1}$ is accepted at every sufficiently large length. Both sets are $\Sigma_2^0$, since the per-length property is decidable. Reduce $\mathrm{FIN}$ to both by compiling $e$ to a machine which uses only the input length $n$ and accepts precisely when the $n$-th simulated step of a duplicate-free enumeration of $W_e$ emits a new member. This uses polynomial time in $n$ for each fixed $e$, so $D$ eventually flips that outcome throughout the machine's prefix cylinder. A finite $W_e$ gives finitely many events and an infinite $W_e$ gives infinitely many. The same computable map therefore proves $\Sigma_2^0$-completeness for both sets. The reduction uses short-running simulated programs, whose canonical tables can have polynomial-size circuits. [FIN completeness](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72)

Even a promise of eligibility gives no uniform computable threshold. Compile a program that accepts at length $n$ just when a given machine first halts at step $n$. The compiled index is always eventually yes. A promised threshold, increased if necessary beyond the code length and its effective simulation cutoff, bounds the possible halting time and would decide halting.

## What the unary-ray premise separates

Let $\Sigma_2^{\mathsf E}$ denote one existential and one universal block of length $2^{O(n)}$, with a deterministic $2^{O(n)}$-time test. The [ray-only subexponential premise](README.md) implies $\mathsf E\ne\Sigma_2^{\mathsf E}$, even with a separate subexponential rate and infinite subsequence for each eventually accepted ray. It is enough to require the premise on rays of eventually-all-accepted cylinders. By padding, $\mathsf P=\mathsf{NP}$ implies $\mathsf E=\Sigma_2^{\mathsf E}$, so this strengthens the separation implied by that premise.

For a fixed sound interface, let a tally language recognize polynomially paired triples $1^{\langle i,n,s\rangle}$ precisely when a size-$\le s$ circuit supplies a valid table for $1^i0^{n-i}$, with $i<n$. Its language is in $\Sigma_2^{\mathsf P}$ in the tally string length. If $\mathsf E=\Sigma_2^{\mathsf E}$, every tally $\Sigma_2^{\mathsf P}$ language is in $\mathsf P$. To see this, express the unary length in binary. The language on length encodings lies in $\Sigma_2^{\mathsf E}$ by unpacking the length. Its $\mathsf E$ algorithm then costs polynomial time on the original tally length.

A fixed machine rejects off-ray inputs and uses the resulting polynomial-time tally tester on ray inputs with $s=2^{\lfloor n/j\rfloor}$. Choose $j$ larger than the fixed polynomial exponent after all framing and budget writing. This machine fits under $D$'s $2^n$ simulation cap for all sufficiently large lengths. On its prefix cylinder, the diagonal and soundness force the machine to reject and $D$ to accept. On the ray of that cylinder every valid table exceeds $s$, which is incompatible with any subexponential subsequence there. With one fixed constant gate budget, tally coNP suffices for the tester, and the analogous ray premise implies $\mathsf E\ne\mathsf{NE}$ by the same binary-length padding and closure of deterministic time under complement. The last argument also applies directly to any NP or coNP subset of $L(D)$ meeting each eventually accepted ray infinitely often.

[`GuardedWitnessRegions.lean`](GuardedWitnessRegions.lean) checks the mode semantics on tagged addresses and the witness-bit readout. It also checks that parity on the $s+2$ free bits of the guard bank precludes a size-$s$ circuit for $s>0$ in the project's actual gate model. The layout and polynomial-time test, the circuit for the witness OR, the arithmetical reductions, and the tally-lifting argument are given in the text.
