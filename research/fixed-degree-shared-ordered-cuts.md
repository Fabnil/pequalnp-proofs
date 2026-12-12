# Shared forced cuts with degree-eight transitions over \(\mathbb F_2\)

For every language in \(\Delta_2^{\mathsf P}\) there is one uniformly described safe ordered graph per input length \(n\), with \(8\cdot2^n\) states, binary clock length polynomial in \(n\), and exact degree at most eight over \(\mathbb F_2\) in the actual joint time and state bits of every transition output. The probe uses one fixed time and its state has the input \(x\) as its high field. Every coherent cut reads the language at these probes. The full product rank is exactly \(2^n\). The canonical suffix-safe labels at arbitrary layer and state addresses are themselves in \(\mathsf P^{\mathsf{NP}}\).

For a \(\Delta_2^{\mathsf P}\)-complete language this family has polynomial-size joint cuts exactly when \(\mathsf{NP}\subseteq\mathsf{P/poly}\). Uniform polynomial-time cut construction on its descriptions is equivalent to \(\mathsf P=\mathsf{NP}\). The absolute defect is \(7\cdot2^n\).

## A guarded overwrite of one bit

Represent a two-bit local state by data \(D\) and scratch \(S\), in order \(00<01<10<11\). For a chosen target value \(b\) and a list of Boolean guard checks, use four phases:

1. Set \(S=b\), keeping \(D\).
2. Whenever a guard check fails, set \(S=1-b\), keeping \(D\). Otherwise apply identity.
3. Apply \(E_0=(0,0,0,3)\) if \(b=0\), or \(E_1=(0,3,3,3)\) if \(b=1\).
4. Set \(S=0\), keeping \(D\).

Each map is nondecreasing and idempotent. If no check failed, the emission sets \(D=b\). If some check failed, the emission keeps \(D\). For \(b=0\), it sends matched states \(0,2\) to zero and sends mismatched states \(1,3\) to \(0,3\), preserving their data bits. For \(b=1\), it sends matched states \(1,3\) to three and sends mismatched states \(0,2\) to \(0,3\), again preserving their data bits. Scratch ends at zero. Repeating every phase across an entire lower clock field is safe because its maps are idempotent.

Take an ordinary polynomial-size Boolean verifier \(V(x,w)\). A binary trace \(z\) lists its gate outputs. Correctness of every gate and acceptance are a system \(P_i(x,w,z)=0\) of degree at most two over \(\mathbb F_2\). For each candidate \((w,z)\), the guard check at lower clock field \(r\) fails exactly when
\[
 Q(x,w,z,r)=\sum_i r_iP_i(x,w,z)=1.
\]
Scanning all \(r\) gives a failure exactly when some constraint fails, since a unit \(r\) detects any nonzero constraint. The decoder evaluates the local gate constraints directly from one candidate and one challenge. Candidate bits and challenge bits are part of the clock.

## Two scans force the designated bit

For each state high field \(x\), use three local bits \(U,V_0,S\) in decreasing significance. Every letter preserves \(x\). Use two high clock phase bits:

- Phase \(00\) resets all local bits to zero.
- Phase \(01\) scans candidates \((w,z)\) in lexicographic order, with \(w\) more significant than \(z\). Use the four inner phases on pair \((U,V_0)\), with \(b=w_j\). In every active letter ignore the input bottom bit and reset the output bottom bit \(S=0\). Probe the state with local bits \(100\) at the beginning of the next global phase.
- Phase \(10\) keeps \(U\) and sets \(V_0=1,S=0\).
- Phase \(11\) repeats the candidate scan on pair \((V_0,S)\) with target \(b=1-w_j\), always preserving \(U\).

The clock fields after the global phase are \(w,z\), the two inner phase bits, and \(r\). Every combination is a valid address. Prefix pair maps ignore the input bottom bit and reset it, preserving numerical order on the full three-bit chain. Suffix pair maps work separately within each top-bit band. Idle branches are identity.

Start at local \(000\) in every \(x\) block and forbid at the end exactly the states with \(U=V_0=1\) in each block. Let \(A(x)\) be the designated bit of the lexicographically greatest \(w\) with \(V(x,w)=1\), with default zero if none exists. Every full candidate block either leaves the tracked data unchanged or sets it to the target value. The actual start is \((A(x),0,0)\) at the probe layer. The suffix leaves every state entering phase \(10\) with \(V_0=1-A(x)\), while retaining \(U\). The real start finishes at \((U,V_0)=(A(x),1-A(x))\), so the graph is safe. When \(A(x)=1\), the probe is reached. When \(A(x)=0\), the probe has \(U=1\) and its suffix ends with \(V_0=1\), forcing a zero label. The initial reset gives one image state in each \(x\) block. Every later map preserves the blocks, proving full-product rank exactly \(2^n\).

For each active phase write the output as identity plus the appropriate bit differences multiplied by the global and inner phase indicators, total degree at most four in these selectors. Preparation and cleanup differences are affine in the local bits and \(b\). The emission differences have degree at most three on \((D,S,b)\), or degree one for the prefix bottom-bit reset. The only term using \(Q\) is the mismatch update during inner phase two. Its difference from identity is affine in the local bits and \(b\), so this term has degree at most \(4+3+1=8\). The unaltered high state field has degree one. All decoder fields have uniform polynomial-size descriptions. The complement of the designated witness bit also has degree one.

## Complete language and uniform suffix evaluation

For a \(\mathsf P^{\mathsf{NP}}\) computation on \(x\), the witness \(w\) can encode a transcript of its adaptive oracle answers. Put all guessed answers before the rest of \(w\) in lexicographic priority. A guessed yes requires a verified satisfying assignment to the queried formula and a guessed no requires none. Lexicographically greatest feasible answers are the true answers, by induction over successive queries. Make the simulated machine output a designated verified bit of \(w\). These checks define a uniform polynomial-size verifier \(V\).

For a suffix query, at most one current candidate can be partly executed in the current scan. Within each remaining phase of that candidate, apply the idempotent local map at most once. In a partial failure phase, ask whether some remaining \(r\) has \(Q=1\), an existential test on a polynomial-length string. After that partial candidate the rest of the scan consists of whole candidates. Search for the last feasible \((w,z)\) in that interval with existential queries and binary search. Its designated bit determines the final data of the scan, or the previous data is retained if no candidate is feasible. There are at most two scans. The initialization phases are idempotent and require a constant number of additional updates. This gives suffix product evaluation in \(\mathsf P^{\mathsf{NP}}\), and hence the suffix-safe cut.

If \(\mathsf{NP}\subseteq\mathsf{P/poly}\), the oracle algorithm gives polynomial ordinary circuits using the nonuniform circuits for its queries. Conversely a joint cut circuit specializes at the fixed probe clock and local state to a circuit for the complete language. Uniform polynomial-time compilation follows under \(\mathsf P=\mathsf{NP}\) by replacing the NP oracle with a deterministic solver, and evaluating uniformly compiled cuts at the probes implies that collapse.

The guard provides an exact degree bound for the entire transition output. The construction has exponential absolute rank defect, and a lower bound in the polynomial absolute-defect regime still needs another construction.
