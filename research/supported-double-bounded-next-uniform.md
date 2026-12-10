# Uniform supported-double packets with bounded next phase scale

Consider the canonical independent-overwrite core with raw queue length \(w\), shortened length \(n=w-1\), and affine activity sign with least supported weight \(M\). Assume \(M<n<2M\) and that weight \(2M\) is supported. Let \(R'>2M\) be the next supported weight if there is one. If \(R'=O(w)\), exact endpoints on binary intervals are uniformly polynomial time for every value of \(\delta=2M-n\). In particular this closes the nearby higher-scale branch even at \(\delta=1\).

## A doubled run followed by two true singleton runs

In a plateau of length \(R'\), each aligned \(4M\) portion has signs \(e^M f^{2M} e^M\), where \(f=1-e\). The phase between successive even and odd \(R'\)-plateaus flips. In their pair, the final central double of the old plateau is therefore followed by a true short \(e\)-run of length \(M\) and then a first letter of sign \(f\). The old last and new first runs at that boundary do not coalesce. Call \(a\) the start of the final old central double.

The central run, followed by its first opposite letter, has the [four-route cover and complementary rank bound](width-thirty-two-central-double.md#a-central-double-run-at-any-shortened-length-below-2m). Write \(L\) for the lock, \(K\) for late retries, \(E\) for the early survivor from uniform shortened state \((e,f^n)\) at central layer \(\delta\), and \(D\) for the uniform old-control-\(f\) trajectory when it stays active throughout the central run. A failure of that uniform trajectory is included in the retry or lock routes. If \(D\) occurs, its first append must be \(f\), because that output is tested at head slot \(n<2M\). At the prespecified uniform state this is one affine scalar condition \(q(G)=A(G)\) for the pair's high scalar.

Suppose this condition fails. To retain rank at least three, all of \(L,K,E\) must remain distinct. Late retries enter the short \(e\)-run with control \(e\) and wrong head \(f\). They reset at its first step, receiving control \(f\) and shortened queue \(e^n\). If \(E\) fails anywhere in that short run, it undergoes the same control change and uniform reset. Fewer than \(M\le n\) shifts remain, so both \(K\) and \(E\) enter the next sign-\(f\) step with control \(f\) and wrong head \(e\), and merge in its reset. Thus rank at least three in the whole pair, when \(D\) is absent, forces \(E\) to pass the complete short \(e\)-run.

## The early survivor pins nearly the entire fine vector

There are exactly \(n\) central shifts left from \(E\)'s uniform state at layer \(\delta\). The first \(M\) outputs of that active continuation become exactly the first \(M\) heads consumed in the following short run. All must therefore equal \(e\). Its prescribed intermediate top state is \((e,f^{n-j}e^j)\) for emission \(j\). On the raw samples its required scalar has the form
\[
 e+Ce+\Lambda f+T_j,
\]
where \(\Lambda\) sums the queue taps and \(T_j\) sums the taps of the last \(j\) shortened positions. Hence differences depend only on fixed suffix tap sums, independently of the phase and control offset. These \(M\) shortened emissions use raw slots
\[
 a+\delta-1,\ldots,a+\delta+M-2 .
\]
The interval of \(M\) consecutive raw slots contains an aligned \(M/2\)-slot subcube for \(M\ge2\). Comparing its origin and unit offsets pins the first \(\log_2 M-1\) fine high-low coefficients of the paired clock, because every comparison lies in that common cube and the pure low polynomial is fixed. Denote the resulting affine coefficient condition by \(S\).

The physical packet therefore satisfies
\[
\operatorname{rank}(P_G)\ge3\quad\Longrightarrow\quad q(G)=A(G)\ \text{or}\ G\in S.
\]
The full pair still satisfies the central-double complementary promise since its central double and next opposite step lie inside it. Its ordinary affine profile consists of the phase and the \(\log_2(2R')\) mixed coefficient bits. On \(S\) only constantly many remain unfixed when \(R'=O(w)\). For the violation branch, any failed row of \(S\) in a full clean bin gives a codimension-at-most-one face pinning the scalar. The [guard-pinned parametric solver](strict-medium-uniform-paired-guard.md#parametric-reference-interpolation) applies verbatim, using the exact direct raw map of each \(O(w)\)-length packet. This proves the claim.

## Consequence at the raw exact-length boundary

At \(\delta=1\) one has \(w=2M\). The preceding algorithm covers \(R'<16w\). If the next weight is absent or at least \(16w\), an aligned \(16w\)-slot packet fixes that higher phase and contains an interior sequence of six complete alternating true runs of length \(w\), up to its endpoint fragments of length \(M\). The [complementary exact-raw packet theorem](exact-queue-length-polynomial.md#complementary-rank-drop-for-exact-raw-packets) gives rank at most two for one complementary copy of those runs. The aligned packet's pure high scalar complements every feedback sample in them, and its \(O(\log w)\) affine profile has polynomially many values. Thus the forced-rank-two packet compiler evaluates this distant case in polynomial time. Together these two branches cover all higher supports at \(\delta=1\). The proof is textual.
