# Persistent complementary rank three near the exact raw length

Take strictly alternating runs of length \(L=2^k\ge4\), raw queue length \(w=L-1\), one control bit, and zero taps. For a run of sign \(e\) write \(f=1-e\). The scalar clock in each run is only required to satisfy the following four tests at its low slots:
\[
J(0)=J(1)=e,\qquad J(2)=J(L-1)=f.
\tag{1}
\]
Its other scalar values can vary arbitrarily between and within runs. Then the clock and its bitwise complement both preserve three distinct physical trajectories through arbitrarily many aligned runs. This includes jointly quadratic clocks with growing high-to-low mixed rank. Thus a rank-three product in a long interior does not by itself pin most of the fine profile of a near-exact long run.

## Exact symbolic trajectories

At the end of a run let \(L\) denote the locked fixed-opposite-control trajectory, \(K\) the late retry with the wrong head for the following run, \(E\) the early trial starting at the uniform state at layer one, and \(D\) the uniform old-matching-control trajectory that survives the full run. The names are [the \(w=L-1\) special case of the four raw routes](strict-long-medium-opposite-low.md). Distinct late retries are represented at the checkpoint immediately after the first letter of the following run, where they have merged to the same reset point.

In the original clock (1), \(D\) survives because its first emitted bit is \(e\), the only new bit tested in its first run. Route \(E\)'s entering head at the next sign is the emission of slot one, equal to \(e\). Thus \(E\) merges with \(K\) at the next first step. Route \(L\) ends with control \(f\) and all its queue bits \(f\), because the last scalar is \(f\). The terminal \(D\) has control \(e\) and entering head \(e\). At the next sign-\(f\) run the old \(L\) starts uniform with matching control and gives \(D\). The old \(K\) starts its early trial at slot zero, survives with its first emitted bit matching, gives \(E\), and hence again has the normalized \(K\) output. The old \(D\) has the wrong first head and opposite control, giving \(L\). At every first-letter checkpoint these three points are distinct: \(L\) retains matching control \(f\), and \(D\) and \(K\) both output control \(e\) but have uniform upper queues \(e^{w-1}\) and \(f^{w-1}\), respectively.

In the complementary clock the first four specified samples become \(f,f,e,e\). Route \(D\) fails at its last slot and gives \(K\). Route \(L\) ends with control \(f\) and queue \(f^{w-1}e\); at the following \(f\)-run it therefore fails at slot \(w-1>1\) and gives \(K\). The old \(K\) starts the early trial at slot zero, whose emitted first bit is wrong; this forces lock \(L\) at the last raw slot. The old \(E\) ends with first heads \(f,e\), by slots one and two. At the next matching run it fails at slot one and follows \(E\) again. The three normalized outputs are distinct: \(K\) changes control at the first step, while \(L,E\) have the same matching control and good first head, but different second heads, which remain distinct under that active step. Each map therefore permutes the three realized route names from one checkpoint to the next. Sorted physical ordinals are preserved because the maps are nondecreasing.

For a jointly quadratic example, let \(H\) index the runs, \(u\) be the low slot address, and put
\[
J(H,u)=H_0+u_1+\sum_{i=2}^{k-1} A_i(H)u_i,
\qquad \sum_{i=2}^{k-1}A_i=0.
\]
The affine forms \(A_i\) can have rank \(k-3\) when there are enough high bits. All four tests in (1) hold for every \(H\), including at the last slot since the mixed forms sum to zero. Thus even high-dimensional fine profiles can preserve both complementary rank-three products over the entire word. The same construction can add a constant color chosen by much higher phase bits on each long segment. The proof is textual.

## Exact alignment issue at a supported-double plateau

For the supported-double sign with least weight \(M\), the strict interior of a remote phase plateau consists of alternating runs of length \(L=2M\), but their raw starts are offset by \(M\) from the alignment of the general quadratic clock. Reindexing a plateau interior by \(s=t+M\) removes this offset from its sign: writing \(h=\log_2L\), one has \(s_{h-1}+s_h=1+t_h\). For the feedback, however, write \(t=LH+r\) and \(p=r_{h-1}\). Then the physical high run address becomes \(H+p\) and the physical low address is \(r\oplus M\). Unless the feedback has extra structure, the resulting polynomial need not retain degree two. For example, the physical affine coordinate \(s_{h+2}\) becomes \(H_2+pH_0H_1\), of degree three when the three inputs are free. Hence substituting translated addresses into an aligned quadratic-clock endpoint theorem is not a direct reduction.

On any fixed increment-carry stratum of \(H\), the translation does preserve degree two. Indeed \(H+1=H\oplus m\) for a fixed mask \(m\), so exchanging high addresses adds a fixed-mask derivative of the pure high quadratic (affine), and a fixed low affine correction from the mixed part. Selecting the correction by \(p\) keeps degree at most two. The different carry strata are interleaved in numerical order, however. Independent execution on the strata would reorder the transition word. To extend the isolated strict solver, one needs either an algorithm that keeps the unshifted physical clock and accepts shifted run boundaries, or an exact ordered composition across all these carry cases. Combining such a solver across remote phase seams further requires parameter-retaining pair certificates at the plateau level.
