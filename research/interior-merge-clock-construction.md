# Batched full-row tests with an interior merge

The [elementary row scan](nonexpansive-empty-row-clock.md) works when a letter can read only a part of a row. Batching improves the defect when an address can test complete rows.

When \(d\ge B\), the defect can be reduced to \(O(\sqrt{mB/d})\) for \(B\le d\le mB\). Split the rows into \(M=\lceil m/\lfloor d/B\rfloor\rceil\) chunks of at most \(\lfloor d/B\rfloor\) complete rows. Group these chunks into \(r=\lceil M/k\rceil\) blocks, with \(k=\lceil\sqrt M\rceil\) chunks per block and empty padding. Let \(s\) count the chunks in that block containing an empty row. One slot detects this for one chunk and shifts by one. Use the following block actions:
\[
 A_s(x)=x+\mathbf1[x-s\le a-2],\qquad
 B_s(x)=x-\mathbf1[x+s\ge a+1].
\]
They are respectively down–left merge–up and up–right merge–down conjugations with excursion size \(s\le k\).

Put \(K=k+r\), \(N=100K\) and use the public start interval \([K,a-1]\). After the \(A_s\) blocks its upper endpoint is \(a-1+p\), where \(p\) is at most the number of failing blocks \(s\ge1\). It is positive exactly when some block fails. The lower endpoint remains below \(a\), by the displacement bound \(r\) and the choice \(a=N/2\). Since a nonexpansive monotone map sends every interval to an interval, the probe is reached exactly when some block fails. Each failing \(B_s\) block decreases any current state at least \(a\) by one. Thus the largest actual start ends below \(a\), using the \(p\) bound. The probe stays at \(a\) when every block has \(s=0\). This gives safety and the same forced labels. Starting on the protected interval \([K,N-K]\), endpoint displacements before any block stay within \([-r,r]\), leaving room for the \(k\)-slot excursions. Each merge loses at most one rank there. The protected interval argument with \(r\) blocks per scan and \(k\) slots per block proves defect at most \(2K+2r\) and horizon \(O(M)\). As before \(a=N-K\) with a final up ramp implements the singleton top forbidden state for only \(K\) extra defect.

In particular, the interior construction at \(d=B\) meets the order of the [sparse degree bound](interior-sparse-degree.md), since exact degree \(mB\) demands \(H=\Omega(\sqrt m)\). On square tables with \(d=1\), that bound requires \(H=\Omega(m)\) for an interior probe and the [elementary row scan](nonexpansive-empty-row-clock.md) attains \(H=O(m)\) with an interior probe if the anchors stay near the center and the forbidden interval is \([a,N]\).
