# Hard endpoint synthesis in a width-128 clock

There is a family of jointly quadratic physical width-128 independent-overwrite decoders with least supported sign weight four for which the following problem is NP-complete. Choose the high parameter so that the actual trajectory from raw state 64 at the start of its block reaches raw state 64 at a specified affine cutoff. The cutoff's position in the block depends affinely, bit by bit, on the parameter. Evaluation with a supplied parameter is polynomial time for this family. The construction uses a local change from two virtual identity bridges to one physical rank-two bridge, and a two-ordinal invariant that survives ordinary rank losses.

Use the affine-pair encoding of three-colourability, with conditions \((\ell_i(a),m_i(a))\ne(0,0)\) for \(0\le i<k\). Every vertex has a nonzero pair of colour bits, and every edge has the nonzero XOR pair of its endpoint bits. Use an abstract clock \(T=(a,x,y)\) where \(x_i\) is in decreasing significance order and \(y_i\) increasing. Put
\[
\beta_i(T)=x_i+m_i(a)+y_i,\qquad
Q(T)=\sum_i (\ell_i(a)+\ell_{i-1}(a))\beta_i(T),\qquad \ell_{-1}=0.
\]
At a flagged source \(\beta(T)=0\), its scalar bit is zero. After a nonsentinel increment, letting \(j\) be the first zero of \(y\), one has \(Q(T+1)=\ell_j(a)\). This follows by telescoping the flipped low prefix of \(y\).

## One actual quadratic clock

Use four physical plateaus per abstract address. Write \(t=R(4T+s)+8v+r\), with two bits in \(s\), three in \(r\), and at least \(k+3\) bits in \(v\), so \(R\) is a power of two. Let \(v_*\) denote one coordinate distinct from \(v_0,\ldots,v_{k+1}\). Set all feedback taps, including the control tap, to zero, and use
\[
\begin{aligned}
B(t)&=1+s_0+s_1+r_2,\\
J(t)&=Q(T)+s_1(r_1+r_2) + \sum_i\beta_i(T)(v_i+v_*)\\
    &\quad +(1+s_0)(v_k+v_*)+(1+s_1)(v_{k+1}+v_*).
\end{aligned}
\]
The physical appended bit is \(J(t)\). For old control \(c\), head \(u\), and activity \(A=1+u+B\), the new control is \(Ac+(1+A)(1+B)\) and each of the five remaining queue outputs is \(Aq+(1+A)c\) for its corresponding shifted old bit \(q\). Thus all outputs are jointly quadratic in actual clock and state bits. The upper map is ordered and the appended bit is constant across each letter, so each letter is nondecreasing on the full numerical chain. The first sign weight is four and the next is \(R\), which may be exponential in \(k\) while its binary description has length \(O(k)\).

The coarse forms \(v_i+v_*\) are independent since coordinate \(i\) occurs only in the \(i\)-th form. They all have even Hamming weight. The only flagged plateaus are therefore \(s=3\) with \(\beta=0\). Every nonzero coarse slope agrees with zero coarse slope on the first and last eight raw feedback samples. The virtual writer replaces the zero slope by a nonzero even-parity slope. In an ordinary or virtual plateau a control-stable path whose first residue block matches sees its first coarse discrepancy at residue zero. Consequently the fixed-size normal track tables depend only on the residue label and the common edge samples, as in the [physical ghost analysis](width128-ghost-creation.md).

Each flagged source plateau has an ordinary predecessor at \(s=2\) with phase zero and residue label \(r_1+r_2\). The flagged writer at \(s=3\) has phase one and the same residue label. Its following receiver lies at \(s=0\) of \(T+1\), is ordinary with the same phase one, and has residue label equal to the single bit \(Q(T+1)\). Thus these three consecutive physical plateaus implement the ghost pattern, using either of its two possible receiver colours:

| Receiver bit | Incoming canonical states | Final canonical states | Virtual outputs | Physical outputs |
| --- | --- | --- | --- | --- |
| 0 | \((0,60,124)\) | \((0,64,126)\) | \((0,64,126)\) | \((0,0,64)\) |
| 1 | \((0,60,124)\) | \((31,79,127)\) | \((31,79,127)\) | \((31,79,127)\) |

For bit zero both surviving ideal queues fail in the receiver at head slot eight (first wrong emission residue two), retiring to fixed zero and toggle. For bit one they fail at head slot six (first wrong emission residue zero), retiring to toggle and fixed one. The virtual writer already sends them to those latter tracks. The first fixed-zero trajectory follows its normal track in both versions. The table can be replayed by the same width-128 ghost code, using right residue labels zero and one.

## Affine cutoff

The sentinel abstract address in one candidate block is \(x=m(a)+1^k,y=1^k\); its bits are affine in the candidate. At any other flagged source let \(j\) be the first zero of \(y\). In reversed-significance \(x\), the source's \(x\)-field first differs from the sentinel at coordinate \(j\), and is smaller precisely when \(m_j(a)=0\). The receiver stays in the same \(x\)-field because this carry terminates within \(y\), so both its address and the entire writer-receiver window precede the cutoff. Since \(Q(T+1)=\ell_j(a)\), a created ghost event before the sentinel is exactly a pair failure \(m_j(a)=\ell_j(a)=0\). Conversely any pair failure produces such an earlier source by choosing \(y\) with first zero at \(j\) and setting \(x=m(a)+y\). No earlier flagged source has \(y=1^k\); that would itself be the sentinel.

Thus a parameter avoids all earlier created events exactly when it gives a valid three-colouring. A certificate is the candidate's explicit list of colour bits. It has polynomial length and can be checked by evaluating the affine pairs. A second polynomial verifier works directly with any clock of this four-stage format in which the affine flag equations imply \(Q(T)=0\). After fixing the candidate, branch on the first zero in the increment and on the first differing bit of the cutoff comparison. Each branch is an affine system. On its solution space, the sole extra condition \(Q(T+1)=0\) is one quadratic after affine substitution. An empty solution space and the constant-one quadratic are the only two cases with no event in the branch. There are polynomially many branches. All displayed output polynomials and the cutoff take polynomial space to write down.

## Actual endpoint

Use the image immediately after stage \(s=0\) as the checkpoint at each \(T\). Stage 0 is ordinary and has phase one at every address. Ordinary same-phase consecutive plateaus preserve all canonical ordinals because already retired trajectories remain in their fixed or toggling track. The normal cross-phase tables and the flagged three-plateau table give the following complete checkpoint-to-checkpoint cases:

| Source type at \(T\) | Ordinal action from the checkpoint at \(T\) to the one at \(T+1\) |
| --- | --- |
| Ordinary, \(Q(T)=0\) | \(012\) |
| Ordinary, \(Q(T)=1\) | \(011\) |
| Flagged with \(Q(T+1)=1\) | \(012\) |
| Flagged with \(Q(T+1)=0\) | \(001\) |

In the ordinary colour-zero case, the images successively are \((0,64,126),(0,48,96),(0,60,124),(28,76,126)\), and the three internal ordinal bridges are identities. In the ordinary colour-one case the images are \((31,79,127),(1,63,127),(1,51,99),(3,67,127)\), with internal bridges \(122,012,001\). These compose to \(011\), followed by a same-phase identity. In the flagged cases, the first two internal bridges are the colour-zero identities, and the earlier flagged table gives the continuation directly to the next checkpoint.

Every checkpoint action preserves \(\{0,1\}\) and fixes \(0\). Only the created event takes \(1\) to \(0\). At the first raw step of the block, initial state 64 has control one and all-zero queue. The initial sign is one, so this state fails immediately and retires to the toggling track. Its first checkpoint ordinal is therefore 1. The endpoint is immediately after stage 0 of the sentinel. This sentinel has \(Q=0\), so its ordinals 0 and 1 have raw states 0 and 64. Induction at the checkpoints now proves that the actual endpoint is 64 precisely for a valid three-colouring and 0 otherwise. This monitor explicitly survives the ordinary rank-two action \(011\); deciding whether the full product keeps rank three would be a different reduction.

[Deterministic replay](check-physical-ghost-avoidance.py) checks the complete 128-state local tables at the flagged sources of a two-test instance and evaluates each actual endpoint separately by direct composition of the raw letters. [Replay output](physical-ghost-avoidance-replay.log)

[Lean](GhostReceiver.lean) checks both receiver colours and the two ordinary macro actions on the displayed canonical states. The fixed representative coarse slope is \(v_0+v_1\) for a nonzero even-parity class. The retirement argument explains why all nonzero even-parity slopes give the same relevant outputs. [Axiom audit](ghost-receiver-audit.log)
