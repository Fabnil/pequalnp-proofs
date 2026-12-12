# Polynomial strict-critical overwrite with empty uniform-transport carrier

Consider the canonical ordered independent-overwrite core with raw queue length \(w=M+1\) and shortened length \(M\ge4\), where \(M\) is a power of two. Take an affine activity sign with least supported weight \(M\) and missing support at weight \(2M\). Higher sign weights are arbitrary. The appended raw bit is \(J(t)+Cc'+\lambda\cdot y'\), for one quadratic clock \(J\) and the upper output \((c',y')\). Suppose that no full aligned \(M\)-run can take an initially uniform shortened queue of its own sign to a uniform queue of the opposite sign, for either control. Under this explicit structural promise, exact endpoints on binary intervals are uniformly polynomial time, even at variable \(w\).

A sufficient polynomially recognizable condition is that the effective affine residue-slope carrier of [the normalized transport lemma](uniform-transport-vulnerability.md) is empty. Incompatible pure residue feedback also suffices. The stronger no-transport promise stated above is the one used in the argument. Width \(w=3\), where this residue interpolation may not give all slope coordinates, is already covered by the fixed-width compiler.

## Three distinct roles at strict checkpoints

Work in shortened coordinates after a physical letter. The missing lowest raw bit is then determined from the shortened state and the preceding clock. On an active step the shortened queue shifts and appends that recovered bit. On a failure at sign \(e\) it resets to the old control repeated \(M\) times and writes new control \(1-e\).

At the start of a run of sign \(e\) preceded by two complete alternating runs of signs \(e,f=1-e\), consider these three representatives.

- The fixed-\(e\) role starts with control \(e\) and uniform queue \(e^M\). Indeed a fixed-\(e\) path surviving its previous matching run had to enter it uniformly. Its output cannot be uniform \(f\) by the promise. Thus it fails without changing control during the intervening sign-\(f\) run, and locks to \(e^M\).
- The fixed-\(f\) role starts with control \(f\) and the exact output of the immediately preceding sign-\(f\) run from its uniform input \(f^M\). Its shortened queue is nonuniform in \(e\).
- The toggle is the trajectory that had control \(f\) and a wrong head at the first step of the preceding sign-\(f\) run. At the current boundary it has control \(e\) and head \(f\).

Use the checkpoint immediately **after** the first letter of the current run, applying that letter to the listed representatives. This absorbs any late toggle created by a failed matching head during the preceding run: fewer than \(M\) steps remain after that failure, so the next boundary forces exactly the toggle's reset. Any trajectory through the preceding two complete strict runs is therefore at one of the three points.

These points are distinct and ordered \(F_0<T<F_1\). The matching fixed role has control \(e\), while the other fixed role and toggle have control \(f\). The toggle has shortened queue \(e^M\). The opposite fixed path cannot have that queue after the first step: failure gives \(f^M\), and activity could yield \(e^M\) only if its old queue were already \(e^M\), contrary to the promise. The all-\(e\) queue is the appropriate extreme in that control block, giving the claimed order.

Across one more strictly alternating run the induced map on these ordinals is identity. The matching fixed path stays active in that run and has a nonuniform next entry, so becomes the next opposite fixed representative. The opposite fixed path fails without changing control, locks to its uniform input for the next matching run, and becomes the next matching fixed representative. The toggle takes its next first-slot reset.

## True doubles and the full uniform guard

If there is no second supported sign weight, the whole clock is strict and the preceding argument suffices. Otherwise let \(R\ge4M\) be that weight and \(H\) the index of an aligned \(R\)-plateau. Its phase \(E(H)\) is affine and uses the lowest bit. Use the checkpoint in its third run. The checkpoint in its penultimate run is reached by an ordinal identity. From there to the third-run checkpoint of the next plateau, at most \(4M+1\) letters are needed. Thus the exact plateau bridge is an ordered three-state map computable from a bounded window of edge runs. If the two phases agree, all the boundary runs are strict and the bridge is identity.

At a phase flip \(e\to f=1-e\), the true doubled \(f\)-run consists of the old last run and the new first run. Let \(t_0\) be its first time. The fixed-\(f\) path enters at \(t_0\) with shortened queue \(f^M\). The fixed-\(e\) path has a nonuniform \(f\)-queue from its preceding matching run. It therefore locks to the fixed-\(e\) state during the first \(M\) letters. The toggle has control \(f\) and wrong head \(e\) at \(t_0\), resets to control \(e\) and queue \(f^M\), and reaches the second \(f\)-block still with control \(e\).

If the toggle fails during the second \(f\)-block, it coalesces with fixed \(e\). If it does not fail, its entry to that full block was uniform \(f^M\). By the no-transport promise its exit is nonuniform in \(e\). It therefore flips control sometime during the following sign-\(e\) run, and is the toggle at the new checkpoint. On the other hand, if fixed \(f\) fails in the second \(f\)-block, it enters the following \(e\)-run with control \(e\) and wrong head \(f\), so also becomes the toggle at the new checkpoint. In either case a failure by fixed \(f\) during the double prevents injectivity of the bridge.

Injectivity consequently requires fixed \(f\) to pass all \(2M\) head tests. Its first \(M\) shortened emissions must all be \(f\), since they are the heads consumed during the second block. These emissions read raw clock addresses
\[
 t_0-1,\ t_0,\ldots,t_0+M-2 .
\]
At those samples the upper state is \((f,f^M)\), inductively since the entering queue and all tested emissions are uniform. Thus every clock sample in this list equals \((1+C+\Lambda)f\), where \(\Lambda=\sum_i\lambda_i\).

## Long gaps pin the residue vector as well as the scalar

For one fixed local run offset in an \(R\)-plateau, write the physical clock as
\[
 J(RH+Mb+r)=q(H)+S(H)\cdot r+L(H)\cdot b+Q_0(b,r).
\]
The residue \(r\) has \(\log_2 M\) bits. The only \(b\)'s needed for every bridge and its representatives are a constant number of fixed run offsets near its two boundaries. Thus the affine clock label has \(S(H)\) and \(O(1)\) other readouts, including phase and the relevant \(L(H)\cdot b\), and one scalar \(q(H)\). Raw simulations of the necessary representative states use \(O(M)\) letters, without enumerating the chain.

Suppose a full aligned bin of plateau indices lies strictly inside a long identity span. At every even address \(H\) in the bin the phase flips. Let \(b_*=R/M-1\), the old last run. The uniform guard on its residues \(0,\ldots,M-2\) makes
\[
 q(H)+L(H)\cdot b_*+Q_0(b_*,0)=(1+C+\Lambda)(1-E(H)).
\]
Subtract this equation from the sample at each unit residue. All units occur among \(0,\ldots,M-2\) since \(M\ge4\). It forces **every coordinate** of \(S(H)\) to a fixed constant on the even face. The first equation also makes \(q(H)\) affine on that face with its prescribed linear coefficients.

Split \(H=(Y,v)\) into bin index and low offset. Constancy of \(S\) on \(v_0=0\) forces its fixed low linear part to use only \(v_0\) and fixes its high offset. The prescribed affine restriction of \(q\) removes all pure low quadratic terms except those through \(v_0\), and pins the high mixed coefficients on every other low axis. Guess the remaining mixed coefficient on \(v_0\). For a bounded number of neighboring aligned bins, partition the carries of their fixed shifts of \(Y\). Their high addresses have the same free bits in the same positions, so the mixed slope differences are fixed. The residue vector in every bin is now constant except for its parity column. Enumerate the \(O(1)\) scalar and other affine origin values per bin. The equations for the neighboring high scalars have the same pure high quadratic part and reduce to affine equations plus one quadratic. All reconstructed low bridge profiles now have a constant number of affine form readouts, independent of \(w\): parity encodes the entire residue vector and two affine readouts encode the scalar restrictions on the two parities.

## Consecutive bridges and the endpoint

An event is a nonidentity plateau bridge, indexed by its old plateau. For two consecutive events a bounded number of plateaus apart, enumerate their common high carries, the \(O(\log w)\)-bit residue profiles and the constant number of scalar bits. Compute the exact bounded window of maps directly. This tests bounded rank-one windows and the existence of an individual nonidentity.

For two separated consecutive events, choose aligned bin size \(D\) with \(8D\le t-s<16D\) for their source indices \(s<t\). Enumerate the bounded relative bin positions and one full interior reference bin away from the endpoints. For a sufficiently large fixed separation threshold the reference always exists and lies in the identity span. Reconstruct the bins as above. On each branch the event sets in each bin are fixed functions of the low offsets, with a constant affine profile at each of two consecutive addresses. For an interior pair split its binary carry and enumerate the two profiles. The pair condition becomes affine. A bin seam uses its two fixed origin or terminal labels. Hence compute a bin's exact first and last events by affine feasibility and binary bounds. The left endpoint must be the last event in its bin, the right the first in its bin, and all full intervening bins event-free. Their exact event maps are then known. Their literal low offsets and the external query bounds impose only affine high-coordinate cases. This proves polynomial feasibility of prescribed consecutive-event types. No clipping argument multiplies branch lists for different residue profiles.

An individual rank-one bridge is a reset. A pair of consecutive rank-two events is a reset if the second merges the two-image of the first. Find the latest such reset by the bounded and separated tests and binary search. Thereafter all nonidentity maps transport the surviving two-point image in order. The first remaining event sends the current ordinal into its two-image, and the last decodes that image ordinal. If there is no reset, use the original starting ordinal. This evaluates the plateau product exactly.

A raw query prefix can be processed until a local checkpoint after two complete strict runs, in \(O(M)\) raw letters, allowing an intervening seam when needed. Skip strict checkpoint identities to a convenient complete plateau checkpoint, and use the bounded seam bridge where necessary. At the end skip the strict identities in its partial plateau and simulate the last partial run, or the bounded seam fragment if ending before its first canonical checkpoint. If the query contains too few complete plateaus for a plateau product, the same local procedure applies to each of its at most constantly many strict portions and seams. A queried raw input is valid for the shortening after its first physical letter. This gives exact clipped interval evaluation, with polynomial running time in the clock description and address length.

The compiler, including its pinning and boundary arguments, is proved in text.
