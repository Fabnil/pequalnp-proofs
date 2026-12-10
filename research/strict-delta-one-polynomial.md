# Uniform polynomial evaluation for w=M−1

In the canonical independently overwritten queue, let \(w=M-1\) for the least supported affine sign weight \(M\), a power of two. With arbitrary fixed taps, higher sign weights, and quadratic clock rank, exact trajectories on binary intervals are uniformly polynomial-time computable. The result for unit control tap is proved in [the real-double compiler](control-one-real-doubles.md). This note supplies its replacement scalar pin for zero control tap, and checks that the remaining arguments apply unchanged. The very small widths are already covered by the fixed-width results.

## The zero-control two-run guard

Take two successive strict singleton runs with opposite signs, indexed \(i,i+1\), and \(C=0\). Let \(d_i\) be the bit indicating that the uniform matching-control trajectory passes its entire run. Equivalently its first emitted bit equals the run sign, since that bit is tested at the last slot. Let
\[
 \eta_i=J(iM+1)+J(iM).
\]
The affine bit \(\eta_i\) is the difference of the first two raw clock values. The early route \(E_i\) starts from the uniform opposite-control queue at layer one. Its first emitted bit is its head on entry to the next run. The feedback upper queues for the measurement of \(d_i\) and this first head are equally uniform, with controls differing. Since \(C=0\), the first head of \(E_i\) has the next run's sign exactly when \(\eta_i=d_i\). This is necessary for \(E_i\) to differ from the late route \(K_i\) at the normalized checkpoint after the first letter of the next run.

Here is the transfer through run \(i+1\), with distinct output route names understood before any further coincidences. The old late route \(K_i\) fails its first head. If \(d_{i+1}=0\) it therefore reaches the lock \(L_{i+1}\); if \(d_{i+1}=1\) it reaches the successful early trial \(E_{i+1}\). The old lock \(L_i\) reaches \(K_{i+1}\) whenever \(d_{i+1}=0\). Its first \(w-1\) heads have the receiving sign, and it either fails on its last original head, or on its first append at the last slot. If \(d_{i+1}=1\), \(L_i\) reaches \(D_{i+1}\) when uniform and \(K_{i+1}\) otherwise. An old \(D_i\), when present, has the opposite control in the receiving run. With \(d_{i+1}=0\) it always reaches the lock, even if initially uniform. These claims use \(C=0\), so uniform matching and opposite trials have the same first append.

If \((d_i,d_{i+1})=(0,0)\), only \(E_i\) can supply a third output beside \(L_{i+1}\) and \(K_{i+1}\). It must reach an \(E_{i+1}\) distinct from \(K_{i+1}\), and must itself be distinct from \(K_i\). If \((d_i,d_{i+1})=(1,0)\), the same necessity holds, since \(D_i\) and \(K_i\) both reach \(L_{i+1}\), while \(L_i\) reaches \(K_{i+1}\). Finally if \((d_i,d_{i+1})=(0,1)\), there is no \(D_i\) and all incoming controls are the receiving matching control. The lock cannot occur: a first-head failure starts a successful early trial, and later failures go to \(E_{i+1}\) or \(K_{i+1}\). To have rank three requires all of \(D_{i+1},K_{i+1},E_{i+1}\), and requires \(E_i\) distinct from \(K_i\) to supply a third input.

Consequently a rank-at-least-three bridge imposes
\[
 (d_i,d_{i+1})\ne(1,1)
 \quad\Longrightarrow\quad
 (\eta_i,\eta_{i+1})=(d_i,d_{i+1}).
\]
The implication tolerates every full and prefix uniformity flag. It only uses existence of the distinct \(E\) role, not its position relative to the lock.

## Scalar pin on any full mark-free singleton cube

Use the padded ordered route lists and mark their bridges of rank at most two, as in the [strict singleton compiler](control-one-strict-singletons.md). In a full aligned reference cube of mark-free bridge addresses, each receiving slot \(i\) with \(\eta_i=1\) has \(d_i=1\). If the affine fibre \(\eta=1\) is nonempty, it has codimension at most one. On it \(d\) is prescribed constant. Comparing coefficients requires the fixed polar part to vanish on that fibre's direction, fixes every mixed slope on the direction, and leaves at most one binary extension. Guess the affine offset of \(\eta\), the extension and the high scalar value at one representative. If \(\eta\) is identically zero, the displayed implication forbids every transition of \(d\) within the reference cube. Thus \(d\) is constant on the whole cube. Guess its bit and pin directly.

Since \(d\) is the initial-slot scalar \(q\) plus an affine function of phase, these tests reconstruct \(q\) with known low slopes and at most two low polar directions. They have the same resource bounds as the unit-control pin. In particular the mixed slopes for a fixed inner-run cube in a plateau have only a constant-size possible list when the actual bridges preserve rank three through that cube. This list is computable from its fixed pure low part and the two possible affine origins for \(\eta\). The high scalar origin affects only the value test and adds no possibilities for the low slope vector.

## Use the same real-double compiler

The remainder of the strict singleton proof uses only a polynomial full-cube pin with constant residual polar rank, not the form of the unit-control guard. The same large-gap reconstruction, affine grammar with adjacent-label seams, and concrete first or last marked-image evaluation therefore prove uniform polynomial pointwise evaluation for zero control too. The symbolic clipped mark-free argument likewise only needs that full-cube pin. A largest aligned subcube in a prefix or suffix fixes all its low directions, and the remainder is contained in one translate needing one additional mixed coefficient. The pair-merger and conditional pair-transport certificates for symbolic strict pieces retain their bounded number of branch choices.

At compulsory even doubles the [real-double guard](real-double-guard.md) is valid for both controls. In a long macro mark-free bin it pins the plateau scalar and restricts the fine residue-slope vector to a two-point set on the even face. For each even plateau in the bin, a full aligned quarter of its inner strict runs also preserves three distinct trajectories. The zero-control full-cube pin just proved makes the low inner-run mixed slopes belong to a fixed finite set there; the remaining top two coefficients add only a fixed factor. The whole affine coarse-run slope image has bounded dimension. Thus exactly the same high-bin reconstruction, exact pointwise macro tables, short symbolic rank-one windows, and long consecutive-mark tests of the real-double compiler apply.

This gives deterministic polynomial exact trajectories for both values of the control tap and every affine sign pattern in the narrow \(w=M-1\) scale. The argument is textual. The [local raw replay](check-delta-one-guards.py) tests the zero-control two-run implication and the real-double guards independently on raw trajectories; it does not replace the symbolic analysis.
