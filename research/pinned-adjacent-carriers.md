# Consecutive events after pinning a clock with affine carrier tags

Consider a bounded number of aligned bins, with common free high parameters \(G\). Inside each bin there is a fixed-length affine label in the low address \(u\), and a fixed number of tags \([Tu+VG=c_j]\). The matrices \(T,V\) are common. Constants may differ by bin and tag. Assume the ordinary affine label offsets have been fixed. The event and its exact type are functions of the two adjacent complete labels, indexed by the earlier position.

There is a polynomial list of affine conditions certifying prescribed consecutive event types with binary bounds in these bins. The high variables stay available for other constraints. A fixed quadratic whose affine restrictions to its two parity classes are known can be represented by those two affine readouts and the parity bit.

## Endpoint candidates

Split an adjacent pair by its raw carry; handle the seam of a bin separately. Both label requirements reduce to affine equations. Prescribe the event type by choosing the labels and tags of its two positions. True tags give equations. For each false tag select one violated row, producing an affine fibre of low addresses with right-hand side affine in \(G\).

In an actual consecutive pair with endpoints in separated bins the left endpoint is maximal in its own such fibre, and the right endpoint minimal. Any competitor toward the gap would violate consecutiveness. These extrema are affine in \(G\) on the fibre's feasibility branch: perform lowest-pivot elimination and set all free low bits to ones or zeros. Candidate lists are polynomial without sparsity of the raw endpoint bits.

## Positive tags

To forbid events having a positive tag, choose a witnessing tag, its role (source or receiver), and the ordinary affine profile at its address. There are constantly many choices. One true tag fixes \(Tu+VG\). For a specified carry or borrow, both tag lists and the other ordinary profile follow by applying their linear maps to the known XOR mask. Thus the allowed carries form a fixed subset of bit positions. The witnessing endpoint lies in one affine fibre. Shift the numerical bounds by one if it is the receiver.

The [affine decision-list avoidance lemma](affine-decision-list-avoidance.md) forbids all those carries together with the affine-valued bounds. Intersect the lists for the constantly many profile, role, tag and bin choices. Handle bin seams explicitly.

## All tags false

In each bin let \(D\) be the baseline event set with both lists of tags false. It is independent of \(G\), so its extrema are computable by affine feasibility on the carry slices. A clipped suffix in the left bin contains an occurrence of \(D\) exactly when it contains its fixed maximum. A clipped prefix in the right bin uses its fixed minimum. Each full interior bin contributes a fixed witness if \(D\) is nonempty. Split on these comparisons to the affine-valued endpoints. If there is no baseline witness, there is no all-false event. Otherwise take one of these witnesses. Absence of an all-false event there means some tag holds at one of its two known positions. This pins \(VG\) to one of a fixed list of values.

After fixing that vector, all tags in these bins are fixed functions of the low offset. The actual all-false event sets are fixed too. Compute their extrema and test the corresponding clipped suffixes, prefixes and full bins. To test occurrence on a carry slice, enumerate the ordinary profiles and select one violated row per false tag, then solve an affine system. Seams are fixed-position events and are checked explicitly. The construction does not combine separately branching avoidance tests over an increasing number of carry positions.

This handles positive creation and suppression in the same clock. The hypotheses about common high coordinates and fixed ordinary labels are needed.
