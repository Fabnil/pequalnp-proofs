import Mathlib

namespace PEqualNP.Research.AdjointPrefixCut

/-- The reverse threshold orbit, clamped upward to the probe, lands at a safe
start for the given suffix and reaches the probe exactly on acceptance. -/
theorem safe_clamped_preimage {α β : Type*} [LinearOrder α] [Preorder β]
    {g : β → α} {f : α → β} (h : GaloisConnection g f) (q : α) (threshold : β) :
    threshold ≤ f (max q (g threshold)) ∧
      (max q (g threshold) = q ↔ threshold ≤ f q) := by
  refine ⟨(h _ _).mp (le_max_right _ _), ?_⟩
  constructor
  · intro eq
    exact (h _ _).mp (eq ▸ le_max_right q (g threshold))
  · intro accepted
    exact max_eq_left ((h _ _).mpr accepted)

end PEqualNP.Research.AdjointPrefixCut

#print axioms PEqualNP.Research.AdjointPrefixCut.safe_clamped_preimage
