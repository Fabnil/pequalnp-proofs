import Mathlib

namespace PEqualNP.Research.PairedPeaksRouting

def clip (lower upper state : ℤ) : ℤ :=
  max lower (min upper state)

theorem clip_lt_iff_of_lower_lt (lower upper state threshold : ℤ)
    (below : lower < threshold) :
    clip lower upper state < threshold ↔ upper < threshold ∨ state < threshold := by
  simp [clip, max_lt_iff, min_lt_iff, below]

/-- Under safety and forcing, a high probe and high start force exactly one of the
prefix and suffix upper clipping endpoints to fall below the threshold. -/
theorem paired_peaks_routing
    (preLow preHigh postLow postHigh start probe threshold : ℤ) (label : Prop)
    (safe : clip (max preLow postLow) (min preHigh postHigh) start < threshold)
    (backward : label ↔ clip postLow postHigh probe < threshold)
    (forward : label → clip preLow preHigh start = probe) :
    (probe < threshold → label) ∧
    (threshold ≤ probe → start < threshold → ¬ label) ∧
    (threshold ≤ probe → threshold ≤ start →
      (label ↔ postHigh < threshold) ∧ (¬ label ↔ preHigh < threshold)) := by
  have lower : max preLow postLow < threshold := (max_lt_iff.mp safe).1
  have preBelow : preLow < threshold := lt_of_le_of_lt (le_max_left _ _) lower
  have postBelow : postLow < threshold := lt_of_le_of_lt (le_max_right _ _) lower
  have fullChoice :
      preHigh < threshold ∨ postHigh < threshold ∨ start < threshold := by
    have choice := (clip_lt_iff_of_lower_lt _ _ _ _ lower).mp safe
    rw [min_lt_iff] at choice
    tauto
  have prefixBelow :
      clip preLow preHigh start < threshold ↔ preHigh < threshold ∨ start < threshold :=
    clip_lt_iff_of_lower_lt _ _ _ _ preBelow
  have suffix : label ↔ postHigh < threshold ∨ probe < threshold :=
    backward.trans (clip_lt_iff_of_lower_lt _ _ _ _ postBelow)
  refine ⟨fun h => suffix.mpr (Or.inr h), ?_, ?_⟩
  · intro high low accepts
    have drops := prefixBelow.mpr (Or.inr low)
    rw [forward accepts] at drops
    exact (not_lt_of_ge high) drops
  · intro highProbe highStart
    have pos : label ↔ postHigh < threshold := by
      simpa [not_lt_of_ge highProbe] using suffix
    refine ⟨pos, ?_⟩
    constructor
    · intro rejects
      have notPost : ¬ postHigh < threshold := fun h => rejects (pos.mpr h)
      exact fullChoice.resolve_right fun h => h.elim notPost (not_lt_of_ge highStart)
    · intro preDrop accepts
      have drops := prefixBelow.mpr (Or.inl preDrop)
      rw [forward accepts] at drops
      exact (not_lt_of_ge highProbe) drops

end PEqualNP.Research.PairedPeaksRouting

#print axioms PEqualNP.Research.PairedPeaksRouting.paired_peaks_routing
