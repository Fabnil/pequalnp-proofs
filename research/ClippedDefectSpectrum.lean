import Mathlib

namespace PEqualNP.Research.ClippedDefectSpectrum

/-- A large common interval bounds the displacement between any two slices,
and the shifted upper endpoints of the clipping windows. -/
theorem translated_overlap_bounds {N H l u l' u' P Q : ℤ}
    (width : N - H ≤ u - l)
    (domainP : -P ≤ l ∧ u ≤ N - P)
    (domainQ : -Q ≤ l ∧ u ≤ N - Q)
    (inside : l' ≤ l ∧ u ≤ u')
    (windowWidth : u' - l' ≤ N) :
    -H ≤ Q - P ∧ Q - P ≤ H ∧
      N - H ≤ u' + P ∧ u' + P ≤ N + H := by
  omega

/-- A surviving prefix interval spans every probe strictly above the
left defect margin and weakly below the right defect margin. -/
theorem interior_probe_bounds {N H l u P a : ℤ}
    (width : N - H ≤ u - l)
    (domain : -P ≤ l ∧ u ≤ N - P)
    (probe : H < a ∧ a ≤ N - H) :
    l < a - P ∧ a - P ≤ u := by
  omega

/-- Any probe that can cross a forbidden threshold above twice the defect
is already strictly above the maximal lower clipping endpoint. -/
theorem probe_above_lower_clip {H F a shift lower : ℤ}
    (forbidden : 2 * H < F) (crosses : F ≤ a + shift)
    (shiftBound : shift ≤ H) (lowerBound : lower ≤ H) : lower < a := by
  omega

end PEqualNP.Research.ClippedDefectSpectrum

#print axioms PEqualNP.Research.ClippedDefectSpectrum.translated_overlap_bounds
#print axioms PEqualNP.Research.ClippedDefectSpectrum.interior_probe_bounds
#print axioms PEqualNP.Research.ClippedDefectSpectrum.probe_above_lower_clip
