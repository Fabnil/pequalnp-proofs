import Mathlib

namespace PEqualNP.Research.PuncturedAffineFlags

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

def puncture (hole : Set P) (flat : AffineSubspace k P) : Set P := (flat : Set P) \ hole

/-- The affine hull of a punctured flat gives a canonical flat for the same set. -/
theorem puncture_span (hole : Set P) (hidden : AffineSubspace k P) :
    puncture hole (affineSpan k (puncture hole hidden)) = puncture hole hidden := by
  have inside : affineSpan k (puncture hole hidden) ≤ hidden :=
    affineSpan_le.mpr fun _ hp => hp.1
  ext x
  constructor
  · intro hx
    exact ⟨inside hx.1, hx.2⟩
  · intro hx
    exact ⟨subset_affineSpan k (puncture hole hidden) hx, hx.2⟩

/-- Containment of the canonical punctured-flat supports is affine-hull containment. -/
theorem puncture_subset_iff (hole : Set P) (trial target : AffineSubspace k P)
    (canonical : affineSpan k (puncture hole trial) = trial) :
    puncture hole trial ⊆ puncture hole target ↔ trial ≤ target := by
  constructor
  · intro inc
    rw [← canonical]
    exact affineSpan_le.mpr fun _ hp => (inc hp).1
  · intro inc x hx
    exact ⟨inc hx.1, hx.2⟩

/-- Testing only a spanning sample outside the public hole gives exact containment. -/
theorem puncture_basis_test (hole : Set P) (trial hidden : AffineSubspace k P)
    (samples : Set P) (sampleIn : samples ⊆ puncture hole trial)
    (sampleSpans : affineSpan k samples = trial) :
    samples ⊆ puncture hole hidden ↔ puncture hole trial ⊆ puncture hole hidden := by
  constructor
  · intro accepted
    have inc : trial ≤ hidden := by
      rw [← sampleSpans]
      exact affineSpan_le.mpr fun _ hp => (accepted hp).1
    exact fun _ hp => ⟨inc hp.1, hp.2⟩
  · exact Set.Subset.trans sampleIn

end PEqualNP.Research.PuncturedAffineFlags

#print axioms PEqualNP.Research.PuncturedAffineFlags.puncture_span
#print axioms PEqualNP.Research.PuncturedAffineFlags.puncture_subset_iff
#print axioms PEqualNP.Research.PuncturedAffineFlags.puncture_basis_test
