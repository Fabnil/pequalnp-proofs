import CriticalPairLayout

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

variable {m p : ℕ}

@[simp] theorem lower_data_oneHot (p : ℕ) (z u : Fin m → Bool) :
    oneHotAt dataPort (lowerWord p z u) := by
  intro i
  simp [lowerWord]

@[simp] theorem upper_data_oneHot (p : ℕ) (z v : Fin m → Bool) :
    oneHotAt dataPort (upperWord p z v) := by
  intro i
  simp [upperWord]

/-- Every data rail is fixed throughout an interval with one-hot endpoints. -/
theorem oneHotData_of_between {A X B : Fin (6*m+p) → Bool} (low : A ≤ X) (high : X ≤ B)
    (left : oneHotAt dataPort A) (right : oneHotAt dataPort B) : oneHotAt dataPort X := by
  have decoded := decodeData_eq_of_le (low.trans high) left right
  have fixed (j : Fin (6*m+p)) (same : A j = B j) : X j = A j :=
    le_antisymm ((high j).trans_eq same.symm) (low j)
  intro i
  have one : A (dataPort i 1) = B (dataPort i 1) := congrFun decoded i
  have zero : A (dataPort i 0) = B (dataPort i 0) := by
    rw [left i,right i,one]
  rw [fixed _ zero,fixed _ one,left i]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
