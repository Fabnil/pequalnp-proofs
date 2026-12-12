import Mathlib

namespace MarkedPathRank

theorem le_rank_of_no_forward_shortcut {F V : Type*} [Field F] [Fintype V]
    (M : Matrix V V F) {k : ℕ} (departure arrival : Fin k → V)
    (marked : ∀ i, M (departure i) (arrival i) = 1)
    (noShortcut : ∀ i j, i < j → M (departure i) (arrival j) = 0) :
    k ≤ M.rank := by
  let minor : Matrix (Fin k) (Fin k) F := M.submatrix departure arrival
  have tri : minor.IsLowerTriangular := by
    intro i j h
    exact noShortcut i j h
  have det_eq : minor.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular minor tri]
    simp [minor, marked]
  have full : minor.rank = k := by
    have h := Matrix.rank_mul_eq_right_of_det_ne_zero minor
      (1 : Matrix (Fin k) (Fin k) F)
      (by rw [det_eq]; exact one_ne_zero)
    simpa [Matrix.rank_one] using h
  rw [← full]
  exact Matrix.rank_submatrix_le M departure arrival

end MarkedPathRank
