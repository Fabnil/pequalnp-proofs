import BudgetedMinimumFamily
import BoundedColorLists

namespace PEqualNP.SparsePartite.Collision

variable {c : ℕ}

/-- The four-color, eight-use case supplies the complement budget and
explicit triple bound for the family theorem. -/
theorem budgeted_color_list_parameters (N : Fin (2*c) → Finset (Fin c)) (m h : ℕ)
    (mPos : 0 < m) (four : ∀ i, (N i).card ≤ 4)
    (eight : ∀ a, (Finset.univ.filter (fun i => a ∈ N i)).card ≤ 8) :
    (∀ i, (Finset.univ.filter (fun pair : PartPair N => pair.val.1 = i)).card ≤ 28) ∧
    2*(28*(c*(m+1)/56)) ≤ c*(m+1) ∧
    294*2^h*(44*c*m+6*c+8*(collisionPairCount N*(2*m)*(2*m))) ≤
      278124*2^h*c*m*m := by
  obtain ⟨degree, total⟩ := bounded_color_list_collisions N four eight
  refine ⟨degree, ?_, ?_⟩
  · calc
      _ = (c*(m+1)/56)*56 := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  have wide : collisionPairCount N*(2*m)*(2*m) ≤ 112*c*m*m := calc
    _ ≤ (28*c)*(2*m)*(2*m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ total)
    _ = _ := by ring
  have linear : 44*c*m ≤ 44*c*m*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (44*c*m) (show 1 ≤ m by omega)
  have constant : 6*c ≤ 6*c*m*m := by
    have one := Nat.mul_le_mul_left (6*c) (show 1 ≤ m by omega)
    have two := Nat.mul_le_mul_left (6*c*m) (show 1 ≤ m by omega)
    simpa only [Nat.mul_one] using one.trans (by simpa only [Nat.mul_one] using two)
  calc
    _ ≤ 294*2^h*(44*c*m*m+6*c*m*m+8*(112*c*m*m)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add linear constant) (Nat.mul_le_mul_left 8 wide))
    _ = _ := by ring

end PEqualNP.SparsePartite.Collision
