import Mathlib

namespace PEqualNP.Research.ScatteredThreshold

def pack (high bit lower width : ℕ) : ℕ :=
  (2 * high + bit) * width + lower

theorem block_order {u v x y w : ℕ} (uv : u < v) (xw : x < w) :
    u * w + x < v * w + y := by
  have inner : u * w + x < (u + 1) * w := by
    simpa [Nat.add_mul] using Nat.add_lt_add_left xw (u * w)
  have outer : (u + 1) * w ≤ v * w := Nat.mul_le_mul_right w (by omega)
  exact lt_of_lt_of_le inner (le_trans outer (Nat.le_add_right _ _))

theorem mismatch_greater {h target lower rest width : ℕ}
    (lower_bound : lower < width) (rest_bound : rest < width) :
    pack target 0 rest width ≤ pack h 1 lower width ↔ target ≤ h := by
  unfold pack
  constructor
  · intro ordered
    by_contra! hsmall
    have bad := block_order (u := 2 * h + 1) (v := 2 * target + 0)
      (x := lower) (y := rest) (w := width) (by omega) lower_bound
    exact (not_le_of_gt bad) ordered
  · intro hlarge
    have good := block_order (u := 2 * target + 0) (v := 2 * h + 1)
      (x := rest) (y := lower) (w := width) (by omega) rest_bound
    exact good.le

theorem mismatch_smaller {h target lower rest width : ℕ}
    (lower_bound : lower < width) (rest_bound : rest < width) :
    pack target 1 rest width ≤ pack h 0 lower width ↔ target < h := by
  unfold pack
  constructor
  · intro ordered
    by_contra! hsmall
    have bad := block_order (u := 2 * h + 0) (v := 2 * target + 1)
      (x := lower) (y := rest) (w := width) (by omega) lower_bound
    exact (not_le_of_gt bad) ordered
  · intro hlarge
    have good := block_order (u := 2 * target + 1) (v := 2 * h + 0)
      (x := rest) (y := lower) (w := width) (by omega) rest_bound
    exact good.le

theorem first_hit_aligned {P : ℕ → Prop} {width x : ℕ}
    (positive : 0 < width) (hit : P x) (first : ∀ y < x, ¬ P y)
    (aligned : ∀ y z, y / width = z / width → (P y ↔ P z)) :
    width ∣ x := by
  let y := x / width * width
  have y_le : y ≤ x := Nat.div_mul_le_self x width
  have hit_y : P y :=
    (aligned y x (by unfold y; simp [Nat.mul_div_cancel _ positive])).mpr hit
  have same : y = x := by
    exact le_antisymm y_le (by by_contra! bound; exact first y bound hit_y)
  refine ⟨x / width, same.symm.trans ?_⟩
  unfold y
  exact Nat.mul_comm _ _

end PEqualNP.Research.ScatteredThreshold

#print axioms PEqualNP.Research.ScatteredThreshold.mismatch_greater
#print axioms PEqualNP.Research.ScatteredThreshold.mismatch_smaller
#print axioms PEqualNP.Research.ScatteredThreshold.first_hit_aligned
