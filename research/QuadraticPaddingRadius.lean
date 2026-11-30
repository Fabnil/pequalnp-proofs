import DensePaddingSupply

namespace PEqualNP.ResolutionCover.ConnectedGap

/-- The radius can absorb both the source size and the augmentation balls,
    while the final row budget is quadratic in the unlifted source size. -/
theorem exists_quadratic_padding_radius (U : ℕ) : ∃ r : ℕ, 0 < r ∧
    (42*U+88)*4^r+36*12^r ≤ 16^r ∧ 16^r ≤ 2^100*(U+1)^2 := by
  let L := (U+1).log2
  let r := 24 + (L+2)/2
  have upper : U+1 < 2^(L+1) := Nat.lt_log2_self
  have lower : 2^L ≤ U+1 := Nat.log2_self_le (by omega)
  have firstFactor : 2*(42*U+88) ≤ 4^r := calc
    _ ≤ 256*(U+1) := by omega
    _ ≤ 256*2^(L+1) := Nat.mul_le_mul_left _ upper.le
    _ = 2^(L+9) := by
      rw [show (256:ℕ) = 2^8 by decide, ← pow_add]
      congr 1
      omega
    _ ≤ 2^(2*r) := Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
    _ = _ := by rw [pow_mul]; norm_num
  have first : 2*((42*U+88)*4^r) ≤ 16^r := calc
    _ = (2*(42*U+88))*4^r := by ring
    _ ≤ 4^r*4^r := Nat.mul_le_mul_right _ firstFactor
    _ = _ := by rw [← mul_pow]; norm_num
  have radius : 24 ≤ r := by dsimp [r]; omega
  have second : 2*(36*12^r) ≤ 16^r := calc
    _ = (72*12^24)*12^(r-24) := by
      rw [mul_assoc 72 (12^24) (12^(r-24)), ← pow_add, Nat.add_sub_of_le radius]
      ring
    _ ≤ 16^24*16^(r-24) := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le radius]
  refine ⟨r, by omega, by omega, ?_⟩
  calc
    16^r = 2^(4*r) := by rw [pow_mul]; norm_num
    _ ≤ 2^(100+2*L) := Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
    _ = 2^100*(2^L)^2 := by rw [pow_add, ← pow_mul]; congr 2; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)

end PEqualNP.ResolutionCover.ConnectedGap
