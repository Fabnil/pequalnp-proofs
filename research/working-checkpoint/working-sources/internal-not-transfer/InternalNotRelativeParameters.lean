import BudgetedComplementMatchingLowerBound

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover

variable {k c r n : ℕ}

/-- A band of identical active copies leaves a gap after accounting for
all full earlier copies and two-sided relative error. -/
def CopyBandMargin (N : Fin k → Finset (Fin c)) (ends : Fin (n+1) → Fin (r+1))
    (η : ℝ) : Prop :=
  ∀ j : Fin n,
    2*η*((ends j.succ).val : ℝ)*(collisionPairCount N : ℝ) <
      (((ends j.succ).val-(ends j.castSucc).val : ℕ) : ℝ)*CliqueValue.colorDeficit k c

theorem uniform_copy_band_margin (N : Fin (2*c) → Finset (Fin c)) (r : ℕ)
    (rPos : 0 < r) (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c) :
    CopyBandMargin N (fun j : Fin (r+1) => j) (1/(100*(r : ℝ))) := by
  intro j
  let I := (collisionPairCount N : ℝ)
  have count : I ≤ 28*(c : ℝ) := by
    dsimp only [I]
    exact_mod_cast small
  have rReal : (0 : ℝ) < r := by exact_mod_cast rPos
  have hi : (j.succ.val : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show j.succ.val ≤ r from Nat.le_of_lt_succ j.succ.isLt)
  have nonnegative : 0 ≤ I := Nat.cast_nonneg _
  have width : (j.succ.val-j.castSucc.val : ℕ) = 1 := by simp
  change 2*(1/(100*(r : ℝ)))*(j.succ.val : ℝ)*I <
    ((j.succ.val-j.castSucc.val : ℕ) : ℝ)*CliqueValue.colorDeficit (2*c) c
  rw [width, Nat.cast_one, one_mul, balanced_color_deficit cPos]
  calc
    _ = (2*(1/(100*(r : ℝ)))*I)*(j.succ.val : ℝ) := by ring
    _ ≤ (2*(1/(100*(r : ℝ)))*I)*(r : ℝ) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = I/50 := by field_simp [ne_of_gt rReal]; ring
    _ < (c : ℝ) := by
      have positive : (0 : ℝ) < c := by exact_mod_cast cPos
      linarith only [count, positive]

def geometricCopyEnds (n : ℕ) (j : Fin (n+1)) : Fin ((2^n-1)+1) :=
  ⟨2^j.val-1, by
    have cap : 2^j.val ≤ 2^n :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt)
    omega⟩

theorem geometricCopyEnds_mono (n : ℕ) : Monotone (geometricCopyEnds n) := by
  intro a b order
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) order) 1

theorem geometric_copy_band_width (n : ℕ) (j : Fin n) :
    (geometricCopyEnds n j.succ).val-(geometricCopyEnds n j.castSucc).val = 2^j.val ∧
    (geometricCopyEnds n j.succ).val ≤ 2*(2^j.val) := by
  have positive : 0 < (2 : ℕ)^j.val := by positivity
  simp only [geometricCopyEnds, Fin.val_succ, Fin.val_castSucc, pow_succ]
  omega

theorem geometric_copy_band_margin (N : Fin (2*c) → Finset (Fin c)) (n : ℕ)
    (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c) :
    CopyBandMargin N (geometricCopyEnds n) (1/200) := by
  intro j
  let I := (collisionPairCount N : ℝ)
  let copies := (2 : ℕ)^j.val
  have count : I ≤ 28*(c : ℝ) := by
    dsimp only [I]
    exact_mod_cast small
  have cReal : (0 : ℝ) < c := by exact_mod_cast cPos
  have copiesReal : (0 : ℝ) < (copies : ℝ) := by exact_mod_cast (show 0 < copies by positivity)
  have nonnegative : 0 ≤ I := Nat.cast_nonneg _
  obtain ⟨width, hi⟩ := geometric_copy_band_width n j
  have upper : ((geometricCopyEnds n j.succ).val : ℝ) ≤ 2*(copies : ℝ) := by
    exact_mod_cast hi
  change 2*(1/200 : ℝ)*((geometricCopyEnds n j.succ).val : ℝ)*I <
    (((geometricCopyEnds n j.succ).val-(geometricCopyEnds n j.castSucc).val : ℕ) : ℝ)*
      CliqueValue.colorDeficit (2*c) c
  rw [width, balanced_color_deficit cPos]
  calc
    _ = (2*(1/200 : ℝ)*I)*((geometricCopyEnds n j.succ).val : ℝ) := by ring
    _ ≤ (2*(1/200 : ℝ)*I)*(2*(copies : ℝ)) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = ((I/50)*(copies : ℝ)) := by ring
    _ < (copies : ℝ)*(c : ℝ) := by
      have lt : I/50 < (c : ℝ) := by linarith only [count, cReal]
      simpa only [mul_comm] using mul_lt_mul_of_pos_right lt copiesReal

end PEqualNP.SparsePartite.Collision
