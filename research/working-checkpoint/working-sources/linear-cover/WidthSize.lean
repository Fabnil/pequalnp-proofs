import PEqualNP.ProofComplexity.Helpers.SizeWidth

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity

private def SizeWidthConstant (c : ℝ) : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (F : Set (Clause V))
    (π : List (Clause V)), IsRefutation F π → (∀ C ∈ F, C.card ≤ 3) →
      ∃ ξ : List (Clause V), IsRefutation F ξ ∧ ∀ C ∈ ξ,
        (C.card : ℝ) ≤ 3 + c * Real.sqrt ((Fintype.card V : ℝ) * Real.log (π.length : ℝ))

private theorem positive_size_width : ∃ c : ℝ, 0 < c ∧ SizeWidthConstant c := by
  obtain ⟨c, theorem_⟩ := PEqualNP.ProofComplexity.Helpers.SizeWidth.bsw
  refine ⟨max c 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro V _ _ F π proof width
  obtain ⟨ξ,valid,narrow⟩ := theorem_ V F π 3 proof width
  refine ⟨ξ,valid,fun C hc => ?_⟩
  have first := narrow C hc
  simp only [Nat.cast_ofNat] at first
  exact first.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left c 1) (Real.sqrt_nonneg _)) 3)

private theorem square_le_scaled {x c gap : ℝ}
    (nonnegative : 0 ≤ gap) (radicand : 0 ≤ x) (lower : gap ≤ c * Real.sqrt x) :
    gap^2 ≤ c^2*x := by
  calc
    _ ≤ (c * Real.sqrt x)^2 := pow_le_pow_left₀ nonnegative lower 2
    _ = _ := by rw [mul_pow,Real.sq_sqrt radicand]

/-- A width threshold for a 3-CNF yields an exponential lower bound on refutation length. -/
theorem exp_size_of_no_width :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [DecidableEq V] [Fintype V] (F : Set (Clause V))
        (π : List (Clause V)) (k : Nat), IsRefutation F π → (∀ C ∈ F, C.card ≤ 3) →
        3 ≤ k → 0 < Fintype.card V →
        (∀ ξ : List (Clause V), IsRefutation F ξ → (∀ C ∈ ξ, C.card ≤ k) → False) →
        Real.exp (((k : ℝ)-3)^2 / (c^2 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ) := by
  obtain ⟨c,hc,bsw⟩ := positive_size_width
  refine ⟨c,hc,?_⟩
  intro V _ _ F π k proof width atLeast nPositive impossible
  obtain ⟨ξ,valid,narrow⟩ := bsw V F π proof width
  have tooWide : ¬ ∀ C ∈ ξ, C.card ≤ k := impossible ξ valid
  push Not at tooWide
  obtain ⟨C,inProof,larger⟩ := tooWide
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast atLeast
  have hr : (k : ℝ) ≤ C.card := by exact_mod_cast larger.le
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast nPositive
  have len : 0 < π.length := List.length_pos_of_mem proof.2
  have lenReal : (0 : ℝ) < π.length := by exact_mod_cast len
  have logNonnegative : 0 ≤ Real.log (π.length : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt len)
  have gap : (k : ℝ)-3 ≤ c * Real.sqrt ((Fintype.card V : ℝ) * Real.log (π.length : ℝ)) :=
    by linarith [narrow C inProof]
  have square := square_le_scaled (sub_nonneg.mpr hk) (mul_nonneg hN.le logNonnegative) gap
  have logBound : (((k : ℝ)-3)^2 / (c^2 * (Fintype.card V : ℝ))) ≤ Real.log (π.length : ℝ) := by
    apply (div_le_iff₀ (mul_pos (pow_pos hc _) hN)).mpr
    convert square using 1
    ring
  rw [← Real.exp_log lenReal]
  exact Real.exp_le_exp.mpr logBound

/-- A linear width floor yields an exponential size floor for 3-CNFs of linear variable count. -/
theorem exp_size_of_linear_floor :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [DecidableEq V] [Fintype V] (F : Set (Clause V))
        (π : List (Clause V)) (m d A : Nat),
        IsRefutation F π → (∀ C ∈ F, C.card ≤ 3) → 0 < d → 60*d ≤ m →
        0 < Fintype.card V → Fintype.card V ≤ A*m →
        (∀ w (ξ : List (Clause V)), IsRefutation F ξ →
          (∀ C ∈ ξ, C.card ≤ w) → m ≤ 6*d*(w+2)) →
        Real.exp ((m : ℝ) / (144 * (A : ℝ) * (d : ℝ)^2 * c^2)) ≤ (π.length : ℝ) := by
  obtain ⟨c,hc,bsw⟩ := positive_size_width
  refine ⟨c,hc,?_⟩
  intro V _ _ F π m d A proof width degreePositive large nPositive nBound floor
  obtain ⟨ξ,valid,narrow⟩ := bsw V F π proof width
  let logSize := Real.log (π.length : ℝ)
  let root := Real.sqrt ((Fintype.card V : ℝ) * logSize)
  let w := ⌊3+c*root⌋₊
  have wBound : (w : ℝ) ≤ 3+c*root :=
    Nat.floor_le (add_nonneg (by norm_num) (mul_nonneg hc.le (Real.sqrt_nonneg _)))
  have all : ∀ C ∈ ξ, C.card ≤ w := fun C used => Nat.le_floor (narrow C used)
  have fromFloor : (m : ℝ) ≤ 6 * (d : ℝ) * ((w : ℝ)+2) := by
    exact_mod_cast floor w ξ valid all
  have minimum : (60 : ℝ)*d ≤ m := by exact_mod_cast large
  have mPos : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 60) degreePositive) large)
  have dPos : (0 : ℝ) < d := by exact_mod_cast degreePositive
  have aPos : (0 : ℝ) < A := by
    have : 0 < A := by
      by_contra! nonpositive
      have zero : A = 0 := by omega
      simp [zero] at nBound
      omega
    exact_mod_cast this
  have nPos : (0 : ℝ) < Fintype.card V := by exact_mod_cast nPositive
  have nLe : (Fintype.card V : ℝ) ≤ (A : ℝ) * m := by exact_mod_cast nBound
  have len : 0 < π.length := List.length_pos_of_mem proof.2
  have lenReal : (0 : ℝ) < π.length := by exact_mod_cast len
  have logNonnegative : 0 ≤ logSize :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt len)
  have scaled : (m : ℝ) ≤ 6 * (d : ℝ) * (5+c*root) := by
    apply fromFloor.trans
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) dPos.le)
  have gap : (m : ℝ) ≤ (12*(d : ℝ)*c)*root := by nlinarith [scaled,minimum]
  have square : (m : ℝ)^2 ≤
      (12*(d : ℝ)*c)^2 * ((Fintype.card V : ℝ) * logSize) :=
    square_le_scaled mPos.le (mul_nonneg nPos.le logNonnegative) gap
  let denom := 144 * (A : ℝ) * (d : ℝ)^2 * c^2
  have denomPos : 0 < denom := by dsimp [denom]; positivity
  have cancel : (m : ℝ) ≤ logSize * denom := by
    apply (mul_le_mul_iff_right₀ mPos).mp
    calc
      (m : ℝ)*m = (m : ℝ)^2 := by ring
      _ ≤ _ := square
      _ ≤ (12*(d : ℝ)*c)^2 * ((A : ℝ)*m*logSize) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nLe logNonnegative) (sq_nonneg _)
      _ = (m : ℝ) * (logSize * denom) := by dsimp [denom]; ring
  have logBound : (m : ℝ)/denom ≤ logSize := (div_le_iff₀ denomPos).mpr cancel
  rw [← Real.exp_log lenReal]
  exact Real.exp_le_exp.mpr logBound

end PEqualNP.ResolutionCover
