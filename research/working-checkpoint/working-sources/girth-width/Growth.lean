import HighGirthFamily

namespace PEqualNP.ResolutionCover.HighGirth

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)

/-- Fixing the girth parameter gives exponential resolution length in the actual board size. -/
theorem fixed_girth_board_length (h : Nat) (hmin : 2 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : Nat, 1920 ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (demand : Fin 3 × Nat → Prop),
        B.card ≤ 15876 * 2^h * N ∧ NoShort h B ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ boardCNF B demand, C.card ≤ 3) ∧
        ¬ Satisfiable (boardCNF B demand) ∧
        (∀ w π, IsRefutation (boardCNF B demand) π →
          (∀ C ∈ π, C.card ≤ w) → N ≤ 192 * (w + 2)) ∧
        ∀ π, IsRefutation (boardCNF B demand) π →
          Real.exp (c * (B.card : ℝ)) ≤ (π.length : ℝ) := by
  obtain ⟨γ, γpos, family⟩ := high_girth_resolution_family
  let p : ℝ := (2 : ℝ)^h
  have ppos : 0 < p := by unfold p; positivity
  let c : ℝ := γ / (15876 * p^2)
  have cpos : 0 < c := by unfold c; positivity
  refine ⟨c, cpos, ?_⟩
  intro N large
  obtain ⟨B, demand, card, short, degree, width, unsat, widthFloor, lengthFloor⟩ :=
    family h N hmin large
  refine ⟨B, demand, card, short, degree, width, unsat, widthFloor, ?_⟩
  have realCard : (B.card : ℝ) ≤ 15876 * p * (N : ℝ) := by
    unfold p
    exact_mod_cast card
  have exponent : c * (B.card : ℝ) ≤ γ * (N : ℝ) / p := by
    calc
      c * (B.card : ℝ) ≤ c * (15876 * p * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left realCard cpos.le
      _ = γ * (N : ℝ) / p := by
        unfold c
        field_simp [ppos.ne'] <;> ring
  intro π refutation
  exact (Real.exp_le_exp.mpr exponent).trans (lengthFloor π refutation)

private theorem third_power_bound {T p : ℝ} (Tnonneg : 0 ≤ T) (ppos : 0 < p)
    (bound : T ≤ 30481920 * p^3) : T ^ (1/3 : ℝ) ≤ 30481920 * p := by
  let q : ℝ := 30481920 * p
  have qnonneg : 0 ≤ q := by unfold q; positivity
  have cubic : 30481920 * p^3 ≤ q^3 := by
    unfold q
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc
    T ^ (1/3 : ℝ) ≤ (q ^ (3 : Nat)) ^ (1/3 : ℝ) :=
      Real.rpow_le_rpow Tnonneg (bound.trans cubic) (by norm_num)
    _ = q := by
      rw [← Real.rpow_natCast q 3, ← Real.rpow_mul qnonneg]
      norm_num [Real.rpow_one]

/-- The choice `N = 1920 * (2^h)^2` gives growing girth and a stretched exponential in board size. -/
theorem growing_girth_board_length :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ h : Nat, 2 ≤ h →
      ∃ (B : Finset (Fin 3 → Nat)) (demand : Fin 3 × Nat → Prop),
        B.card ≤ 30481920 * (2^h)^3 ∧ NoShort h B ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ boardCNF B demand, C.card ≤ 3) ∧
        ¬ Satisfiable (boardCNF B demand) ∧
        (∀ w π, IsRefutation (boardCNF B demand) π →
          (∀ C ∈ π, C.card ≤ w) → 10 * (2^h)^2 ≤ w + 2) ∧
        ∀ π, IsRefutation (boardCNF B demand) π →
          Real.exp (a * (2 : ℝ)^h) ≤ (π.length : ℝ) ∧
          Real.exp (c * ((B.card : ℝ) ^ (1/3 : ℝ))) ≤ (π.length : ℝ) := by
  obtain ⟨γ, γpos, family⟩ := high_girth_resolution_family
  let a : ℝ := 1920 * γ
  have apos : 0 < a := by unfold a; positivity
  let c : ℝ := a / 30481920
  have cpos : 0 < c := by unfold c; positivity
  refine ⟨a, c, apos, cpos, ?_⟩
  intro h hmin
  let N : Nat := 1920 * ((2 : Nat)^h)^2
  have powers : 1 ≤ ((2 : Nat)^h)^2 := Nat.succ_le_of_lt (by positivity)
  have large : 1920 ≤ N := by
    simpa [N] using Nat.mul_le_mul_left 1920 powers
  obtain ⟨B, demand, card, short, degree, width, unsat, widthFloor, lengthFloor⟩ :=
    family h N hmin large
  have cardBound : B.card ≤ 30481920 * (2^h)^3 := by
    calc
      B.card ≤ 15876 * 2^h * N := card
      _ = 30481920 * (2^h)^3 := by unfold N; ring
  refine ⟨B, demand, cardBound, short, degree, width, unsat, ?_, ?_⟩
  · intro w π refutation cap
    have lower := widthFloor w π refutation cap
    unfold N at lower
    omega
  · let p : ℝ := (2 : ℝ)^h
    have ppos : 0 < p := by unfold p; positivity
    have Nreal : (N : ℝ) = 1920 * p^2 := by
      unfold p
      exact_mod_cast (show N = 1920 * ((2 : Nat)^h)^2 from rfl)
    have expo : γ * (N : ℝ) / p = a * p := by
      rw [Nreal]
      unfold a
      field_simp [ppos.ne'] <;> ring
    have realCard : (B.card : ℝ) ≤ 30481920 * p^3 := by
      unfold p
      exact_mod_cast cardBound
    have exponent : c * ((B.card : ℝ) ^ (1/3 : ℝ)) ≤ a * p := by
      calc
        c * ((B.card : ℝ) ^ (1/3 : ℝ)) ≤ c * (30481920 * p) :=
          mul_le_mul_of_nonneg_left (third_power_bound (by positivity) ppos realCard) cpos.le
        _ = a * p := by unfold c; ring
    intro π refutation
    have floor := lengthFloor π refutation
    change Real.exp (γ * (N : ℝ) / p) ≤ _ at floor
    rw [expo] at floor
    exact ⟨floor, (Real.exp_le_exp.mpr exponent).trans floor⟩

end PEqualNP.ResolutionCover.HighGirth
