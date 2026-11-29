import BalancedFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)

private theorem board_power_le (q : Nat) {T p : ℝ} (nonnegative : 0 ≤ T) (ppos : 0 < p)
    (bound : T ≤ 30481920 * p^(q+1)) :
    T ^ (((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)) ≤
      30481920 * p^(q-1) := by
  let e : ℝ := ((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)
  have eNonnegative : 0 ≤ e := by unfold e; positivity
  have eAtMostOne : e ≤ 1 := by
    unfold e
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((q+1 : Nat) : ℝ))).mpr
    rw [one_mul]
    exact_mod_cast (show q-1 ≤ q+1 by omega)
  have exponent :
      ((q+1 : Nat) : ℝ) * e = ((q-1 : Nat) : ℝ) := by
    unfold e
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  have power : (p^(q+1))^e = p^(q-1) := by
    rw [← Real.rpow_natCast_mul ppos.le, exponent, Real.rpow_natCast]
  have coefficient : (30481920 : ℝ)^e ≤ 30481920 := by
    calc
      _ ≤ (30481920 : ℝ)^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) eAtMostOne
      _ = _ := Real.rpow_one _
  change T^e ≤ _
  calc
    _ ≤ (30481920*p^(q+1))^e := Real.rpow_le_rpow nonnegative bound eNonnegative
    _ = (30481920 : ℝ)^e * p^(q-1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 30481920) (pow_nonneg ppos.le _), power]
    _ ≤ _ := mul_le_mul_of_nonneg_right coefficient (pow_nonneg ppos.le _)

/-- For every fixed exponent parameter, balance the banks and grow the incidence-girth cutoff. -/
theorem balanced_growing_girth_length :
    ∃ c : ℝ, 0 < c ∧ ∀ q h : Nat, 2 ≤ q → 2 ≤ h →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        B.card ≤ 30481920 * (2^h)^(q+1) ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        (∀ w (π : List (Clause {t // t ∈ B})), IsRefutation (perfectCNF B) π →
          (∀ C ∈ π, C.card ≤ w) → 10*(2^h)^q ≤ w+2) ∧
        ∀ π : List (Clause {t // t ∈ B}), IsRefutation (perfectCNF B) π →
          Real.exp (c * (B.card : ℝ) ^ (((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ))) ≤
            (π.length : ℝ) := by
  obtain ⟨γ,γpos,family⟩ := balanced_perfect_cover_family
  let c : ℝ := 1920*γ/30481920
  have cpos : 0 < c := by unfold c; positivity
  refine ⟨c,cpos,?_⟩
  intro q h hq hmin
  let N : Nat := 1920 * ((2 : Nat)^h)^q
  have powers : 1 ≤ ((2 : Nat)^h)^q := Nat.succ_le_of_lt (by positivity)
  have large : 1920 ≤ N := by
    simpa only [N, Nat.mul_one] using Nat.mul_le_mul_left 1920 powers
  obtain ⟨B,k,card,short,kpos,balanced,degree,width,unsat,widthFloor,lengthFloor⟩ :=
    family h N hmin large
  have boardBound : B.card ≤ 30481920 * (2^h)^(q+1) := by
    calc
      B.card ≤ 15876 * 2^h * N := card
      _ = _ := by unfold N; rw [pow_succ]; ring
  refine ⟨B,k,boardBound,short,kpos,balanced,degree,width,unsat,?_,?_⟩
  · intro w π refutation cap
    have lower := widthFloor w π refutation cap
    unfold N at lower
    omega
  · let p : ℝ := (2 : ℝ)^h
    have ppos : 0 < p := by unfold p; positivity
    have Nreal : (N : ℝ) = 1920*p^q := by
      unfold p
      exact_mod_cast (show N = 1920 * ((2 : Nat)^h)^q from rfl)
    have step : q-1+1 = q := by omega
    have power : p^q = p^(q-1)*p := by rw [← pow_succ, step]
    have expo : γ * (N : ℝ) / p = 1920*γ*p^(q-1) := by
      calc
        _ = (1920*γ*p^(q-1))*p/p := by rw [Nreal, power]; ring
        _ = _ := mul_div_cancel_right₀ _ ppos.ne'
    have realCard : (B.card : ℝ) ≤ 30481920 * p^(q+1) := by
      unfold p
      exact_mod_cast boardBound
    have norm : c * (B.card : ℝ) ^ (((q-1 : Nat) : ℝ)/((q+1 : Nat) : ℝ)) ≤
        γ * (N : ℝ) / p := by
      calc
        _ ≤ c * (30481920*p^(q-1)) :=
          mul_le_mul_of_nonneg_left (board_power_le q (by positivity) ppos realCard) cpos.le
        _ = _ := by
          rw [expo]
          unfold c
          rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num : (30481920 : ℝ) ≠ 0)]
    intro π refutation
    exact (Real.exp_le_exp.mpr norm).trans (lengthFloor π refutation)

end PEqualNP.ResolutionCover.PerfectCover
