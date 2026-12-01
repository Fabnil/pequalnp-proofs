import ClockPulseAllSamples
import ClockPulseUpper

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {n M t : ℕ} {h : (Fin n → Bool) → Bool} {I : Type*} [Fintype I]

/-- The lower bound applies to any choice of actual circuits for the
samples, with one size bound per sample. -/
theorem clockPulse_live_monotone_from_compiled
    (shape : M = 3*(2^t-1)) (nontrivial : 2 ≤ t)
    (F : I → ClockPulseWord n M → Bool) (size : I → ℕ)
    (compiled : ∀ j, NegationComputes (size j) t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, endpointError (clockPulseTarget h) F mass X ≤ 1/3)
    (perfect : endpointError (clockPulseTarget h) F mass (fun _ => false) = 0) :
    ∀ j, 0 < mass j → MonotoneComputes (size j+t) h := by
  classical
  choose D fit limit correct using compiled
  have equal (X : ClockPulseWord n M) :
      endpointError (clockPulseTarget h) (fun j X => (D j).eval (input X)) mass X =
        endpointError (clockPulseTarget h) F mass X := by
    unfold endpointError
    simp_rw [correct]
  exact clockPulse_each_sample_monotone shape nontrivial D size fit limit mass nonneg total
    (fun X => (equal X).trans_le (error X)) ((equal _).trans perfect)

/-- The exact-bottom profile exists at unrestricted size exactly
when the source function is monotone. -/
theorem clockPulse_calibrated_feasible_iff (nontrivial : 2 ≤ t) :
    let M := 3*(2^t-1)
    (∃ s : ℕ, ∃ F : Fin 3 → ClockPulseWord n M → Bool,
      (∀ j, NegationComputes s t (F j)) ∧
      (∀ X, endpointError (clockPulseTarget h) F (fun _ => (1/3 : ℝ)) X ≤ 1/3) ∧
      endpointError (clockPulseTarget h) F (fun _ => (1/3 : ℝ)) (fun _ => false) = 0) ↔ Monotone h := by
  let K := 2^t-1
  let M := 3*K
  have power : 2^2 ≤ (2 : ℕ)^t := Nat.pow_le_pow_right (by decide) nontrivial
  have positive : 0 < K := by omega
  constructor
  · rintro ⟨s,F,compiled,error,perfect⟩
    have one : (∑ _ : Fin 3, (1/3 : ℝ)) = 1 := by norm_num [Finset.sum_const,nsmul_eq_mul]
    have all := clockPulse_live_monotone_from_compiled (M:=M) rfl nontrivial F (fun _ => s)
      compiled (fun _ => (1/3 : ℝ)) (by intro; positivity) one error perfect
    exact (all (0 : Fin 3) (by positivity)).monotone
  · intro mono
    obtain ⟨F,compiled,error,bottom⟩ := clockPulse_exact_bottom_third K t positive (by omega) mono
    refine ⟨_,F,compiled,error,?_⟩
    unfold endpointError
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_left (bottom j)

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
