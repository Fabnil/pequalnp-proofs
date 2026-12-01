import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.CircuitLowerBounds.CharacterDensityIncrement

open scoped BigOperators

variable {A : Type*} [AddCommGroup A] [Fintype A]

private noncomputable def passWeight (c : ℂ) : ℝ := 1 - c.re

private theorem passWeight_nonneg (ψ : AddChar A ℂ) (a : A) : 0 ≤ passWeight (ψ a) :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (ψ.norm_apply a))

open Classical in
private theorem sum_passWeight (a : A) :
    ∑ ψ : AddChar A ℂ, passWeight (ψ a) = if a = 0 then 0 else (Fintype.card A : ℝ) := by
  have sumRe := congrArg Complex.re (AddChar.sum_apply_eq_ite a)
  simp only [Complex.re_sum] at sumRe
  unfold passWeight
  rw [Finset.sum_sub_distrib, sumRe]
  by_cases h : a = 0 <;> simp [h]

open Classical in
/-- A weighted set avoiding zero has a nonzero character fiber whose relative
    density is at least its average density on the nonzero points. -/
theorem exists_pass_fiber_density [Nontrivial A] (a : A → ℝ) (zero : a 0 = 0) :
    ∃ (ψ : AddChar A ℂ) (z : A), ψ z ≠ 1 ∧
      ((Fintype.card A : ℝ) - 1) * (∑ x : A with ψ x = ψ z, a x) ≥
        (∑ x, a x) * ((Finset.univ.filter (fun x : A => ψ x = ψ z)).card : ℝ) := by
  let total := ∑ x, a x
  let size : ℝ := Fintype.card A
  let score (x : A) := (size - 1) * a x - total
  let imageValues (ψ : AddChar A ℂ) := Finset.univ.image (fun x : A => ψ x)
  let contribution (ψ : AddChar A ℂ) (c : ℂ) :=
    passWeight c * ∑ x : A with ψ x = c, score x
  have sum_contributions (ψ : AddChar A ℂ) :
      ∑ c ∈ imageValues ψ, contribution ψ c =
        ∑ x : A, passWeight (ψ x) * score x := by
    have hfiber (c : ℂ) : contribution ψ c =
        ∑ x : A with ψ x = c, passWeight (ψ x) * score x := by
      unfold contribution
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    simp only [hfiber]
    exact Finset.sum_fiberwise_of_maps_to
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
  have total_zero : (∑ ψ : AddChar A ℂ, ∑ c ∈ imageValues ψ, contribution ψ c) = 0 := by
    simp only [sum_contributions]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_passWeight]
    have sumScore : (∑ x : A, score x) = -total := by
      simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      change (size - 1) * total - size * total = -total
      ring
    have scoreZero : score 0 = -total := by simp [score, zero]
    have withoutZero : ∑ x ∈ (Finset.univ : Finset A).erase 0, score x = 0 := by
      have hsum := Finset.sum_erase_add Finset.univ score (Finset.mem_univ (0 : A))
      rw [sumScore, scoreZero] at hsum
      linarith
    have dropZero (x : A) :
        (if x = 0 then 0 else (Fintype.card A : ℝ)) * score x =
        if x ≠ 0 then size * score x else 0 := by
      by_cases h : x = 0 <;> simp [h, size]
    simp_rw [dropZero, ← Finset.sum_filter]
    rw [show (Finset.univ.filter (fun x : A => x ≠ 0)) = Finset.univ.erase 0 by
      ext x
      simp]
    rw [← Finset.mul_sum, withoutZero, mul_zero]
  by_contra! bad
  have score_neg (ψ : AddChar A ℂ) (z : A) (hz : ψ z ≠ 1) :
      (∑ x : A with ψ x = ψ z, score x) < 0 := by
    simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hb := bad ψ z hz
    change (size - 1) * (∑ x : A with ψ x = ψ z, a x) <
      total * ((Finset.univ.filter (fun x : A => ψ x = ψ z)).card : ℝ) at hb
    rw [mul_comm total] at hb
    linarith
  have nonpos (ψ : AddChar A ℂ) (c : ℂ) (hc : c ∈ imageValues ψ) :
      contribution ψ c ≤ 0 := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases pass : ψ z = 1
    · simp [contribution, pass, passWeight]
    · exact mul_nonpos_of_nonneg_of_nonpos (passWeight_nonneg ψ z) (score_neg ψ z pass).le
  obtain ⟨z, hz⟩ := exists_ne (0 : A)
  have weightPos : 0 < ∑ ψ : AddChar A ℂ, passWeight (ψ z) := by
    simp only [sum_passWeight, hz, ↓reduceIte]
    exact_mod_cast Fintype.card_pos (α := A)
  have positiveWeight : ∃ ψ : AddChar A ℂ, 0 < passWeight (ψ z) := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos (fun ψ _ => h ψ))) weightPos
  obtain ⟨ψ, hψ⟩ := positiveWeight
  have pass : ψ z ≠ 1 := by
    intro heq
    simp [passWeight, heq] at hψ
  have strictlyNegative : contribution ψ (ψ z) < 0 :=
    mul_neg_of_pos_of_neg hψ (score_neg ψ z pass)
  have one_negative : (∑ c ∈ imageValues ψ, contribution ψ c) < 0 := by
    simpa using Finset.sum_lt_sum (fun c hc => nonpos ψ c hc)
      ⟨ψ z, Finset.mem_image_of_mem _ (Finset.mem_univ z), strictlyNegative⟩
  have outer_negative : (∑ ψ : AddChar A ℂ, ∑ c ∈ imageValues ψ, contribution ψ c) < 0 := by
    simpa using Finset.sum_lt_sum
      (fun θ (_ : θ ∈ Finset.univ) => Finset.sum_nonpos (nonpos θ))
      ⟨ψ, Finset.mem_univ ψ, one_negative⟩
  rw [total_zero] at outer_negative
  exact (lt_irrefl 0) outer_negative

end PEqualNP.CircuitLowerBounds.CharacterDensityIncrement
