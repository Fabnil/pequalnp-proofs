import Mathlib

open scoped BigOperators

namespace ErasurePeakDual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A point-mass residual on the erased set reads the corresponding value
by a dot product on the surviving set. -/
theorem read_from_survivors (D : Finset ι) {d : ι} (hd : d ∈ D)
    {g b v : ι → ℝ} {μ : ℝ}
    (hg : ∀ i ∉ D, g i = 0)
    (hr : ∀ i ∈ D, g i - b i = if i = d then μ else 0)
    (hv : (∑ i, (g i - b i) * v i) = 0) :
    (∑ i ∈ Dᶜ, b i * v i) = μ * v d := by
  have hD : (∑ i ∈ D, (g i - b i) * v i) = μ * v d := by
    calc
      (∑ i ∈ D, (g i - b i) * v i) = ∑ i ∈ D, if i = d then μ * v d else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hr i hi]
        by_cases h : i = d <;> simp [h]
      _ = μ * v d := by simp [hd]
  have hR : (∑ i ∈ Dᶜ, (g i - b i) * v i) = -(∑ i ∈ Dᶜ, b i * v i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hg i (Finset.mem_compl.mp hi)]
    ring
  have hsplit := D.sum_add_sum_compl (fun i => (g i - b i) * v i)
  rw [hD, hR, hv] at hsplit
  linarith

/-- The projection b of a constrained minimizer with residual μ attains the
sharp squared-peak factor (1-μ)/μ. -/
theorem peak_certificate (D : Finset ι) {d : ι} (hd : d ∈ D)
    {g b : ι → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hg : ∀ i ∉ D, g i = 0) (hgd : g d = 1)
    (hr : ∀ i ∈ D, g i - b i = if i = d then μ else 0)
    (hb : (∑ i, (g i - b i) * b i) = 0) :
    b d = 1 - μ ∧ (∑ i ∈ Dᶜ, b i ^ 2) = μ * (1 - μ) ∧
      ∀ v : ι → ℝ, (∑ i, (g i - b i) * v i) = 0 →
        μ * v d ^ 2 ≤ (1 - μ) * (∑ i ∈ Dᶜ, v i ^ 2) := by
  have hbd : b d = 1 - μ := by
    have h := hr d hd
    simp [hgd] at h
    linarith
  have hread := read_from_survivors D hd hg hr hb
  have henergy : (∑ i ∈ Dᶜ, b i ^ 2) = μ * (1 - μ) := by
    simpa [pow_two, hbd] using hread
  refine ⟨hbd, henergy, ?_⟩
  intro v hv
  have hdot := read_from_survivors D hd hg hr hv
  have hbound := Finset.sum_mul_sq_le_sq_mul_sq Dᶜ b v
  rw [hdot, henergy] at hbound
  apply (mul_le_mul_iff_right₀ hμ).mp
  convert hbound using 1 <;> ring

end ErasurePeakDual
