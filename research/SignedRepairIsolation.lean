import Mathlib

open scoped BigOperators

namespace SignedRepairIsolation

/-- Pairwise disjoint signed presentations with uniformly bounded coefficient norm
give a summed norm-square lower bound. This applies in `ℝ` and `AddCircle 1`. -/
theorem disjoint_representation_energy
    {I X E : Type*} [DecidableEq X] [SeminormedAddCommGroup E]
    (indices : Finset I) (rows : I → Finset X) (domain : Finset X)
    (hsub : ∀ i ∈ indices, rows i ⊆ domain)
    (hdisj : (↑indices : Set I).PairwiseDisjoint rows)
    (w : I → X → ℤ) (phase : X → E) (target : E) (L : ℝ) (hL : 0 ≤ L)
    (hrep : ∀ i ∈ indices, target = ∑ x ∈ rows i, w i x • phase x)
    (hl1 : ∀ i ∈ indices, ∑ x ∈ rows i, ‖w i x‖ ≤ L) :
    (indices.card : ℝ) * ‖target‖ ^ 2 ≤ L ^ 2 * ∑ x ∈ domain, ‖phase x‖ ^ 2 := by
  have hsingle (i : I) (hi : i ∈ indices) :
      ‖target‖ ^ 2 ≤ L ^ 2 * ∑ x ∈ rows i, ‖phase x‖ ^ 2 := by
    let energy : ℝ := ∑ x ∈ rows i, ‖phase x‖ ^ 2
    have henergy : 0 ≤ energy := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hphase (x : X) (hx : x ∈ rows i) : ‖phase x‖ ≤ Real.sqrt energy := by
      apply (Real.le_sqrt (norm_nonneg _) henergy).mpr
      exact Finset.single_le_sum (f := fun z => ‖phase z‖ ^ 2) (fun _ _ => sq_nonneg _) hx
    have hnorm : ‖target‖ ≤ L * Real.sqrt energy := by
      rw [hrep i hi]
      calc
        _ ≤ ∑ x ∈ rows i, ‖w i x • phase x‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ rows i, ‖w i x‖ * Real.sqrt energy := by
          apply Finset.sum_le_sum
          intro x hx
          exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left
            (hphase x hx) (norm_nonneg _))
        _ ≤ L * Real.sqrt energy := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hl1 i hi) (Real.sqrt_nonneg _)
    calc
      _ ≤ (L * Real.sqrt energy) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (Real.sqrt_nonneg _))).mpr hnorm
      _ = _ := by rw [mul_pow, Real.sq_sqrt henergy]
  have hUnion : indices.biUnion rows ⊆ domain := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi hxi
  calc
    _ = ∑ i ∈ indices, ‖target‖ ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ indices, L ^ 2 * ∑ x ∈ rows i, ‖phase x‖ ^ 2 :=
      Finset.sum_le_sum hsingle
    _ = L ^ 2 * ∑ x ∈ indices.biUnion rows, ‖phase x‖ ^ 2 := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hUnion (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)

/-- The same bound after reducing real phases modulo one. An input
target in the fundamental interval keeps its full absolute value. -/
theorem modular_representation_energy
    {I X : Type*} [DecidableEq X]
    (indices : Finset I) (rows : I → Finset X) (domain : Finset X)
    (hsub : ∀ i ∈ indices, rows i ⊆ domain)
    (hdisj : (↑indices : Set I).PairwiseDisjoint rows)
    (w : I → X → ℤ) (phase : X → ℝ) (target : ℝ)
    (ht : |target| ≤ 1 / 2) (L : ℝ) (hL : 0 ≤ L)
    (hrep : ∀ i ∈ indices, target = ∑ x ∈ rows i, w i x • phase x)
    (hl1 : ∀ i ∈ indices, ∑ x ∈ rows i, ‖w i x‖ ≤ L) :
    (indices.card : ℝ) * |target| ^ 2 ≤
      L ^ 2 * ∑ x ∈ domain, |phase x - round (phase x)| ^ 2 := by
  let quotient : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' _
  have hmod (i : I) (hi : i ∈ indices) :
      quotient target = ∑ x ∈ rows i, w i x • quotient (phase x) := by
    rw [hrep i hi, map_sum]
    simp only [map_zsmul]
  have hbound := disjoint_representation_energy indices rows domain hsub hdisj
    w (fun x => quotient (phase x)) (quotient target) L hL hmod hl1
  change (indices.card : ℝ) * ‖(target : AddCircle (1 : ℝ))‖ ^ 2 ≤
    L ^ 2 * ∑ x ∈ domain, ‖(phase x : AddCircle (1 : ℝ))‖ ^ 2 at hbound
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
    (by simpa using ht)] at hbound
  simpa [AddCircle.norm_eq] using hbound

end SignedRepairIsolation
