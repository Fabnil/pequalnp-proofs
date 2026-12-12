import Mathlib

open scoped BigOperators

namespace ChowRestrictionProgress

/-- A normalized signed coefficient of magnitude at least τ on every fiber
forces a superlevel set with at least one point per fiber. -/
theorem superlevel_card_of_fiber_coefficient {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty B] [DecidableEq B] [DecidableEq A]
    (g : A → B → ℝ) (σ : B → ℝ) (τ : ℝ)
    (hσ : ∀ b, |σ b| ≤ 1)
    (hcoef : ∀ a, (Fintype.card B : ℝ) * τ ≤ |∑ b : B, σ b * g a b|) :
    Fintype.card A ≤ (Finset.univ.filter fun x : A × B => τ ≤ |g x.1 x.2|).card := by
  classical
  have hex (a : A) : ∃ b, τ ≤ |g a b| := by
    by_contra! h
    have hterm (b : B) : |σ b * g a b| < τ := by
      rw [abs_mul]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left (abs_nonneg _) (hσ b)) (h b)
    have hsum : (∑ b : B, |σ b * g a b|) < (∑ _ : B, τ) := by
      have hb : Finset.Nonempty (Finset.univ : Finset B) := Finset.univ_nonempty
      obtain ⟨b, hb⟩ := hb
      exact Finset.sum_lt_sum (fun y _ => (hterm y).le) ⟨b, hb, hterm b⟩
    have hlt := (Finset.abs_sum_le_sum_abs (fun b => σ b * g a b) Finset.univ).trans_lt hsum
    exact (not_lt_of_ge (hcoef a)) (by simpa using hlt)
  choose witness hw using hex
  let lift (a : A) : A × B := (a, witness a)
  have hinj : Function.Injective lift := fun _ _ hv => congrArg Prod.fst hv
  calc
    _ = (Finset.univ.image lift).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      simp [lift, hw]

/-- The sign of a uniformly approximated separator agrees outside the margin
slab. Every erroneous Boolean label there consumes at least half the margin. -/
theorem priced_errors_outside_slab {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) (z : X → Bool) (τ : ℝ) (hτ : 0 < τ)
    (hclose : ∀ x, |p x - q x| ≤ τ / 2) :
    let D := Finset.univ.filter fun x : X => τ < |q x| ∧ z x ≠ decide (0 < q x)
    let W := Finset.univ.filter fun x : X => z x ≠ decide (0 < p x)
    (D.card : ℝ) * (τ / 2) ≤ ∑ x ∈ W, |p x| := by
  classical
  let D := Finset.univ.filter fun x : X => τ < |q x| ∧ z x ≠ decide (0 < q x)
  let W := Finset.univ.filter fun x : X => z x ≠ decide (0 < p x)
  change (D.card : ℝ) * (τ / 2) ≤ ∑ x ∈ W, |p x|
  have hpoint (x : X) (hx : x ∈ D) :
      (0 < p x ↔ 0 < q x) ∧ τ / 2 ≤ |p x| := by
    have hq := (Finset.mem_filter.mp hx).2.1
    have ⟨hlo, hhi⟩ := abs_le.mp (hclose x)
    by_cases hpos : 0 < q x
    · rw [abs_of_pos hpos] at hq
      have hp : 0 < p x := by linarith
      rw [abs_of_pos hp]
      exact ⟨by simp [hp, hpos], by linarith⟩
    · have hn := le_of_not_gt hpos
      rw [abs_of_nonpos hn] at hq
      have hp : p x < 0 := by linarith
      rw [abs_of_neg hp]
      exact ⟨by simp [hp.not_gt, hpos], by linarith⟩
  have hsub : D ⊆ W := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ x, ?_⟩
    have hx' := (Finset.mem_filter.mp hx).2.2
    exact (by simpa only [propext (hpoint x hx).1] using hx')
  calc
    _ = ∑ _ ∈ D, τ / 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ D, |p x| := Finset.sum_le_sum fun x hx => (hpoint x hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => abs_nonneg (p x)

/-- Reassembling disjoint subcube tables introduces no moment error. -/
theorem exact_partition_sum {X I : Type*} [Fintype X] [Fintype I]
    (Y : I → Type*) [∀ i, Fintype (Y i)]
    (split : (Σ i, Y i) ≃ X) (old new m : X → ℝ)
    (h : ∀ i, (∑ y : Y i, old (split ⟨i,y⟩) * m (split ⟨i,y⟩)) =
      ∑ y : Y i, new (split ⟨i,y⟩) * m (split ⟨i,y⟩)) :
    (∑ x, old x * m x) = ∑ x, new x * m x := by
  classical
  calc
    _ = ∑ y : Σ i, Y i, old (split y) * m (split y) :=
      (Equiv.sum_comp split (fun x => old x * m x)).symm
    _ = ∑ i, ∑ y : Y i, old (split ⟨i,y⟩) * m (split ⟨i,y⟩) := Fintype.sum_sigma _
    _ = ∑ i, ∑ y : Y i, new (split ⟨i,y⟩) * m (split ⟨i,y⟩) :=
      Finset.sum_congr rfl fun i _ => h i
    _ = ∑ y : Σ i, Y i, new (split y) * m (split y) :=
      (Fintype.sum_sigma (fun y : Σ i, Y i => new (split y) * m (split y))).symm
    _ = _ := Equiv.sum_comp split (fun x => new x * m x)

/-- Every AND monomial on a restricted cube factors into a fixed scalar and
a monomial using a subset of its original variables. -/
theorem pin_monomial {ι : Type*} [DecidableEq ι]
    (S pinned : Finset ι) (a x : ι → Bool) :
    (∏ i ∈ S, (if (if i ∈ pinned then a i else x i) then (1 : ℝ) else 0)) =
      (∏ i ∈ S ∩ pinned, (if a i then (1 : ℝ) else 0)) *
      (∏ i ∈ S \ pinned, (if x i then (1 : ℝ) else 0)) := by
  let bit (b : Bool) : ℝ := if b then 1 else 0
  change (∏ i ∈ S, bit (if i ∈ pinned then a i else x i)) =
      (∏ i ∈ S ∩ pinned, bit (a i)) * (∏ i ∈ S \ pinned, bit (x i))
  simp_rw [apply_ite bit]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter]

end ChowRestrictionProgress
