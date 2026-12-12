import Mathlib

open Finset

namespace SeededMomentProfiles

/-- In a regular cover by independent column sets, the columns lying
in a given subspace occupy at most its rank fraction of the cover. -/
theorem regular_span_density {K V X I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype X] [Fintype I] [DecidableEq X]
    (v : X → V) (blocks : I → Finset X) (k : ℕ) (W : Submodule K V)
    [DecidablePred fun x ↦ v x ∈ W]
    (hcover : ∀ x, (univ.filter fun i ↦ x ∈ blocks i).card = k)
    (hind : ∀ i, LinearIndepOn K v (blocks i : Set X)) :
    (univ.filter fun x ↦ v x ∈ W).card * k ≤ Fintype.card I * Module.finrank K W := by
  classical
  let : FiniteDimensional K W := FiniteDimensional.of_injective W.subtype Subtype.val_injective
  let S := univ.filter fun x ↦ v x ∈ W
  change S.card * k ≤ Fintype.card I * Module.finrank K W
  rw [← card_univ (α := I)]
  refine card_mul_le_card_mul (fun x i ↦ x ∈ blocks i) ?_ ?_
  · intro x hx
    simpa [bipartiteAbove] using (hcover x).ge
  · intro i hi
    let B := S.bipartiteBelow (fun x i ↦ x ∈ blocks i) i
    change B.card ≤ Module.finrank K W
    have hsub : (B : Set X) ⊆ blocks i := by
      intro x hx
      exact (mem_filter.mp (show x ∈ S.filter (fun x ↦ x ∈ blocks i) from hx)).2
    have hmem (x : ↥B) : v x ∈ W :=
      (mem_filter.mp (mem_filter.mp
        (show x.val ∈ S.filter (fun x ↦ x ∈ blocks i) from x.property)).1).2
    have hlin : LinearIndependent K (fun x : ↥B ↦ v x) := (hind i).mono hsub
    rw [← Fintype.card_coe]
    exact (hlin.codRestrict W hmem).fintype_card_le_finrank

noncomputable def threshold {X : Type*} (H : X → ℝ) (x : X) : ℝ :=
  if 0 < H x then 1 else 0

/-- A strict feature separator yields a unique real label in the unit interval
for its exact finite feature sums. -/
theorem threshold_unique {X J : Type*} [Fintype X] [Fintype J]
    (H : X → ℝ) (g : J → X → ℝ) (α : J → ℝ)
    (hH : ∀ x, H x = ∑ j, α j * g j x) (hstrict : ∀ x, H x ≠ 0)
    (w : X → ℝ) (hlo : ∀ x, 0 ≤ w x) (hhi : ∀ x, w x ≤ 1)
    (hmom : ∀ j, (∑ x, g j x * w x) = ∑ x, g j x * threshold H x) :
    w = threshold H := by
  have hobj (z : X → ℝ) : (∑ x, H x * z x) = ∑ j, α j * ∑ x, g j x * z x := by
    simp_rw [hH, sum_mul, mul_assoc, mul_sum]
    rw [sum_comm]
  have hsum : ∑ x, H x * (threshold H x - w x) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, hobj, hmom, sub_self]
  have hnonneg (x : X) : 0 ≤ H x * (threshold H x - w x) := by
    by_cases h : 0 < H x
    · simp only [threshold, ite_eq_left h]
      exact mul_nonneg h.le (sub_nonneg.mpr (hhi x))
    · simp only [threshold, ite_eq_right h]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) (sub_nonpos.mpr (hlo x))
  funext x
  have hzero := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ hnonneg y)).mp hsum x (mem_univ x)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (hstrict x))).symm

def sliceLabel (p : ℤ) (b : Bool) : Bool :=
  decide (0 < 2 * p + if b then 1 else -1)

/-- One extra input exposes the exact zero set of the integer separator. -/
theorem slice_labels_differ (p : ℤ) : sliceLabel p false ≠ sliceLabel p true ↔ p = 0 := by
  by_cases h : p = 0
  · subst p
    decide
  · rcases lt_or_gt_of_ne h with hn | hp
    · have h₀ : ¬ (0 < 2 * p + (-1 : ℤ)) := by omega
      have h₁ : ¬ (0 < 2 * p + (1 : ℤ)) := by omega
      simp [sliceLabel, h₀, h₁, h]
    · have h₀ : 0 < 2 * p + (-1 : ℤ) := by omega
      have h₁ : 0 < 2 * p + (1 : ℤ) := by omega
      simp [sliceLabel, h₀, h₁, h]


/-- The minimum size of a nonempty binary trade for conjunctions of
degree at most d is at least \(2^{d+1}\). -/
theorem binary_trade_minimum {I : Type*} [Fintype I] [DecidableEq I]
    (d : ℕ) (S : Finset (I → Bool)) (hnonempty : S.Nonempty)
    (heven : ∀ T : Finset I, T.card ≤ d →
      Even (S.filter fun x ↦ ∀ j ∈ T, x j = true).card) :
    2 ^ (d + 1) ≤ S.card := by
  have hcard (R : Finset (I → Bool)) (hR : R.Nonempty) (hE : Even R.card) :
      2 ≤ R.card := by
    have hpos := card_pos.mpr hR
    obtain ⟨k, hk⟩ := hE
    omega
  induction d generalizing S with
  | zero =>
    have hs : Even S.card := by simpa using heven ∅ (by simp)
    simpa using hcard S hnonempty hs
  | succ d ih =>
    have hs : Even S.card := by simpa using heven ∅ (by simp)
    have htwo := hcard S hnonempty hs
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let S0 := S.filter (fun x ↦ x i ≠ true)
    let S1 := S.filter (fun x ↦ x i = true)
    have h0 : S0.Nonempty := by
      by_cases h : x i = true
      · exact ⟨y, mem_filter.mpr ⟨hy, fun hy' ↦ hi (h.trans hy'.symm)⟩⟩
      · exact ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
    have h1 : S1.Nonempty := by
      by_cases h : x i = true
      · exact ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
      · have hh : y i = true := by
          cases hxi : x i <;> cases hyi : y i <;> simp_all
        exact ⟨y, mem_filter.mpr ⟨hy, hh⟩⟩
    have h1even (T : Finset I) (hT : T.card ≤ d) :
        Even (S1.filter fun x ↦ ∀ j ∈ T, x j = true).card := by
      have hT' : (insert i T).card ≤ d + 1 :=
        (card_insert_le i T).trans (Nat.succ_le_succ hT)
      have heq : (S1.filter fun x ↦ ∀ j ∈ T, x j = true) =
          (S.filter fun x ↦ ∀ j ∈ insert i T, x j = true) := by
        ext u
        simp [S1, and_assoc]
      rw [heq]
      exact heven _ hT'
    have h0even (T : Finset I) (hT : T.card ≤ d) :
        Even (S0.filter fun x ↦ ∀ j ∈ T, x j = true).card := by
      have hall := heven T (hT.trans (Nat.le_succ _))
      have hp :=
        card_filter_add_card_filter_not (s := S.filter fun x ↦ ∀ j ∈ T, x j = true)
          (fun x ↦ x i = true)
      have hp' : (S1.filter fun x ↦ ∀ j ∈ T, x j = true).card +
          (S0.filter fun x ↦ ∀ j ∈ T, x j = true).card =
          (S.filter fun x ↦ ∀ j ∈ T, x j = true).card := by
        simpa [S0, S1, filter_filter, and_comm] using hp
      obtain ⟨z, hz⟩ := hall
      obtain ⟨w, hw⟩ := h1even T hT
      exact ⟨z - w, by omega⟩
    have ha := ih S0 h0 h0even
    have hb := ih S1 h1 h1even
    have hp : S1.card + S0.card = S.card :=
      card_filter_add_card_filter_not (s := S) (fun x ↦ x i = true)
    rw [pow_succ]
    omega

end SeededMomentProfiles
