import LayeredNotMatchingLowerBound

namespace PEqualNP.ResolutionCover.InternalNot

open MonotoneReal (binary bitValue)
open scoped BigOperators

private def prefixInput {n : ℕ} (j : Fin (n+1)) (i : Fin n) : Bool :=
  decide (i.val < j.val)

private theorem binary_prefix_apply {n : ℕ} (j : Fin (n+1)) (i : Fin n) :
    binary (prefixInput j) i = if i.val < j.val then 1 else 0 := by
  by_cases before : i.val < j.val <;> simp [binary, bitValue, prefixInput, before]

private theorem binary_prefix_mono {n : ℕ} :
    Monotone (fun j : Fin (n+1) => binary (prefixInput j)) := by
  intro a b ab i
  change binary (prefixInput a) i ≤ binary (prefixInput b) i
  rw [binary_prefix_apply, binary_prefix_apply]
  by_cases first : i.val < a.val
  · have second : i.val < b.val := lt_of_lt_of_le first ab
    simp [first, second]
  · simp [first]
    split <;> norm_num

private theorem sum_binary_prefix {n : ℕ} (j : Fin (n+1)) :
    (∑ i : Fin n, binary (prefixInput j) i) = (j.val : ℝ) := by
  let embed : Fin j.val ↪ Fin n := Fin.castLEEmb (Nat.le_of_lt_succ j.isLt)
  have selected : (Finset.univ.filter (fun i : Fin n => i.val < j.val)) = Finset.univ.map embed := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro before
      exact ⟨⟨i.val,before⟩, Fin.ext rfl⟩
    · rintro ⟨i,rfl⟩
      exact i.isLt
  simp_rw [binary_prefix_apply]
  rw [← Finset.sum_filter, selected, Finset.sum_map]
  simp

/-- A single complement needs at least n+1 output levels to realize the
negative Hamming weight, even when the ordinary gates are unbounded. -/
theorem negative_hamming_needs_levels {n s : ℕ} (C : Circuit (Fin n) s)
    (gate : Fin s) (sole : C.notGates = {gate}) (levels : Finset ℝ)
    (allowed : ∀ x : Fin n → Bool, eval C (binary x) gate ∈ levels)
    (exactValue : ∀ x : Fin n → Bool,
      eval C (binary x) C.output = -(∑ i, binary x i)) :
    n+1 ≤ levels.card := by
  let atGate : Fin (n+1) → ↥levels :=
    fun j => ⟨eval C (binary (prefixInput j)) gate, allowed (prefixInput j)⟩
  have cannotRepeat (a b : Fin (n+1)) (strict : a < b) (same : atGate a = atGate b) : False := by
    have compare := eval_le_of_nots_eq C (binary (prefixInput a)) (binary (prefixInput b))
      (binary_prefix_mono strict.le) C.output (fun j _ member => by
        have atUnique : j = gate := by simpa only [sole, Finset.mem_singleton] using member
        subst j
        exact congrArg Subtype.val same)
    rw [exactValue (prefixInput a), exactValue (prefixInput b), sum_binary_prefix a,
      sum_binary_prefix b] at compare
    have formal : a.val < b.val := strict
    have reals : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast formal
    linarith only [compare, reals]
  have injective : Function.Injective atGate := by
    intro a b same
    rcases lt_trichotomy a b with earlier | equal | later
    · exact False.elim (cannotRepeat a b earlier same)
    · exact equal
    · exact False.elim (cannotRepeat b a later same.symm)
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective atGate injective

private def notThrough {V : Type} {s : ℕ} (C : Circuit V s) (g : Fin s) : Finset (Fin s) :=
  C.notGates.filter (fun j => j ≤ g)

private theorem wireNotDepth_le_notThrough {V : Type} {s : ℕ} (C : Circuit V s) (g : Fin s) :
    wireNotDepth C g ≤ (notThrough C g).card := by
  have sub (a : Fin g.val) : notThrough C (child g a) ⊆ notThrough C g := by
    intro j inside
    obtain ⟨neg, before⟩ := Finset.mem_filter.mp inside
    exact Finset.mem_filter.mpr ⟨neg, before.trans (child_lt g a).le⟩
  cases gate : C.gates g with
  | mono op =>
    conv_lhs => rw [wireNotDepth, gate]
    cases op with
    | input i => exact Nat.zero_le _
    | affine bias weight nonneg =>
      apply Finset.sup_le
      intro a _
      exact (wireNotDepth_le_notThrough C (child g a)).trans (Finset.card_le_card (sub a))
    | nonlinear f mono a b =>
      exact max_le
        ((wireNotDepth_le_notThrough C (child g a)).trans (Finset.card_le_card (sub a)))
        ((wireNotDepth_le_notThrough C (child g b)).trans (Finset.card_le_card (sub b)))
  | neg a =>
    rw [wireNotDepth_neg C g a gate]
    have self : g ∈ notThrough C g :=
      Finset.mem_filter.mpr ⟨(C.mem_notGates_iff g).mpr ⟨a,gate⟩,le_rfl⟩
    have outside : g ∉ notThrough C (child g a) := by
      intro inside
      exact (not_le_of_gt (child_lt g a)) (Finset.mem_filter.mp inside).2
    have less := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub a, fun eq => outside (eq.symm ▸ self)⟩)
    exact (Nat.add_le_add_right (wireNotDepth_le_notThrough C (child g a)) 1).trans less
termination_by g.val
decreasing_by all_goals exact AffineMonotone.child_lt _ _

theorem wireNotDepth_le_notCount {V : Type} {s : ℕ} (C : Circuit V s) (g : Fin s) :
    wireNotDepth C g ≤ C.notGates.card :=
  (wireNotDepth_le_notThrough C g).trans (Finset.card_filter_le _ _)

end PEqualNP.ResolutionCover.InternalNot
