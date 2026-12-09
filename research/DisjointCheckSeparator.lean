import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.DisjointCheckSeparator

/-- Locally satisfiable checks with disjoint scopes admit a simultaneous
completion of the same partial raw input. -/
theorem complete_disjoint_side {E V : Type*} (scope : V → Set E)
    (check : V → (E → Bool) → Prop) (side : Set V) (queried : Set E) (x : E → Bool)
    (locality : ∀ v u w, Set.EqOn u w (scope v) → (check v u ↔ check v w))
    (disjoint : ∀ v ∈ side, ∀ w ∈ side, v ≠ w → Disjoint (scope v) (scope w))
    (separate : ∀ v ∈ side, ∃ u, Set.EqOn u x queried ∧ check v u) :
    ∃ u, Set.EqOn u x queried ∧ ∀ v ∈ side, check v u := by
  classical
  choose completion agree passed using separate
  let y (e : E) : Bool :=
    if h : ∃ v : side, e ∈ scope v then
      completion (Classical.choose h).val (Classical.choose h).property e
    else x e
  refine ⟨y, ?_, ?_⟩
  · intro e he
    by_cases h : ∃ v : side, e ∈ scope v
    · simpa only [y, dite_eq_left h] using
        agree (Classical.choose h).val (Classical.choose h).property he
    · simp only [y, dite_eq_right h]
  · intro v hv
    apply (locality v y (completion v hv) ?_).mpr (passed v hv)
    intro e he
    have h : ∃ w : side, e ∈ scope w := ⟨⟨v, hv⟩, he⟩
    have equal : (Classical.choose h).val = v := by
      by_contra different
      have hd := disjoint _ (Classical.choose h).property v hv different
      exact Set.disjoint_left.mp hd (Classical.choose_spec h) he
    simp only [y, dite_eq_left h]
    simp [equal]

/-- The parity check on the named raw input bits. -/
def parity {E : Type*} (scope : Finset E) (x : E → Bool) : ZMod 2 :=
  ∑ e ∈ scope, if x e then 1 else 0

theorem parity_eq_of_agree {E : Type*} (scope : Finset E) (x y : E → Bool)
    (agrees : Set.EqOn x y (scope : Set E)) : parity scope x = parity scope y := by
  apply Finset.sum_congr rfl
  intro e he
  rw [agrees he]

/-- Flipping an even number of incident bits preserves the check value.
Flipping a path changes precisely the checks at its endpoints. -/
theorem parity_flip {E : Type*} (scope : Finset E) (x mask : E → Bool) :
    parity scope (fun e => x e ^^ mask e) = parity scope x + parity scope mask := by
  have bitXor (a b : Bool) : (if a ^^ b then (1 : ZMod 2) else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) := by
    cases a <;> cases b <;> decide
  simp only [parity, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact bitXor (x e) (mask e)

private theorem bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An unqueried bit of a parity check suffices to complete that check. -/
theorem complete_parity_check {E : Type*} (scope : Finset E) (queried : Set E)
    (x : E → Bool) (charge : ZMod 2) (e : E) (present : e ∈ scope) (free : e ∉ queried) :
    ∃ y, Set.EqOn y x queried ∧ parity scope y = charge := by
  classical
  let remainder := parity (scope.erase e) x
  let z := charge - remainder
  let y := Function.update x e (decide (z = 1))
  have value (z : ZMod 2) : (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by
    rcases bit_cases z with rfl | rfl
    · have different : (0 : ZMod 2) ≠ 1 := zero_ne_one
      simp [different]
    · simp
  refine ⟨y, ?_, ?_⟩
  · intro i hi
    have different : i ≠ e := by rintro rfl; exact free hi
    simp [y, different]
  · have rest : parity (scope.erase e) y = remainder := by
      apply parity_eq_of_agree
      intro i hi
      simp [y, (Finset.mem_erase.mp hi).1]
    unfold parity at rest ⊢
    rw [← Finset.sum_erase_add scope _ present, rest]
    simp only [y, Function.update_self, value]
    dsimp [z]
    abel

/-- A transcript excluding one bipartite side exposes a complete violated
check on that side. The other half has no bearing on completion. -/
theorem parity_leaf_reveals_violation {E V : Type*} (scope : V → Finset E)
    (charge : V → ZMod 2) (side : Set V) (queried : Set E) (x : E → Bool)
    (disjoint : ∀ v ∈ side, ∀ w ∈ side, v ≠ w →
      Disjoint (scope v : Set E) (scope w : Set E))
    (excluded : ¬ ∃ y, Set.EqOn y x queried ∧ ∀ v ∈ side, parity (scope v) y = charge v) :
    ∃ v ∈ side, (scope v : Set E) ⊆ queried ∧ parity (scope v) x ≠ charge v := by
  classical
  by_contra noViolation
  apply excluded
  refine complete_disjoint_side (fun v => (scope v : Set E))
    (fun v y => parity (scope v) y = charge v) side queried x ?_ disjoint ?_
  · intro v u w h
    rw [parity_eq_of_agree (scope v) u w h]
  · intro v hv
    by_cases supported : (scope v : Set E) ⊆ queried
    · refine ⟨x, Set.eqOn_refl _ _, ?_⟩
      by_contra violates
      exact noViolation ⟨v, hv, supported, violates⟩
    · obtain ⟨e, present, free⟩ := Set.not_subset.mp supported
      exact complete_parity_check (scope v) queried x (charge v) e present free

end PEqualNP.Research.DisjointCheckSeparator

#print axioms PEqualNP.Research.DisjointCheckSeparator.complete_disjoint_side
#print axioms PEqualNP.Research.DisjointCheckSeparator.parity_flip
#print axioms PEqualNP.Research.DisjointCheckSeparator.complete_parity_check
#print axioms PEqualNP.Research.DisjointCheckSeparator.parity_leaf_reveals_violation
