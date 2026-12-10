import Std

namespace PEqualNP.Research.FirstOneWithForcedBits

def compatible {n : Nat} (forced : Fin n → Option Bool) (word : Fin n → Bool) : Prop :=
  ∀ i b, forced i = some b → word i = b

/-- An allowed leading one can be realized exactly when its bit can be one
and no earlier bit is forced to be one. -/
theorem can_choose_leading {n : Nat} (forced : Fin n → Option Bool) (allowed : Fin n → Prop) :
    (∃ word : Fin n → Bool, compatible forced word ∧
      ∃ j, allowed j ∧ word j = true ∧ ∀ i < j, word i = false) ↔
    ∃ j, allowed j ∧ forced j ≠ some false ∧ ∀ i < j, forced i ≠ some true := by
  classical
  constructor
  · rintro ⟨word, hCompatible, j, hj, one, earlier⟩
    refine ⟨j, hj, ?_, ?_⟩
    · intro forcedZero
      have zero := hCompatible j false forcedZero
      rw [zero] at one
      contradiction
    · intro i hi forcedOne
      have zero := earlier i hi
      rw [hCompatible i true forcedOne] at zero
      contradiction
  · rintro ⟨j, hj, canOne, canZero⟩
    let word : Fin n → Bool := fun i => if i = j then true else (forced i).getD false
    refine ⟨word, ?_, j, hj, by simp [word], ?_⟩
    · intro i b h
      by_cases same : i = j
      · subst i
        cases b
        · exact (canOne h).elim
        · simp [word]
      · simp [word, same, h]
    · intro i hi
      have different : i ≠ j := by
        intro same
        subst i
        exact Nat.lt_irrefl _ hi
      have permitted := canZero i hi
      cases h : forced i with
      | none => simp [word, different, h]
      | some b =>
        cases b
        · simp [word, different, h]
        · exact (permitted h).elim

#print axioms can_choose_leading

end PEqualNP.Research.FirstOneWithForcedBits
