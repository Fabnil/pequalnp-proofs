import Mathlib

namespace PhasePairBudget

/-- If a state literal can force a rail and onward to the output at its
selected phase, the rail's phase pair cannot play that role for a different
state coordinate. -/
theorem attachedPairs_injective {I P : Type*}
    (states : Set (I → Bool))
    (allowed : Set (P → Bool))
    (model : (I → Bool) → (P → Bool) → (P → Bool → Bool) → Bool → Prop)
    (varies : ∀ a v, ∃ p ∈ allowed, p a = v)
    (total : ∀ x ∈ states, ∀ p ∈ allowed, ∃ rails out, model x p rails out)
    (parity : ∀ x p rails out, model x p rails out →
      ∀ a, p a = (rails a false ^^ rails a true))
    (atPhase : I → P → Bool) (phaseAllowed : ∀ i, atPhase i ∈ allowed)
    (pair : I → P) (side value sign : I → Bool)
    (compatible : ∀ i j, ∃ x ∈ states, x i = sign i ∧ x j = sign j)
    (separated : ∀ i j, i ≠ j →
      (∃ x ∈ states, x i ≠ sign i ∧ x j = sign j) ∨
      ∃ x ∈ states, x j ≠ sign j ∧ x i = sign i)
    (attach : ∀ i x p rails out, model x p rails out →
      x i = sign i → rails (pair i) (side i) = value i)
    (propagate : ∀ i x rails out, model x (atPhase i) rails out →
      rails (pair i) (side i) = value i → out = true)
    (reads : ∀ i x rails out, model x (atPhase i) rails out →
      out = true → x i = sign i) :
    Function.Injective pair := by
  classical
  intro i j samePair
  by_contra distinct
  by_cases sameSide : side i = side j
  · by_cases sameValue : value i = value j
    · have collide (a b : I) (samePair : pair a = pair b) (sameSide : side a = side b)
          (sameValue : value a = value b) (x : I → Bool) (valid : x ∈ states)
          (inputA : x a ≠ sign a) (inputB : x b = sign b) : False := by
        obtain ⟨rails, out, sat⟩ := total x valid (atPhase a) (phaseAllowed a)
        have forced := attach b x (atPhase a) rails out sat inputB
        have reaches : rails (pair a) (side a) = value a := by
          simpa only [samePair, sameSide, sameValue] using forced
        exact inputA (reads a x rails out sat (propagate a x rails out sat reaches))
      rcases separated i j distinct with ⟨x, valid, inputI, inputJ⟩ | ⟨x, valid, inputJ, inputI⟩
      · exact collide i j samePair sameSide sameValue x valid inputI inputJ
      · exact collide j i samePair.symm sameSide.symm sameValue.symm x valid inputJ inputI
    · obtain ⟨x, valid, inputI, inputJ⟩ := compatible i j
      obtain ⟨rails, out, sat⟩ := total x valid (atPhase i) (phaseAllowed i)
      have first := attach i x (atPhase i) rails out sat inputI
      have second := attach j x (atPhase i) rails out sat inputJ
      rw [samePair, sameSide] at first
      exact sameValue (first.symm.trans second)
  · obtain ⟨x, valid, inputI, inputJ⟩ := compatible i j
    obtain ⟨p, hp, conflict⟩ := varies (pair i) (!(value i ^^ value j))
    obtain ⟨rails, out, sat⟩ := total x valid p hp
    have first := attach i x p rails out sat inputI
    have second := attach j x p rails out sat inputJ
    rw [← samePair] at second
    have pval : p (pair i) = (value i ^^ value j) := by
      have actual := parity x p rails out sat (pair i)
      cases firstSide : side i <;> cases secondSide : side j
      · simp [firstSide, secondSide] at sameSide
      · simpa [firstSide, secondSide] using actual.trans
          (congrArg₂ (fun a b : Bool => a ^^ b)
            (by simpa [firstSide] using first) (by simpa [secondSide] using second))
      · rw [Bool.xor_comm] at actual
        exact actual.trans (congrArg₂ (fun a b : Bool => a ^^ b)
          (by simpa [firstSide] using first) (by simpa [secondSide] using second))
      · simp [firstSide, secondSide] at sameSide
    have impossible := pval.symm.trans conflict
    cases h : value i ^^ value j <;> simp [h] at impossible

end PhasePairBudget
