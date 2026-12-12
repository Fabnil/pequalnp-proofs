import Mathlib

namespace ApproximateOrientationIsolation

open scoped BigOperators

def sketch {I : Type*} (active : Finset I) (w : I → ZMod 2) : ZMod 2 :=
  ∑ i ∈ active, w i

theorem sketch_flip {I : Type*} [DecidableEq I] (s : Finset I) (w : I → ZMod 2)
    {i : I} (hi : i ∈ s) :
    sketch s (Function.update w i (w i + 1)) = sketch s w + 1 := by
  have update :
      Function.update w i (w i + 1) = fun a => w a + if a = i then 1 else 0 := by
    funext a
    by_cases heq : a = i
    · subst a
      simp
    · simp [heq]
  simp [update, sketch, Finset.sum_add_distrib, hi]

/-- Toggling one active coefficient bijects masks of parity zero and parity one. -/
def flipMasks {I : Type*} [DecidableEq I] (s : Finset I) (i : I) (hi : i ∈ s) :
    {w : I → ZMod 2 // sketch s w = 0} ≃ {w : I → ZMod 2 // sketch s w = 1} where
  toFun w := ⟨Function.update w.val i (w.val i + 1), by rw [sketch_flip _ _ hi, w.2]; simp⟩
  invFun w := ⟨Function.update w.val i (w.val i + 1), by
    rw [sketch_flip _ _ hi, w.2]
    decide⟩
  left_inv w := by
    apply Subtype.ext
    funext a
    by_cases heq : a = i
    · subst a
      simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
    · simp [heq]
  right_inv w := by
    apply Subtype.ext
    funext a
    by_cases heq : a = i
    · subst a
      simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
    · simp [heq]

theorem no_pair_keys_of_card_le_one {I : Type*} [DecidableEq I] (s : Finset I)
    (h : s.card ≤ 1) : s.powersetCard 2 = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [Finset.card_powersetCard]
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem pair_key_exists {I : Type*} [DecidableEq I] (s : Finset I) (h : 2 ≤ s.card) :
    (s.powersetCard 2).Nonempty := by
  apply Finset.card_pos.mp
  rw [Finset.card_powersetCard]
  exact Nat.choose_pos h

/-- True nonemptiness flags for a nested sequence have one descending boundary. -/
theorem boundary_unique (n : ℕ) (active : ℕ → Prop)
    (nested : ∀ {i j}, i ≤ j → active j → active i)
    (hfirst : active 0) (hlast : ¬ active n) :
    ∃! j, j < n ∧ active j ∧ ¬ active (j + 1) := by
  classical
  have he : ∃ j, ¬ active j := ⟨n, hlast⟩
  let d := Nat.find he
  have hdn : d ≤ n := Nat.find_min' he hlast
  have hf : ¬ active d := Nat.find_spec he
  have hd : 0 < d := by
    by_contra h
    have heq : d = 0 := by omega
    exact hf (heq.symm ▸ hfirst)
  refine ⟨d - 1, ⟨by omega, ?_, ?_⟩, ?_⟩
  · exact not_not.mp (Nat.find_min he (show d - 1 < d by omega))
  · have heq : d - 1 + 1 = d := by omega
    rwa [heq]
  · intro j hj
    have hjd : j < d := by
      by_contra h
      exact hf (nested (by omega : d ≤ j) hj.2.1)
    have hjd' : d ≤ j + 1 := Nat.find_min' he hj.2.2
    omega

#print axioms ApproximateOrientationIsolation.flipMasks
#print axioms ApproximateOrientationIsolation.pair_key_exists
#print axioms ApproximateOrientationIsolation.boundary_unique

end ApproximateOrientationIsolation
