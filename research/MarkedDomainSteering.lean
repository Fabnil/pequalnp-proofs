import Mathlib

namespace PEqualNP.Research.MarkedDomainSteering

variable {I A : Type*} [DecidableEq I]

def corner (before after : I → A) (switches : Finset I) : I → A :=
  fun i => if i ∈ switches then after i else before i

theorem markedCube (before : I → A) (good : (I → A) → Prop)
    (valid : I → A → Prop) (hbefore : good before)
    (steer : ∀ (used : Finset I) (i : I) (after : I → A), i ∉ used →
      (∀ switches ⊆ used, good (corner before after switches)) →
      ∃ a, valid i a ∧
        ∀ switches ⊆ used, good (Function.update (corner before after switches) i a))
    (chunks : Finset I) :
    ∃ after : I → A, (∀ i ∈ chunks, valid i (after i)) ∧
      ∀ switches ⊆ chunks, good (corner before after switches) := by
  induction chunks using Finset.induction_on with
  | empty =>
      refine ⟨before, ?_, ?_⟩
      · simp
      · intro switches _
        have hcorner : corner before before switches = before := by
          funext i
          simp [corner]
        exact hcorner.symm ▸ hbefore
  | @insert i prior hi ih =>
      obtain ⟨after, validPrior, goodPrior⟩ := ih
      obtain ⟨a, validNew, goodNew⟩ := steer prior i after hi goodPrior
      refine ⟨Function.update after i a, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using validNew
        · have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
          simpa [Function.update_of_ne hji] using validPrior j hj
      · intro switches hsub
        by_cases hmem : i ∈ switches
        · have herase : switches.erase i ⊆ prior := by
            intro j hj
            obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
            rcases Finset.mem_insert.mp (hsub hjs) with rfl | hjp
            · exact (hji rfl).elim
            · exact hjp
          have heq : corner before (Function.update after i a) switches =
              Function.update (corner before after (switches.erase i)) i a := by
            funext j
            by_cases hji : j = i
            · subst j
              simp [corner, hmem]
            · simp [corner, hji]
          rw [heq]
          exact goodNew _ herase
        · have hsub' : switches ⊆ prior := by
            intro j hj
            rcases Finset.mem_insert.mp (hsub hj) with rfl | hjp
            · exact (hmem hj).elim
            · exact hjp
          have heq : corner before (Function.update after i a) switches =
              corner before after switches := by
            funext j
            by_cases hji : j = i
            · subst j
              simp [corner, hmem]
            · simp [corner, hji]
          rw [heq]
          exact goodPrior _ hsub'

omit [DecidableEq I] in
open scoped BigOperators in
theorem equalIncrements {B : Type*} [AddCommMonoid B] (S : Finset I)
    (before after : I → B) (delta : B) (h : ∀ i ∈ S, after i = before i + delta) :
    ∑ i ∈ S, after i = (∑ i ∈ S, before i) + S.card • delta := by
  calc
    _ = ∑ i ∈ S, (before i + delta) := Finset.sum_congr rfl h
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const]

#print axioms markedCube
#print axioms equalIncrements

end PEqualNP.Research.MarkedDomainSteering
