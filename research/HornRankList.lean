import HornDecisionList
import HornFirstFailure

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut.Refutation

variable {I V ι : Type} {R : I → Rule V} (D : Refutation R)

/-- The visible steps of a refutation, in their original order. -/
noncomputable def rankedTests (seen : V → Prop) (port : V → ι) (label : I → Bool) :
    List (ι × Bool) := by
  classical
  exact ((List.finRange D.steps.length).filter (fun j => decide (seen (D.steps.get j)))).map
    (fun j => (port (D.steps.get j), label (D.reason j)))

theorem evaluate_rankedTests (seen : V → Prop) (port : V → ι) (label : I → Bool)
    (x : ι → Bool) :
    DecisionList.evaluate (D.rankedTests seen port label) (label D.last) x =
      label (D.producer (D.first seen (x ∘ port))) := by
  classical
  rw [rankedTests, DecisionList.evaluate_map_filter]
  let fails (j : Fin D.steps.length) := decide (seen (D.steps.get j)) && !(x (port (D.steps.get j)))
  change (((List.finRange D.steps.length).find? fails).map
    (fun j => label (D.reason j))).getD (label D.last) = _
  have misses (j : Fin D.steps.length) :
      fails j = true ↔ D.Fails seen (x ∘ port) j.castSucc := by
    simp [fails, Refutation.Fails, D.head_step]
  generalize rank_eq : D.first seen (x ∘ port) = first
  have least (j : D.Position) (h : D.Fails seen (x ∘ port) j) : first ≤ j :=
    rank_eq ▸ D.first_le_of_fails h
  have failed : D.Fails seen (x ∘ port) first := rank_eq ▸ D.first_fails _ _
  induction first using Fin.lastCases with
  | last =>
    have empty : (List.finRange D.steps.length).find? fails = none := by
      apply List.find?_eq_none.mpr
      intro j _ yes
      exact (not_le_of_gt (show j.castSucc < Fin.last D.steps.length from j.isLt))
        (least _ ((misses j).mp yes))
    simp [empty, producer]
  | cast j =>
    have found : (List.finRange D.steps.length).find? fails = some j := by
      apply List.find?_eq_some_iff_getElem.mpr
      have hj : j.val < (List.finRange D.steps.length).length := by simp
      refine ⟨(misses j).mpr failed, j.val, hj, ?_, ?_⟩
      · apply Fin.ext
        simp
      · intro k hk
        let earlier := (List.finRange D.steps.length)[k]'(hk.trans hj)
        change !(fails earlier) = true
        have before : earlier.castSucc < j.castSucc := by
          change earlier.val < j.val
          simpa [earlier] using hk
        cases h : fails earlier
        · simp
        · exact ((not_le_of_gt before) (least _ ((misses earlier).mp h))).elim
    simp [found, producer]

theorem rankedTests_length_le (seen : V → Prop) (port : V → ι) (label : I → Bool)
    (support : Finset ι)
    (inside : ∀ v, seen v → port v ∈ support)
    (injective_on : ∀ v w, seen v → seen w → port v = port w → v = w) :
    (D.rankedTests seen port label).length ≤ support.card := by
  classical
  let keep := (List.finRange D.steps.length).filter fun j => decide (seen (D.steps.get j))
  have distinct : keep.Nodup := (List.nodup_finRange _).filter _
  have seen_of_member (j : Fin D.steps.length) (member : j ∈ keep.toFinset) :
      seen (D.steps.get j) := by
    have inList : j ∈ keep := List.mem_toFinset.mp member
    exact of_decide_eq_true (List.mem_filter.mp inList).2
  have bound := Finset.card_le_card_of_injOn (s := keep.toFinset) (t := support)
      (fun j => port (D.steps.get j))
      (fun j h => inside _ (seen_of_member j h))
      (fun j hj k hk equal => D.distinct.injective_get
        (injective_on _ _ (seen_of_member j hj) (seen_of_member k hk) equal))
  rw [List.toFinset_card_of_nodup distinct] at bound
  simpa only [rankedTests, List.length_map] using bound

theorem rankedTests_ports_nodup (seen : V → Prop) (port : V → ι) (label : I → Bool)
    (injective_on : ∀ v w, seen v → seen w → port v = port w → v = w) :
    ((D.rankedTests seen port label).map Prod.fst).Nodup := by
  classical
  let keep := (List.finRange D.steps.length).filter fun j => decide (seen (D.steps.get j))
  have distinct : keep.Nodup := (List.nodup_finRange _).filter _
  have seen_of_member (j : Fin D.steps.length) (member : j ∈ keep) :
      seen (D.steps.get j) :=
    of_decide_eq_true (List.mem_filter.mp member).2
  have injOn : Set.InjOn (fun j => port (D.steps.get j)) {j | j ∈ keep} :=
    fun j hj k hk equal => D.distinct.injective_get
      (injective_on _ _ (seen_of_member j hj) (seen_of_member k hk) equal)
  change ((keep.map _).map _).Nodup
  rw [List.map_map]
  exact (List.nodup_map_iff_inj_on distinct).2 injOn

end PEqualNP.ResolutionCover.SliceComparator.HornCut.Refutation
