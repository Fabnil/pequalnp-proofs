import TrimAxioms
import HighGirthResolutionTripleCover

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.ProofComplexity.Helpers

private theorem map_erase_embedding {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (C : Finset A) (l : A) :
    (C.erase l).map e = (C.map e).erase (e l) := by
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hne, hsC⟩ := Finset.mem_erase.mp hs
    exact Finset.mem_erase.mpr
      ⟨fun eq => hne (e.injective eq), Finset.mem_map.mpr ⟨s, hsC, rfl⟩⟩
  · intro ht
    obtain ⟨hne, htC⟩ := Finset.mem_erase.mp ht
    obtain ⟨s, hsC, rfl⟩ := Finset.mem_map.mp htC
    exact Finset.mem_map.mpr
      ⟨s, Finset.mem_erase.mpr ⟨fun eq => hne (congrArg e eq), hsC⟩, rfl⟩

/-- Embedding rows in the original board commutes with resolution on the same row. -/
theorem liftClause_resolvent
    (B : Finset (Fin 3 → Nat)) (need : Fin 3 × Nat → Prop)
    {C D R : Clause ↥(trimBoard B need)} (h : IsResolvent C D R) :
    IsResolvent (liftClause B need C) (liftClause B need D) (liftClause B need R) := by
  obtain ⟨v, hvC, hvD, rfl⟩ := h
  refine ⟨embedRow B need v, ?_, ?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨(v, true), hvC, rfl⟩
  · exact Finset.mem_map.mpr ⟨(v, false), hvD, rfl⟩
  · change ((C.erase (v, true) ∪ D.erase (v, false)).map (embedLiteral B need)) =
      (C.map (embedLiteral B need)).erase (embedLiteral B need (v, true)) ∪
      (D.map (embedLiteral B need)).erase (embedLiteral B need (v, false))
    simp only [Finset.map_union, map_erase_embedding]

private theorem lift_derivation_line
    (B : Finset (Fin 3 → Nat)) (need : Fin 3 × Nat → Prop)
    (width3 : ∀ D ∈ boardCNF B need, D.card ≤ 3) (w : Nat)
    {π : List (Clause ↥(trimBoard B need))}
    (valid : IsDerivation (perfectCNF (trimBoard B need)) π) :
    (∀ C ∈ π, C.card ≤ w) →
    ∀ C ∈ π, SizeWidth.Der (boardCNF B need) (max w 3) (liftClause B need C) := by
  induction valid with
  | nil =>
    intro _ C hc
    simp at hc
  | @ax π C _ ax ih =>
    intro cap D hD
    rcases List.mem_cons.mp hD with heq | hD
    · subst D
      exact SizeWidth.Der.mono (le_max_right w 3)
        (trim_axiom_derivable B need width3 C ax)
    · exact ih (fun E he => cap E (List.mem_cons_of_mem C he)) D hD
  | @res π C D R _ hC hD hR ih =>
    intro cap E hE
    have prev := ih (fun Q hQ => cap Q (List.mem_cons_of_mem R hQ))
    rcases List.mem_cons.mp hE with heq | hE
    · subst E
      obtain ⟨v, hvC, hvD, hr⟩ := liftClause_resolvent B need hR
      have width : (liftClause B need R).card ≤ max w 3 := by
        rw [liftClause_card]
        exact (cap R List.mem_cons_self).trans (le_max_left w 3)
      rw [hr] at width ⊢
      exact SizeWidth.Der.res (v, true) (prev C hC) (prev D hD) hvC hvD width
    · exact prev E hE

/-- A refutation of the trimmed perfect-cover CNF lifts with width at most `max w 3`. -/
theorem lift_trim_refutation
    (B : Finset (Fin 3 → Nat)) (need : Fin 3 × Nat → Prop)
    (width3 : ∀ D ∈ boardCNF B need, D.card ≤ 3) (w : Nat)
    (π : List (Clause ↥(trimBoard B need)))
    (valid : IsRefutation (perfectCNF (trimBoard B need)) π)
    (cap : ∀ C ∈ π, C.card ≤ w) :
    ∃ ξ, IsRefutation (boardCNF B need) ξ ∧ ∀ C ∈ ξ, C.card ≤ max w 3 := by
  have emptyDer : SizeWidth.Der (boardCNF B need) (max w 3) (∅ : Clause ↥B) := by
    simpa [liftClause] using lift_derivation_line B need width3 w valid.1 cap ∅ valid.2
  obtain ⟨ξ, derivation, empty_mem, width⟩ := emptyDer.toList
  exact ⟨ξ, ⟨derivation, empty_mem⟩, width⟩

end PEqualNP.ResolutionCover.PerfectCover
