import BoardConnectivity

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Satisfies)

/-- Restricting the board changes the type of a row without changing its coordinates. -/
def boardEmbedding {A B : Finset Triple} (included : A ⊆ B) : ↥A ↪ ↥B where
  toFun t := ⟨t.val, included t.property⟩
  inj' _ _ same := Subtype.ext (congrArg (fun t : ↥B => t.val) same)

theorem perfect_iff_unique (B : Finset Triple) (flags : ↥B → Bool) :
    Satisfies flags (perfectCNF B) ↔ ∀ (i : Fin 3) (j : ℕ), incident B (i,j) →
      ∃! t : ↥B, t.val i = j ∧ flags t = true := by
  classical
  change Satisfies flags (coverCNF (matchingFiber B) (incident B)) ↔ _
  rw [satisfies_cover_iff]
  constructor
  · intro counts i j present
    have h := counts (i,j)
    rw [ite_eq_left present, Finset.card_eq_one_iff_existsUnique] at h
    simpa only [Finset.mem_filter, mem_matchingFiber] using h
  · intro counts p
    by_cases present : incident B p
    · rw [ite_eq_left present, Finset.card_eq_one_iff_existsUnique]
      rcases p with ⟨i,j⟩
      simpa only [Finset.mem_filter, mem_matchingFiber] using counts i j present
    · rw [ite_eq_right present, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact present ⟨t.val, t.property, mem_matchingFiber.mp (Finset.mem_filter.mp ht).1⟩

end PEqualNP.ResolutionCover.PerfectCover
