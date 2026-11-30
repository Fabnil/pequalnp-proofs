import SubboardCovers

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Satisfies)

/-- A set of at most `q` rows meeting every coordinate label is a perfect
cover when every shore has `q` labels. -/
theorem satisfies_of_hit_fibers_of_card_le {B : Finset Triple} (S : Finset ↥B) {q : ℕ}
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q) (size : S.card ≤ q)
    (hit : ∀ i j, incident B (i,j) → ∃ t ∈ S, t.val i = j) :
    Satisfies (fun t => decide (t ∈ S)) (perfectCNF B) := by
  classical
  have image (i : Fin 3) : S.image (fun t => t.val i) = B.image (fun t => t i) := by
    ext j
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, _, value⟩
      exact ⟨t.val, t.property, value⟩
    · rintro ⟨t, mem, value⟩
      exact hit i j ⟨t, mem, value⟩
  have unique (i : Fin 3) : Set.InjOn (fun t : ↥B => t.val i) (↑S : Set ↥B) := by
    apply Finset.card_image_iff.mp
    apply le_antisymm Finset.card_image_le
    rw [image, shores]
    exact size
  apply (perfect_iff_unique _ _).mpr
  intro i j present
  obtain ⟨t, mem, value⟩ := hit i j present
  refine ⟨t, ⟨value, by simpa using mem⟩, ?_⟩
  intro u hu
  have memU : u ∈ S := by simpa using hu.2
  exact unique i memU mem (hu.1.trans value.symm)

end PEqualNP.ResolutionCover.PerfectCover
